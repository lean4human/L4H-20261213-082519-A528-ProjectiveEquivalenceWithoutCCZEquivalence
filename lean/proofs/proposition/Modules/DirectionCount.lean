import GraphWitness

abbrev CczPlane := CczField × CczField

def directionPair (f : CczField → CczField) (v : CczPlane)
    (x : CczField × CczField) : Prop :=
  x.1 ≠ x.2 ∧ ∃ a : Fin 7, (x.2, f x.2) - (x.1, f x.1) = a.val • v

instance (f : CczField → CczField) (v : CczPlane) (x : CczField × CczField) :
    Decidable (directionPair f v x) := by
  unfold directionPair
  infer_instance

def directionPairs (f : CczField → CczField) (v : CczPlane) : Finset (CczField × CczField) :=
  Finset.univ.filter (directionPair f v)

theorem tableF_direction_bound (v : CczPlane) : (directionPairs tableF v).card ≤ 8 := by
  have h : ∀ v : CczPlane, (directionPairs tableF v).card ≤ 8 := by decide +kernel
  exact h v

theorem tableG_direction_count : (directionPairs tableG (1,1)).card = 10 := by
  decide +kernel

theorem direction_count_invariance (f g : CczField → CczField)
    (L : CczPlane ≃+ CczPlane) (offset : CczPlane)
    (mapGraph : Set.image (fun v => L v + offset) (Set.range (fun x => (x, f x))) =
      Set.range (fun x => (x, g x))) (direction : CczPlane) :
    (directionPairs f direction).card = (directionPairs g (L direction)).card := by
  let E : CczPlane ≃ CczPlane := L.toEquiv.trans (Equiv.addRight offset)
  let xmap (x : CczField) := (E (x, f x)).1
  have eqPoint (x : CczField) : (xmap x, g (xmap x)) = E (x, f x) := by
    have hm : E (x, f x) ∈ Set.range (fun y => (y, g y)) := by
      rw [← mapGraph]
      exact ⟨(x,f x),⟨x,rfl⟩,rfl⟩
    obtain ⟨y,hy⟩ := hm
    have hfst : y = xmap x := congrArg Prod.fst hy
    simpa only [hfst] using hy
  have bij : Function.Bijective xmap := by
    constructor
    · intro x y h
      have hxy : E (x,f x) = E (y,f y) := by rw [← eqPoint, ← eqPoint, h]
      exact congrArg Prod.fst (E.injective hxy)
    · intro y
      have hm : (y,g y) ∈ Set.image (fun v => L v+offset)
          (Set.range (fun x => (x,f x))) := by
        rw [mapGraph]
        exact ⟨y,rfl⟩
      obtain ⟨_,⟨x,rfl⟩,hx⟩ := hm
      exact ⟨x,congrArg Prod.fst hx⟩
  let P := Equiv.ofBijective xmap bij
  let pairMap := P.prodCongr P
  have same (pair : CczField × CczField) :
      directionPair f direction pair ↔ directionPair g (L direction) (pairMap pair) := by
    obtain ⟨x,y⟩ := pair
    change (x ≠ y ∧ ∃ a : Fin 7, (y,f y)-(x,f x) = a.val • direction) ↔
      (xmap x ≠ xmap y ∧ ∃ a : Fin 7,
        (xmap y,g (xmap y))-(xmap x,g (xmap x)) = a.val • L direction)
    constructor
    · rintro ⟨hne,a,ha⟩
      refine ⟨fun h => hne (bij.1 h),a,?_⟩
      rw [eqPoint,eqPoint]
      change L (y,f y)+offset-(L (x,f x)+offset) = _
      rw [add_sub_add_right_eq_sub, ← map_sub, ha, map_nsmul]
    · rintro ⟨hne,a,ha⟩
      refine ⟨fun h => hne (congrArg xmap h),a,L.injective ?_⟩
      rw [map_nsmul, map_sub]
      rw [eqPoint, eqPoint] at ha
      change L (y,f y)+offset-(L (x,f x)+offset) = _ at ha
      rwa [add_sub_add_right_eq_sub] at ha
  apply Finset.card_bij (fun pair _ => pairMap pair)
  · intro pair hp
    simp only [directionPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (same pair).mp hp
  · intro a _ b _ h
    exact pairMap.injective h
  · intro pair hp
    let before := pairMap.symm pair
    have hEq : pairMap before = pair := pairMap.apply_symm_apply pair
    refine ⟨before,?_,hEq⟩
    simp only [directionPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (same before).mpr (hEq ▸ hp)

theorem ccz_not_affine :
    ¬ ∃ (L : CczPlane ≃+ CczPlane) (offset : CczPlane),
      Set.image (fun v => L v + offset) (Set.range (cczPoint cczF)) =
        Set.range (cczPoint cczG) := by
  rintro ⟨L, offset, h⟩
  have hmaps : Set.image (fun v => L v + offset) (Set.range (fun x => (x,tableF x))) =
      Set.range (fun x => (x,tableG x)) := by
    have hf : cczPoint cczF = (fun x => (x,tableF x)) := by
      funext x
      simp [cczPoint,cczF_eval]
    have hg : cczPoint cczG = (fun x => (x,tableG x)) := by
      funext x
      simp [cczPoint,cczG_eval]
    rwa [hf,hg] at h
  have hd := direction_count_invariance tableF tableG L offset hmaps (L.symm (1,1))
  rw [L.apply_symm_apply, tableG_direction_count] at hd
  have hb := tableF_direction_bound (L.symm (1,1))
  omega
