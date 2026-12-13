import Target

open Polynomial

abbrev CczField := ZMod 7

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

noncomputable def cczF : Polynomial CczField :=
  C 6 * X^2 + X^3 + C 5 * X^4 + C 4 * X^5 + C 6 * X^6

noncomputable def cczG : Polynomial CczField :=
  C 6 * X^2 + C 3 * X^3 + C 6 * X^4 + C 6 * X^5 + X^6

def tableF (x : CczField) : CczField := ![0,1,1,1,5,2,5] ⟨x.val,ZMod.val_lt x⟩

def tableG (x : CczField) : CczField := ![0,1,1,1,3,3,4] ⟨x.val,ZMod.val_lt x⟩

theorem cczF_eval (x : CczField) : cczF.eval x = tableF x := by
  simp only [cczF, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  fin_cases x <;> decide +kernel

theorem cczG_eval (x : CczField) : cczG.eval x = tableG x := by
  simp only [cczG, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  fin_cases x <;> decide +kernel

noncomputable def cczPoint (p : Polynomial CczField) (x : CczField) : CczField × CczField :=
  (x,p.eval x)

def cczProjectionSwap : (Fin 3 → CczField) ≃ₗ[CczField] (Fin 3 → CczField) :=
  LinearEquiv.funCongrLeft CczField CczField (Equiv.swap (1 : Fin 3) 2)

noncomputable def cczRay (p : Polynomial CczField) (x : Option CczField) : Fin 3 → CczField :=
  match x with
  | none => ![0,1,0]
  | some x => ![x,p.eval x,1]

def cczSwapRay (v : Fin 3 → CczField) : Fin 3 → CczField :=
  ![v 0,v 2,v 1]

theorem cczSwapRay_eq (v : Fin 3 → CczField) : cczProjectionSwap v = cczSwapRay v := by
  funext i
  fin_cases i <;> rfl

def tableRay (f : CczField → CczField) (x : Option CczField) : Fin 3 → CczField :=
  match x with
  | none => ![0,1,0]
  | some x => ![x,f x,1]

theorem cczRayF_eq (x : Option CczField) : cczRay cczF x = tableRay tableF x := by
  cases x <;> simp [cczRay,tableRay,cczF_eval]

theorem cczRayG_eq (x : Option CczField) : cczRay cczG x = tableRay tableG x := by
  cases x <;> simp [cczRay,tableRay,cczG_eval]

theorem ccz_rays_forward : ∀ x : Option CczField, ∃ y : Option CczField,
    ∃ t : CczField, t ≠ 0 ∧ cczSwapRay (cczRay cczF x) = t • cczRay cczG y := by
  simp only [cczRayF_eq, cczRayG_eq]
  decide +kernel

theorem ccz_rays_backward : ∀ y : Option CczField, ∃ x : Option CczField,
    ∃ t : CczField, t ≠ 0 ∧ cczSwapRay (cczRay cczF x) = t • cczRay cczG y := by
  simp only [cczRayF_eq, cczRayG_eq]
  decide +kernel

def cczNonzeroCone (p : Polynomial CczField) : Set (Fin 3 → CczField) :=
  {v | ∃ c : CczField, c ≠ 0 ∧ ∃ x : Option CczField, v = c • cczRay p x}

theorem ccz_projective_equivalence :
    Set.image cczProjectionSwap (cczNonzeroCone cczF) = cczNonzeroCone cczG := by
  ext v
  constructor
  · rintro ⟨_, ⟨c,hc,x,rfl⟩,rfl⟩
    obtain ⟨y,t,ht,hswap⟩ := ccz_rays_forward x
    refine ⟨c*t,mul_ne_zero hc ht,y,?_⟩
    rw [map_smul,cczSwapRay_eq,hswap,mul_smul]
  · rintro ⟨c,hc,y,rfl⟩
    obtain ⟨x,t,ht,hswap⟩ := ccz_rays_backward y
    refine ⟨(c/t) • cczRay cczF x, ⟨c/t,div_ne_zero hc ht,x,rfl⟩,?_⟩
    rw [map_smul,cczSwapRay_eq,hswap,smul_smul,mul_comm (c/t) t,mul_div_cancel₀]
    exact ht

theorem cczCone_unfold (p : Polynomial CczField) :
    cczNonzeroCone p =
      {v : Fin 3 → CczField | ∃ c : CczField, c ≠ 0 ∧
        (v = c • (![0,1,0] : Fin 3 → CczField) ∨
         ∃ x : CczField, v = c • (![x,p.eval x,1] : Fin 3 → CczField))} := by
  ext v
  constructor
  · rintro ⟨c,hc,x,rfl⟩
    cases x with
    | none => exact ⟨c,hc,Or.inl rfl⟩
    | some x => exact ⟨c,hc,Or.inr ⟨x,rfl⟩⟩
  · rintro ⟨c,hc,h | ⟨x,h⟩⟩
    · exact ⟨c,hc,none,h⟩
    · exact ⟨c,hc,some x,h⟩
