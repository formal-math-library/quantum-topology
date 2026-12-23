/-
The phase elements and the twisted integrals of a system of integrals of any type.
-/
import Canon.Lemmas.Hennings.TypedIntegrals.Character
import Canon.Lemmas.Hennings.TypedIntegrals.Scalar
import Canon.Lemmas.Kuperberg.TypedCode

/-!
# Phase elements and twisted integrals of any type

Let `P` be a system of integrals of a Hopf object `H` with values in an invertible object `L`. It
has one phase element `a` and one dual phase element `α`, and with them the twisted integrals
`x ↦ r(x aᵐ)` and the twisted cointegrals `e₁ αᵐ(e₂)`. The twisted integrals are the twisted
cointegrals of the dual system in the opposite category.

## Main definitions

* `AdditionalLemmas.Hennings.phase P`, `AdditionalLemmas.Hennings.dualPhase P`: the phase elements.
* `AdditionalLemmas.Hennings.cointegral P m`, `AdditionalLemmas.Hennings.integral P m`: the twisted
  cointegrals and integrals.

## Main results

* `AdditionalLemmas.Hennings.phase_opSystem`, `AdditionalLemmas.Hennings.cointegral_opSystem`: the dual
  system.
-/

open CategoryTheory MonoidalCategory Kuperberg Opposite FieldTheoryResults.Kuperberg
open Kuperberg.TypedIntegrals (formZPow elementZPow)
open Supplements.TypedSystem (opSystem)
open scoped MonObj ComonObj HopfObj

universe v u

namespace AdditionalLemmas.Hennings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {H : C}
  [HopfObj H] {L : C} (P : TypedIntegrals H L)

section Definitions

/-- A system of integrals has a phase element. -/
theorem exists_isPhase : ∃ a : 𝟙_ C ⟶ H, P.IsPhase a := by
  obtain ⟨L', ⟨i⟩⟩ := P.exists_inverse
  obtain ⟨a, ha⟩ := exists_whiskerRight_eq i
    ((λ_ L).hom ≫ P.rightCointegral ≫ Δ ≫ H ◁ P.rightIntegral)
  exact ⟨a, by rw [TypedIntegrals.IsPhase, ha, Iso.inv_hom_id_assoc]⟩

/-- A system of integrals has a dual phase element. -/
theorem exists_isDualPhase : ∃ α : H ⟶ 𝟙_ C, P.IsDualPhase α := by
  obtain ⟨L', ⟨i⟩⟩ := P.exists_inverse
  obtain ⟨α, hα⟩ := exists_whiskerRight_eq i
    ((H ◁ P.rightCointegral ≫ μ ≫ P.rightIntegral) ≫ (λ_ L).inv)
  exact ⟨α, by rw [TypedIntegrals.IsDualPhase, hα, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]⟩

/-- The phase element of a system of integrals. -/
noncomputable def phase : 𝟙_ C ⟶ H := (exists_isPhase P).choose

/-- The dual phase element of a system of integrals. -/
noncomputable def dualPhase : H ⟶ 𝟙_ C := (exists_isDualPhase P).choose

/-- The property which determines the phase element. -/
theorem isPhase_phase : P.IsPhase (phase P) := (exists_isPhase P).choose_spec

/-- The property which determines the dual phase element. -/
theorem isDualPhase_dualPhase : P.IsDualPhase (dualPhase P) := (exists_isDualPhase P).choose_spec

/-- The dual phase element is a character. -/
instance isMonHom_dualPhase : IsMonHom (dualPhase P) :=
  Supplements.TypedSystem.isMonHom_dualPhase P (isDualPhase_dualPhase P)

/-- The integer powers of the phase element. -/
noncomputable def phasePow (m : ℤ) : 𝟙_ C ⟶ H := elementZPow (phase P) m

/-- The integer powers of the dual phase element. -/
noncomputable def dualPhasePow (m : ℤ) : H ⟶ 𝟙_ C := formZPow (dualPhase P) m

/-- The twisted integral `x ↦ μ_R(x aᵐ)`. -/
noncomputable def integral (m : ℤ) : H ⟶ L := P.twistedIntegral (phase P) m

/-- The twisted cointegral `e₁ αᵐ(e₂)`. -/
noncomputable def cointegral (m : ℤ) : L ⟶ H := P.twistedCointegral (dualPhase P) m

/-- The powers of the dual phase element are characters. -/
instance isMonHom_dualPhasePow (m : ℤ) : IsMonHom (dualPhasePow P m) :=
  isMonHom_formZPow (dualPhase P) m

end Definitions

section Opposite

attribute [local instance] opHopfObj

omit [SymmetricCategory C] in
/-- A multiple of a morphism in the opposite category. -/
theorem scale_op {X Y : C} (w : 𝟙_ C ⟶ 𝟙_ C) (f : X ⟶ Y) :
    (scale w f).op = scale (C := Cᵒᵖ) w.op f.op := by
  have h : scale w f = f ≫ scale w (𝟙 Y) := by rw [comp_scale, Category.comp_id]
  rw [h]
  simp only [scale, op_comp, Category.assoc, op_id, Category.id_comp]
  rfl

/-- The phase element of the dual system is the dual phase element. -/
theorem phase_opSystem : phase (opSystem P) = (dualPhase P).op := by
  refine (isPhase_phase (opSystem P)).eq _ (Quiver.Hom.unop_inj ?_)
  have h : H ◁ P.rightCointegral ≫ μ ≫ P.rightIntegral = dualPhase P ▷ L ≫ (λ_ L).hom :=
    isDualPhase_dualPhase P
  simpa [opSystem, op_comul] using h

/-- The dual phase element of the dual system is the phase element. -/
theorem dualPhase_opSystem : dualPhase (opSystem P) = (phase P).op := by
  refine (isDualPhase_dualPhase (opSystem P)).eq _ (Quiver.Hom.unop_inj ?_)
  have h : P.rightCointegral ≫ Δ ≫ H ◁ P.rightIntegral = (λ_ L).inv ≫ phase P ▷ L :=
    isPhase_phase P
  simpa [opSystem, op_mul] using h

/-- The powers of a vector are those of a form of the opposite category. -/
theorem elementZPow_op (x : 𝟙_ C ⟶ H) (m : ℤ) :
    (elementZPow x m).op = formZPow (H := op H) x.op m := by
  have h (x : 𝟙_ C ⟶ H) (n : ℕ) : (elementPow x n).op = formPow (H := op H) x.op n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [elementPow, formPow, ← ih]
      simp only [op_comp, Category.assoc]
      rfl
  obtain m | m := m
  exacts [h _ _, h _ _]

/-- The powers of a form are those of a vector of the opposite category. -/
theorem formZPow_op (f : H ⟶ 𝟙_ C) (m : ℤ) :
    (formZPow f m).op = elementZPow (H := op H) f.op m := by
  have h (f : H ⟶ 𝟙_ C) (n : ℕ) : (formPow f n).op = elementPow (H := op H) f.op n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [elementPow, formPow, ← ih]
      simp only [op_comp, Category.assoc]
      rfl
  obtain m | m := m
  exacts [h _ _, h _ _]

/-- The powers of the dual phase element of the dual system. -/
theorem dualPhasePow_opSystem (m : ℤ) : dualPhasePow (opSystem P) m = (phasePow P m).op := by
  rw [dualPhasePow, phasePow, elementZPow_op, dualPhase_opSystem]

/-- The twisted cointegrals of the dual system are the twisted integrals. -/
theorem cointegral_opSystem (m : ℤ) : cointegral (opSystem P) m = (integral P m).op := by
  simp only [cointegral, integral, TypedIntegrals.twistedCointegral, TypedIntegrals.twistedIntegral,
    dualPhase_opSystem, op_comp, Category.assoc, ← elementZPow_op]
  rfl

/-- The twisted integrals of the dual system are the twisted cointegrals. -/
theorem integral_opSystem (m : ℤ) : integral (opSystem P) m = (cointegral P m).op := by
  simp only [cointegral, integral, TypedIntegrals.twistedCointegral, TypedIntegrals.twistedIntegral,
    phase_opSystem, op_comp, Category.assoc, ← formZPow_op]
  rfl

omit [SymmetricCategory C] [HopfObj H] in
/-- The dual of an invertible object is invertible. -/
theorem exists_inverse_op (hL : ∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C)) :
    ∃ L' : Cᵒᵖ, Nonempty (op L ⊗ L' ≅ 𝟙_ Cᵒᵖ) := by
  obtain ⟨L', ⟨j⟩⟩ := hL
  exact ⟨op L', ⟨j.symm.op⟩⟩

omit [HopfObj H] in
/-- The scalar of a sign in the opposite category, for an invertible object. -/
theorem signScalar_op_of_inverse (hL : ∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C)) (s : ℤˣ) :
    signScalar (op L) s = opEnd (signScalar L s) := by
  obtain rfl | rfl := Int.units_eq_one_or s
  · rw [signScalar_one, signScalar_one]
    rfl
  · have hL' := exists_inverse_op hL
    refine scale_injective (exists_inverse_tensorObj hL' hL') ?_
    have h := congrArg Quiver.Hom.op (braiding_eq hL)
    rw [scale_op] at h
    rw [← braiding_eq hL']
    exact h

include P in
/-- The scalar of a sign in the opposite category. -/
theorem signScalar_op (s : ℤˣ) : signScalar (op L) s = opEnd (signScalar L s) :=
  signScalar_op_of_inverse P.exists_inverse s

include P in
/-- The scalar of a product of two signs. -/
theorem signScalar_mul (s s' : ℤˣ) : signScalar L (s * s') = signScalar L s * signScalar L s' := by
  rw [End.mul_def, signScalar_comp P.exists_inverse, mul_comm]

include P in
/-- The scalar of a sign can be cancelled. -/
theorem signScalar_left_cancel {s : ℤˣ} {w w' : End (𝟙_ C)}
    (h : signScalar L s * w = signScalar L s * w') : w = w' := by
  have h1 := congrArg (signScalar L s * ·) h
  simpa only [← mul_assoc, ← signScalar_mul P, Int.units_mul_self, signScalar_one, one_mul] using h1

end Opposite

end AdditionalLemmas.Hennings
