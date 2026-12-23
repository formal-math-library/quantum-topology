import Canon.RingTheory.KTheory.Steinberg
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# `K₂` of a homomorphism of fields

A homomorphism of fields `φ : F → F'` carries units to units, symmetric tensors to symmetric
tensors and the Steinberg relation of `x` to the Steinberg relation of `φ x`. So it induces a
homomorphism `AddCommGroup.ExteriorSquare.MatsumotoK2.map φ` from `K₂(F)` to `K₂(F')`, in
Matsumoto's presentation, which sends the class of `f ⊗ g` to the class of `φ f ⊗ φ g`.
-/

noncomputable section

open TensorProduct Additive

namespace AddCommGroup.ExteriorSquare.MatsumotoK2

universe u v

variable {F : Type u} {F' : Type v} [Field F] [Field F']

/-- The homomorphism of the multiplicative groups, written additively, induced by a homomorphism
of fields. -/
def unitsMap (φ : F →+* F') : Additive Fˣ →+ Additive F'ˣ :=
  MonoidHom.toAdditive (Units.map (φ : F →* F'))

/-- The homomorphism `K₂(F) → K₂(F')` induced by a homomorphism of fields `φ : F → F'`: it sends
the class of `f ⊗ g` to the class of `φ f ⊗ φ g`. -/
def map (φ : F →+* F') : MatsumotoK2 F →+ MatsumotoK2 F' :=
  QuotientAddGroup.map _ _
    (QuotientAddGroup.map _ _
      (TensorProduct.map (unitsMap φ).toIntLinearMap (unitsMap φ).toIntLinearMap).toAddMonoidHom
      ((AddSubgroup.closure_le _).2 (by
        rintro _ ⟨a, b, rfl⟩
        exact AddSubgroup.subset_closure ⟨unitsMap φ a, unitsMap φ b, by
          simp only [LinearMap.toAddMonoidHom_coe, map_add, TensorProduct.map_tmul,
            AddMonoidHom.coe_toIntLinearMap]⟩)))
    ((AddSubgroup.closure_le _).2 (by
      rintro _ ⟨x, hx, rfl⟩
      have hx' : (1 : F') - ((Units.map (φ : F →* F') x : F'ˣ) : F') ≠ 0 := by
        have h : (1 : F') - ((Units.map (φ : F →* F') x : F'ˣ) : F') = φ (1 - (x : F)) := by
          rw [map_sub, map_one]
          rfl
        rw [h]
        exact (map_ne_zero φ).2 hx
      refine AddSubgroup.subset_closure ⟨Units.map (φ : F →* F') x, hx', ?_⟩
      have hu : unitsMap φ (ofMul (Units.mk0 (1 - (x : F)) hx)) =
          ofMul (Units.mk0 ((1 : F') - ((Units.map (φ : F →* F') x : F'ˣ) : F')) hx') := by
        apply congrArg ofMul
        apply Units.ext
        change φ (1 - (x : F)) = 1 - φ (x : F)
        rw [map_sub, map_one]
      change QuotientAddGroup.mk (unitsMap φ (ofMul (Units.mk0 (1 - (x : F)) hx)) ⊗ₜ[ℤ]
        unitsMap φ (ofMul x)) = _
      rw [hu]
      rfl))

/-- The value of the induced homomorphism on the class of `f ⊗ g`. -/
theorem map_mk (φ : F →+* F') (f g : Additive Fˣ) :
    map φ (QuotientAddGroup.mk (QuotientAddGroup.mk (f ⊗ₜ[ℤ] g))) =
      QuotientAddGroup.mk (QuotientAddGroup.mk (unitsMap φ f ⊗ₜ[ℤ] unitsMap φ g)) :=
  rfl

end AddCommGroup.ExteriorSquare.MatsumotoK2
