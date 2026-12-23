import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# Automorphisms of a von Neumann algebra that are implemented by a unitary operator

## Main definitions

* `FurtherTheorems.IndexFour.IsImplementedBy`: the automorphism is conjugation by a unitary operator
  on the Hilbert space, which need not belong to the algebra.
-/

namespace FurtherTheorems.IndexFour

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : VonNeumannAlgebra H} {θ η : P.toStarSubalgebra ≃⋆ₐ[ℂ] P.toStarSubalgebra}
  {U V : H →L[ℂ] H}

/-- The automorphism `θ` is implemented by the unitary operator `U`. -/
structure IsImplementedBy (θ : P.toStarSubalgebra ≃⋆ₐ[ℂ] P.toStarSubalgebra) (U : H →L[ℂ] H) :
    Prop where
  /-- `U` is an isometry. -/
  star_mul_self : star U * U = 1
  /-- `U` is a coisometry. -/
  mul_star_self : U * star U = 1
  /-- `θ` is conjugation by `U`. -/
  coe_apply : ∀ x, (θ x : H →L[ℂ] H) = U * x * star U

/-- The identity implements the identity. -/
theorem isImplementedBy_one :
    IsImplementedBy (1 : P.toStarSubalgebra ≃⋆ₐ[ℂ] P.toStarSubalgebra) 1 :=
  ⟨by simp, by simp, fun x => by simp⟩

namespace IsImplementedBy

/-- A product of unitaries implements the composite. -/
theorem mul (hθ : IsImplementedBy θ U) (hη : IsImplementedBy η V) :
    IsImplementedBy (θ * η) (U * V) where
  star_mul_self := by
    rw [star_mul, mul_assoc, ← mul_assoc (star U), hθ.star_mul_self, one_mul, hη.star_mul_self]
  mul_star_self := by
    rw [star_mul, mul_assoc, ← mul_assoc V, hη.mul_star_self, one_mul, hθ.mul_star_self]
  coe_apply x := by
    rw [star_mul, StarAlgEquiv.mul_apply, hθ.coe_apply, hη.coe_apply]
    simp only [mul_assoc]

/-- Conjugation by the unitary keeps the algebra. -/
theorem mul_mul_star_mem (hθ : IsImplementedBy θ U) {x : H →L[ℂ] H} (hx : x ∈ P) :
    U * x * star U ∈ P :=
  hθ.coe_apply ⟨x, hx⟩ ▸ (θ ⟨x, hx⟩).2

/-- Conjugation by the adjoint implements the inverse. -/
theorem coe_symm_apply (hθ : IsImplementedBy θ U) (x : P.toStarSubalgebra) :
    (θ.symm x : H →L[ℂ] H) = star U * x * U := by
  obtain ⟨x, rfl⟩ : ∃ y, θ y = x := ⟨θ.symm x, θ.apply_symm_apply x⟩
  rw [θ.symm_apply_apply, hθ.coe_apply]
  simp only [← mul_assoc]
  rw [hθ.star_mul_self, one_mul, mul_assoc, hθ.star_mul_self, mul_one]

/-- Conjugation by the adjoint keeps the algebra. -/
theorem star_mul_mul_mem (hθ : IsImplementedBy θ U) {x : H →L[ℂ] H} (hx : x ∈ P) :
    star U * x * U ∈ P :=
  hθ.coe_symm_apply ⟨x, hx⟩ ▸ (θ.symm ⟨x, hx⟩).2

end IsImplementedBy

end FurtherTheorems.IndexFour
