import Canon.Published3.Comodule.Cocentral

/-!
# Cocentral maps: the counit and compositions
-/

open TensorProduct Coalgebra

namespace Published3

variable {R C D E : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid D] [Module R D] [Coalgebra R D] [AddCommMonoid E] [Module R E] [Coalgebra R E]

/-- The counit is cocentral. -/
theorem isCocentral_counit : IsCocentral (counitCoalgHom R C) :=
  LinearMap.ext fun c => (rTensor_counit_comul c).trans
    ((LinearMap.rTensor_comm (counit (R := R) (A := C)) (comul c)).trans
      (congrArg (TensorProduct.comm R C R) (lTensor_counit_comul c))).symm

/-- A cocentral map followed by any other map is cocentral. -/
theorem IsCocentral.comp {π : C →ₗc[R] D} (h : IsCocentral π) (ρ : D →ₗc[R] E) :
    IsCocentral (ρ.comp π) := by
  have h1 : (ρ.comp π).toLinearMap.rTensor C =
      ρ.toLinearMap.rTensor C ∘ₗ π.toLinearMap.rTensor C := LinearMap.rTensor_comp ..
  rw [IsCocentral, h1, LinearMap.comp_assoc, h, LinearMap.comp_assoc]

end Published3
