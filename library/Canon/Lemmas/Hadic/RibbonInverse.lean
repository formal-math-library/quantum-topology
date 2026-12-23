/-
The inverse of a ribbon element of a topological Hopf algebra.
-/
import Canon.Hadic.RibbonElement

/-!
# The inverse of a ribbon element

A ribbon element `v` of a topological Hopf algebra over `k⟦X⟧` is invertible, and its inverse is
central, fixed by the antipode, and has the coproduct `(v⁻¹ ⊗̂ v⁻¹) R₂₁ R`.
-/

open PowerSeries

namespace Hadic.RibbonInverse

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}
  {R : completedTensor k A A} {v : A}

/-- A ribbon element is invertible. -/
theorem isUnit (hS : IsAntipode k Δ ε S)
    (hv : IsRibbonElement k Δ ε S R v) : IsUnit v := by
  have h := (hv.toIsUniversalRMatrix.isUnit_drinfeldElement k hS).mul
    (hv.toIsUniversalRMatrix.isUnit_antipode_drinfeldElement k hS)
  rw [← hv.sq] at h
  exact ((Commute.refl v).isUnit_mul_iff.1 h).1

/-- The inverse of a ribbon element is central. -/
theorem central (hS : IsAntipode k Δ ε S)
    (hv : IsRibbonElement k Δ ε S R v) (a : A) : Ring.inverse v * a = a * Ring.inverse v := by
  obtain ⟨u, rfl⟩ := isUnit hS hv
  rw [Ring.inverse_unit]
  exact (Commute.units_inv_left (show Commute (u : A) a from hv.central a)).eq

/-- The antipode fixes the inverse of a ribbon element. -/
theorem antipode_eq (hS : IsAntipode k Δ ε S)
    (hv : IsRibbonElement k Δ ε S R v) : S (Ring.inverse v) = Ring.inverse v := by
  have hu := isUnit hS hv
  have h := hS.map_mul k v (Ring.inverse v)
  rw [Ring.mul_inverse_cancel _ hu, hS.map_one, hv.antipode_eq] at h
  calc S (Ring.inverse v) = S (Ring.inverse v) * (v * Ring.inverse v) := by
        rw [Ring.mul_inverse_cancel _ hu, mul_one]
    _ = Ring.inverse v := by rw [← mul_assoc, ← h, one_mul]

/-- The coproduct of the inverse of a ribbon element. -/
theorem comul_eq (hS : IsAntipode k Δ ε S)
    (hv : IsRibbonElement k Δ ε S R v) : Δ (Ring.inverse v) =
      tmul k (Ring.inverse v) (Ring.inverse v) * (completedTensorComm k A A R * R) := by
  have hu := isUnit hS hv
  have h1 : Δ v * Δ (Ring.inverse v) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel _ hu, map_one]
  have h2 : tmul k (Ring.inverse v) (Ring.inverse v) * tmul k v v = 1 := by
    rw [tmul_mul_tmul, Ring.inverse_mul_cancel _ hu, tmul_one_one]
  calc Δ (Ring.inverse v) = tmul k (Ring.inverse v) (Ring.inverse v) * tmul k v v *
        Δ (Ring.inverse v) := by rw [h2, one_mul]
    _ = _ := by rw [← hv.comul, mul_assoc, mul_assoc, h1, mul_one]

end Hadic.RibbonInverse
