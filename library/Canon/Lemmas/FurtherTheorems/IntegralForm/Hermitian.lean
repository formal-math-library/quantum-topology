/-
The integral multiple of the Hermitian form of the SO(3) theory is Hermitian.
-/
import Canon.Lemmas.FurtherTheorems.IntegralForm.ConjClosed
import Canon.FurtherTheorems.IntegralForm

/-!
# The form `( , )` of the `SO(3)` theory is Hermitian

At a root of unity `A` of order `2p` the invariant of the 3-sphere is real.  So its inverse `𝒟` is
real, and the multiple `( , ) = 𝒟 ⟨ , ⟩` of the Hermitian form `⟨ , ⟩` is Hermitian.

## Main result

* `FurtherTheorems.IntegralForm.IsHermitianForm.isSymm`
-/

open BordismB WRT

namespace FurtherTheorems.IntegralForm

/-- The form `( , )` is Hermitian. -/
theorem IsHermitianForm.isSymm {p : ℕ} (hp : p ≠ 0) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {S : ExtendedSurface} {P : BandedPoints S}
    {B : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P →ₛₗ[starRingEnd ℂ] ℂ}
    (hB : IsHermitianForm p A P B) : B.flip.IsSymm := by
  obtain ⟨B₀, hB₀, rfl⟩ := hB
  refine ⟨fun x y => ?_⟩
  have h := hB₀.1.eq x y
  simp only [LinearMap.flip_apply, LinearMap.smul_apply, smul_eq_mul, map_mul] at h ⊢
  rw [h, sphereInv, map_inv₀, conj_eta hp hA]

end FurtherTheorems.IntegralForm
