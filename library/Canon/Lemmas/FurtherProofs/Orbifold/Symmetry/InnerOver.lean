/-
Automorphisms of bundles over orbifolds which are gauge transformations over a set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Group

/-!
# Automorphisms which are inner over a set

The automorphisms of a bundle of quaternion algebras which are dual to a surface are conjugation
with unit sections off the surface.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.innerOver F R`: the automorphisms which are gauge
  transformations over the set `R`.
-/

open scoped Manifold Quaternion

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n} (F : QuaternionBundle T) [I.Boundaryless]

/-- The automorphisms of the bundle which are conjugation with sections of length one over the set
`R`. -/
def innerOver (R : Set M) : Subgroup (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) where
  carrier := {U | U ∈ F.automorphisms ∧ ∃ v : M → ℍ[ℝ], ∀ x ∈ R,
    F.IsSmoothAt v x ∧ ‖v x‖ = 1 ∧ ∀ q, U x q = v x * q * (v x)⁻¹}
  one_mem' := ⟨one_mem _, 1, fun x _ => ⟨isSmooth_one.isSmoothAt x, norm_one, fun q => by simp⟩⟩
  mul_mem' := by
    rintro U V ⟨hU, v, hv⟩ ⟨hV, w, hw⟩
    refine ⟨mul_mem hU hV, v * w, fun x hx => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hv x hx
    obtain ⟨h4, h5, h6⟩ := hw x hx
    exact ⟨isSmoothAt_mul h1 h4, by simp [h2, h5], fun q => by simp [h3, h6, mul_assoc]⟩
  inv_mem' := by
    rintro U ⟨hU, v, hv⟩
    refine ⟨inv_mem hU, fun x => (v x)⁻¹, fun x hx => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hv x hx
    have h0 : v x ≠ 0 := norm_ne_zero_iff.1 (by simp [h2])
    refine ⟨isSmoothAt_inv h1 h0, by simp [h2], fun q => (U x).injective ?_⟩
    show U x ((U x).symm q) = _
    rw [LinearIsometryEquiv.apply_symm_apply, h3]
    simp [mul_assoc, h0]

end FurtherProofs.Orbifold.QuaternionBundle
