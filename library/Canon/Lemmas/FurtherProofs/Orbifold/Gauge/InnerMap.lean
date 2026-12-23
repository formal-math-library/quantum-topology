/-
Gauge transformations as automorphisms of bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.InnerMap
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMap

/-!
# Gauge transformations as maps of bundles over orbifolds

Conjugation with a gauge transformation of determinant one is an automorphism of the bundle.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.isBundleMap_of_mem_gaugeGroup`
-/

open scoped Manifold Quaternion

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T} {u : M → ℍ[ℝ]}

/-- **Conjugation with a gauge transformation** is an automorphism of the bundle. -/
theorem isBundleMap_of_mem_gaugeGroup [I.Boundaryless] (hu : u ∈ F.gaugeGroup)
    {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : ∀ x q, (U x).symm q = (u x)⁻¹ * q * u x) :
    F.IsBundleMap F (.refl M) U (fun _ => 1) (F.gaugeTransform u 0) := by
  have h1 := InstantonKnot.QuaternionBundle.isBundleMap_of_mem_gaugeGroup
    (comp_proj_mem_gaugeGroup hu) fun y => hU (proj y)
  have h2 (y : Cover I M) :
      F.onCover.gaugeTransform (u ∘ proj) 0 y = F.gaugeTransform u 0 (proj y) :=
    (congrFun (gaugeTransform_comp_proj hu.1 0) y).symm
  refine ⟨fun {x} _ => ⟨_, _, _, _, isLift_refl x, h1, fun {y} _ _ => ⟨rfl, rfl, h2 y⟩⟩,
    fun x => ?_, fun x i => ?_⟩
  · exact proj_lift (I := I) x ▸ h1.map_mul (lift x)
  · exact proj_lift (I := I) x ▸ h2 _ ▸ h1.re_eq_zero (lift x) i

end FurtherProofs.Orbifold.QuaternionBundle
