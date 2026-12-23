/-
The group of automorphisms of a bundle over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapTrans

/-!
# Automorphisms of bundles over orbifolds

The automorphisms of a bundle of quaternion algebras are a group.  The gauge transformations of
determinant one give a subgroup.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.automorphisms F`: all automorphisms.
* `FurtherProofs.Orbifold.QuaternionBundle.innerAutomorphisms F`: conjugation with the gauge
  transformations.
-/

open scoped Manifold Quaternion

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n} (F : QuaternionBundle T)

private theorem isBundleMap_refl :
    F.IsBundleMap F (.refl M) 1 (fun _ => 1) 0 where
  exists_lift {x} _ := by
    refine ⟨_, 1, fun _ => 1, 0, OrbifoldSpace.isLift_refl x, ⟨contMDiff_id.contMDiffOn,
      contMDiff_id.contMDiffOn, fun {y} i _ => ?_, fun _ _ _ => rfl, fun k l y _ hk hl => ?_,
        fun _ _ => rfl, fun {y φ} i _ _ => ?_⟩, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
    · show mfderiv I I id y _ = _
      simp [Matrix.one_apply]
      rfl
    · exact F.cover.contMDiffAt_change hk hl
    · simp [Matrix.one_apply, Ring.lie_def]
      rfl
  map_mul _ _ _ := rfl
  re_eq_zero _ _ := rfl

variable [I.Boundaryless]

/-- The automorphisms of the bundle. -/
def automorphisms : Subgroup (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) where
  carrier := {U | ∃ b, F.IsBundleMap F (.refl M) U (fun _ => 1) b}
  one_mem' := ⟨0, F.isBundleMap_refl⟩
  mul_mem' := by
    rintro U V ⟨b, hb⟩ ⟨c, hc⟩
    have h1 := hc.trans hb
    simp only [OpenPartialHomeomorph.refl_trans, mul_one] at h1
    exact ⟨_, h1⟩
  inv_mem' := by
    rintro U ⟨b, hb⟩
    have h1 := hb.symm (MetricBundle.AgreesAlong.refl F.toMetricBundle).isPositive
    simp only [inv_one] at h1
    exact ⟨_, h1⟩

/-- Conjugation with the gauge transformations of determinant one. -/
def innerAutomorphisms : Subgroup (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) where
  carrier := {U | ∃ v ∈ F.gaugeGroup, ∀ x q, U x q = v x * q * (v x)⁻¹}
  one_mem' := ⟨1, one_mem _, fun x q => by simp⟩
  mul_mem' := by
    rintro U V ⟨v, hv, hU⟩ ⟨w, hw, hV⟩
    exact ⟨v * w, mul_mem hv hw, fun x q => by simp [hU, hV, mul_assoc]⟩
  inv_mem' := by
    rintro U ⟨v, hv, hU⟩
    refine ⟨_, inv_mem_gaugeGroup hv, fun x q => (U x).injective ?_⟩
    have h0 := ne_zero_of_mem_gaugeGroup hv x
    show U x ((U x).symm q) = _
    rw [LinearIsometryEquiv.apply_symm_apply, hU]
    simp [mul_assoc, h0]

end FurtherProofs.Orbifold.QuaternionBundle
