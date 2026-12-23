/-
Metrics with cone angle `π` along a surface in `ℝ × S³` on the manifold over the orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.CoverForm
import Canon.Lemmas.FurtherProofs.SingularCobordism.ConeMetric

/-!
# The metric on the manifold over the orbifold

A metric on `ℝ × S³` with cone angle `π` along a surface is a smooth metric on the manifold over the
orbifold of the metric.

## Main result

* `FurtherProofs.Orbifold.IsStructureOf.exists_isFormAt`: the metric as a field of inner products.
-/

open scoped Quaternion
open Manifold SingularInstanton
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace ConeManifold

attribute [local instance] fact_finrank_four

variable {S : Set (ℝ × ℍ[ℝ])} {G : Gram4}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  (hD : IsStructureOf D S G)
include hD

/-- The regular points lie over the points off the surface. -/
theorem IsStructureOf.mem_regular_iff
    {y : Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D)} :
    y ∈ regular ↔ cylinderPoint (toManifold y) ∉ S :=
  ConeManifold.mem_regular_iff.trans (not_congr (hD.mem_zeros_iff _))

/-- The equations of the surface have square roots on the manifold over the orbifold. -/
theorem IsStructureOf.exists_isRootAt
    (y : Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D)) : ∃ w U ζ Q,
      cylinderPoint (toManifold y) ∈ U ∧ IsSurfaceFunctionOn S U ζ ∧ IsCoverMetric G U ζ Q ∧
        IsRootAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) toManifold
          (onCylinder ζ) w y := by
  obtain ⟨k, w, hk, hw⟩ := ConeManifold.isCoverAt y
  obtain ⟨U, ζ, Q, hU, hζ, hQ, h1⟩ := hD.exists_isCoverMetric hk
  refine ⟨w, U, ζ, Q, hU, hζ, hQ, hw.eventually_contMDiffAt_proj, hw.eventually_contMDiffAt, ?_,
    hw.eq_zero⟩
  filter_upwards [hw.eventually_sq,
    hw.eventually_contMDiffAt_proj.self_of_nhds.continuousAt.eventually h1] with z h2 h3
  exact h2.trans h3

/-- **The metric on the manifold over the orbifold.** -/
theorem IsStructureOf.exists_isFormAt {n : ℕ}
    (T : InstantonKnot.MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      (Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D)) n) :
    ∃ g, ∀ y : Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D),
      IsFormAt (frameLength G) g y ∧
        ∀ u : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) y, u ≠ 0 → 0 < g y u u := by
  refine ConeManifold.exists_isFormAt T fun y => ?_
  obtain ⟨w, U, ζ, Q, hU, hζ, hQ, hw⟩ := hD.exists_isRootAt y
  obtain ⟨B, hB, hBs, hBQ⟩ := exists_bilinear hQ.contDiff hQ.apply_smul
  set ψ := rootPoint toManifold w
  refine ⟨fun z => (B (ψ z)).toLinearMap₁₂.compl₁₂
    (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ × ℍ[ℝ] × ℂ) ψ z).toLinearMap
    (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ × ℍ[ℝ] × ℂ) ψ z).toLinearMap, ?_, ?_⟩
  · filter_upwards [hw.eventually_contMDiffAt_proj.eventually_nhds,
      hw.eventually_contMDiffAt.eventually_nhds, hw.eventually_sq.eventually_nhds,
      (contMDiff_toManifold y).continuousAt.eventually (eventually_cylinderPoint_mem hζ.1 hU)]
      with z h1 h2 h3 h4
    have hψ := contMDiffAt_rootPoint h1.self_of_nhds h2.self_of_nhds
    refine ⟨fun {ι X} hX i j => ?_, fun u v => hBs _ _ _, fun u hz => (hBQ _ _).trans ?_⟩
    · exact ((hB.contDiffAt.comp_contMDiffAt hψ).clm_apply
        (InstantonKnot.contMDiffAt_frameDeriv (hX i) hψ)).clm_apply
          (InstantonKnot.contMDiffAt_frameDeriv (hX j) hψ)
    · have h5 : w z ≠ 0 := fun h5 => hD.mem_regular_iff.1 hz
        ((hζ.2.2.1 _ _ (norm_toQuaternion_coe _) h4).1 (h3.self_of_nhds.symm.trans (by simp [h5])))
      exact hQ.apply_eq hζ h4 ⟨h1, h2, h3, fun v hv _ =>
        injective_mfderiv_toManifold hz (hv.trans (map_zero _).symm)⟩ h5
  · intro u hu
    exact (hQ.apply_pos hζ hU hw hu).trans_eq (hBQ _ _).symm

end FurtherProofs.Orbifold
