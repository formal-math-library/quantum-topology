/-
The hyperbolic volume of an orientable 3-manifold.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Canon.Bridge.Proofs.Hyperbolic.FiniteVolumeInvariance
import Canon.Hyperbolic.Volume
import Canon.Lemmas.Hyperbolic.StructureHausdorff
import Canon.Lemmas.Hyperbolic.StructureMetric
import Canon.Lemmas.Manifold3.BoundaryPlaneManifold

/-!
# The hyperbolic volume of a 3-manifold

All complete hyperbolic structures on an orientable 3-manifold with one of finite volume have the
same volume.  So the hyperbolic volume of the manifold is the volume of this structure.

* `Hyperbolic.volume_eq_of_completeStructure`: it is the volume of every complete structure.
* `Hyperbolic.volume_eq_iff_metric`: it is the volume of every complete hyperbolic metric.
-/

open Metric MeasureTheory
open scoped ENNReal MeasureTheory

universe u

namespace Hyperbolic

variable {X : Type} [TopologicalSpace X]

/-- **The hyperbolic volume of an orientable 3-manifold** is the volume of each of its complete
hyperbolic structures, if one of them has finite volume. -/
theorem volume_eq_of_completeStructure (hX : Nonempty (TopManifold.Orientation 3 X))
    (S : CompleteStructure X) (hS : Hyperbolic.volume X < ⊤) :
    Hyperbolic.volume X = S.volume := by
  obtain ⟨S₀, hS₀⟩ := iInf_lt_iff.1 hS
  have := S.t2Space_and_secondCountableTopology.1
  have hX' : Canon.IsOrientableManifold 3 X :=
    (Export.isOrientableManifold_iff_orientation (by norm_num)).2 ⟨S.isTopologicalManifold, hX⟩
  refine le_antisymm (iInf_le _ S) (le_iInf fun S' => le_of_eq ?_)
  rw [S₀.volume_eq_of_isOrientableManifold S hX' hS₀,
    S₀.volume_eq_of_isOrientableManifold S' hX' hS₀]

/-- **The hyperbolic volume and complete hyperbolic metrics.**  An orientable 3-manifold has the
finite hyperbolic volume `v` if and only if it is homeomorphic to a complete connected metric space
of volume `v` in which every point is the centre of a ball isometric to a ball of hyperbolic
3-space.  The volume of the metric space is its three-dimensional Hausdorff measure. -/
theorem volume_eq_iff_metric (hX : Nonempty (TopManifold.Orientation 3 X)) {v : ℝ≥0∞}
    (hv : v < ⊤) :
    Hyperbolic.volume X = v ↔
      ∃ (Y : Type) (_ : MetricSpace Y) (_ : MeasurableSpace Y) (_ : BorelSpace Y),
        Nonempty (X ≃ₜ Y) ∧ CompleteSpace Y ∧ ConnectedSpace Y ∧ μHE[3] (Set.univ : Set Y) = v ∧
        ∀ y : Y, ∃ ε : ℝ, 0 < ε ∧ ∃ f : Y → UpperHalfSpace,
          (∀ a ∈ ball y ε, ∀ b ∈ ball y ε, dist (f a) (f b) = dist a b) ∧
            f '' ball y ε = ball (f y) ε := by
  rw [← CompleteStructure.exists_volume_eq_iff_metric]
  constructor
  · rintro rfl
    obtain ⟨S, -⟩ := iInf_lt_iff.1 hv
    exact ⟨S, (volume_eq_of_completeStructure hX S hv).symm⟩
  · rintro ⟨S, rfl⟩
    exact volume_eq_of_completeStructure hX S ((iInf_le _ S).trans_lt hv)

end Hyperbolic
