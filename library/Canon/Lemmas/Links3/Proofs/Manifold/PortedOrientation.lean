import Canon.Lemmas.Port.Compare.LocalDegree
import Canon.Lemmas.Port.Compare.SmoothOrientation
import Canon.Lemmas.Port.Notions.TQFT.Circle
import Canon.Lemmas.Topology.LocalDegree
import Canon.Surface.Torus

/-!
# Ported notions about orientations

The ported notion of a map that preserves orientation at a point looks at the small spheres around
the point, one at a time. The official notion looks at a punctured ball. The two agree exactly for
the maps that are continuous near the point, and differ for other maps. The ported orientation of
the circle is the official one.

## Main results

* `Published3.Links.isOrientationPreservingAt_iff_port`: the official notion is the ported one
  together with continuity near the point.
* `Published3.Links.exists_port_not_isOrientationPreservingAt`: a map with the ported property that
  is not continuous.
* `Published3.Links.circleOrientation_toPort`: the two orientations of the circle are equal.
-/

noncomputable section

open Filter Topology Module
open scoped Manifold

namespace Published3.Links

variable {n : ℕ}

/-- **Local degree one.** A map of Euclidean space preserves orientation at a point in the official
sense exactly when it does so in the ported sense and is continuous near the point. -/
theorem isOrientationPreservingAt_iff_port
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n)} :
    IsOrientationPreservingAt g p ↔
      Port.IsOrientationPreservingAt g p ∧ ∀ᶠ y in 𝓝 p, ContinuousAt g y :=
  ⟨fun h => ⟨Port.Compare.portPreservingAt_of_preservingAt h, h.eventually_continuousAt⟩,
    fun h => Port.Compare.preservingAt_of_portPreservingAt h.2 h.1⟩

/-- **Maps that are not continuous.** The map `v ↦ v / ‖v‖` of a Euclidean space of positive
dimension preserves orientation at the origin in the ported sense, but not in the official sense. -/
theorem exists_port_not_isOrientationPreservingAt [NeZero n] :
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Port.IsOrientationPreservingAt g 0 ∧ ¬ IsOrientationPreservingAt g 0 := by
  refine ⟨fun v => ‖v‖⁻¹ • v, ?_, fun h => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    refine ⟨Port.sphereToPunctured n, fun u => ?_, .refl _⟩
    have hr' : (0 : ℝ) < r := hr
    have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere u
    simp [norm_smul, hu, abs_of_pos hr', smul_smul, inv_mul_cancel₀ hr'.ne',
      Port.sphereToPunctured]
  · have h1 : Tendsto (fun v : EuclideanSpace ℝ (Fin n) => ‖‖v‖⁻¹ • v‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa using h.1.norm.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun v : EuclideanSpace ℝ (Fin n) => ‖‖v‖⁻¹ • v‖) (𝓝[≠] 0) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    exact zero_ne_one (tendsto_nhds_unique h1 h2)

/-- **The oriented circle.** The ported counterclockwise orientation of the circle is the official
one. -/
theorem circleOrientation_toPort :
    Surface.circleOrientation.toPort = Port.TQFT.circleOrientation := by
  refine Port.ManifoldOrientation.ext (funext fun z => ?_)
  have h : Port.TQFT.circleOrientation.orient z =
      Port.pushOrientation (Port.TQFT.circleVelocityEquiv z) Port.realOrientation := rfl
  rw [Manifold.Orientation.toPort_orient, h, Port.pushOrientation, Port.realOrientation,
    ← Basis.orientation_map, ← Basis.orientation_reindex]
  refine congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => ?_)
  refine ((Basis.reindex_apply _ _ _).trans (Surface.circleFrame_apply _ _)).trans (Eq.symm ?_)
  erw [Basis.reindex_apply, Basis.map_apply, Basis.reindex_apply, Basis.singleton_apply]
  rfl

end Published3.Links
