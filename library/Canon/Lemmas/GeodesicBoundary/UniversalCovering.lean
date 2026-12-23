/-
The convex region of an orbit space is its universal covering space.
-/
import Canon.Hyperbolic.GeodesicBoundary.Atlas
import Canon.Lemmas.GeodesicBoundary.Orbit
import Canon.Lemmas.Hyperbolic.InfiniteCone.Interp

/-!
# The universal covering of an orbit space of a convex region

Let `M` be the orbit space of a convex region `D` of hyperbolic 3-space `H³`.  The region is
contractible, because the segments from one of its points depend continuously on their ends, and so
the projection from `D` to `M` is a universal covering.

## Main results

* `ComparisonTheorems.GeodesicBoundary.contractibleSpace_of_convex`: a convex region is contractible.
* `ComparisonTheorems.GeodesicBoundary.isUniversalCovering_regionProj`: the projection is a universal
  covering.
* `ComparisonTheorems.GeodesicBoundary.isDevelopingMap_regionProj`: the inclusion of the region in `H³` is
  a developing map as soon as it is a development.
-/

open Hyperbolic

namespace ComparisonTheorems.GeodesicBoundary

/-- A convex region of `H³` is contractible. -/
theorem contractibleSpace_of_convex {D : Set UpperHalfSpace} (hne : D.Nonempty)
    (hconv : ∀ p ∈ D, ∀ q ∈ D, ∀ x, dist p x + dist x q = dist p q → x ∈ D) :
    ContractibleSpace D := by
  obtain ⟨x, hx⟩ := hne
  have hX : ∀ (x : UpperHalfSpace) (r : ℝ), 0 < r → HypConvex.IsHypBall x r :=
    fun x r hr => UpperHalfSpace.isHypBall x hr
  choose c hc using fun p : D => HypConvex.exists_segment_of_forall hX x (p : UpperHalfSpace)
  have hmem : ∀ (p : D) (t : unitInterval), c p t ∈ D := fun p t => hconv x hx p p.2 _ (by
    rw [(hc p).dist_left t.2, (hc p).dist_right t.2]
    ring)
  have hcont : Continuous fun q : unitInterval × D => (⟨c q.2 q.1, hmem q.2 q.1⟩ : D) := by
    refine continuous_iff_continuousAt.2 fun ⟨t, p⟩ => tendsto_iff_dist_tendsto_zero.2 <|
      squeeze_zero (g := fun q => dist q.2 p + |(q.1 : ℝ) - t| * dist x p) (fun _ => dist_nonneg)
        (fun q => ?_) (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    have h := HypConvex.dist_le_interp_of_forall hX (hc q.2) (hc p) q.1.2
    rw [dist_self, mul_zero, zero_add] at h
    exact (dist_triangle _ (c p q.1) _).trans (add_le_add
      (h.trans (mul_le_of_le_one_left dist_nonneg q.1.2.2)) ((hc p).dist_eq _ q.1.2 _ t.2).le)
  exact (contractible_iff_id_nullhomotopic _).2 ⟨⟨x, hx⟩, ⟨ContinuousMap.Homotopy.symm
    { toContinuousMap := ⟨_, hcont⟩
      map_zero_left := fun p => Subtype.ext (hc p).zero
      map_one_left := fun p => Subtype.ext (hc p).one }⟩⟩

variable {M : Type*} [TopologicalSpace M]

/-- The region `D` of an orbit space `D/Γ` is its universal covering space. -/
theorem isUniversalCovering_regionProj (T : GeodesicBoundaryStructure M) (x : region T) :
    IsUniversalCovering (regionProj T) x (regionProj T x) := by
  have : ContractibleSpace (region T) := contractibleSpace_of_convex ⟨x, x.2⟩ T.convex
  let := T.domainAction
  exact ⟨(isQuotientCoveringMap_proj T).isCoveringMap, .ofContractible _, rfl⟩

/-- If the inclusion of the region in `H³` is a development along the projection, then it is a
developing map. -/
theorem isDevelopingMap_regionProj {T : GeodesicBoundaryStructure M} {S : Atlas M}
    (h : S.IsDevelopment (regionProj T) Subtype.val) :
    S.IsDevelopingMap (regionProj T) Subtype.val :=
  ⟨⟨⟨_, T.isClosed.frontier_subset T.frontier_nonempty.some_mem⟩,
    isUniversalCovering_regionProj T _⟩, h⟩

end ComparisonTheorems.GeodesicBoundary
