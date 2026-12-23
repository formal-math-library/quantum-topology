import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Manifold3.OrientedSurgery
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Homology spheres by surgery on a knot

The first homology of the result of a Dehn surgery with coefficient `p / q` on a knot of the
3-sphere, measured in a zero-framed tube, is cyclic of order `|p|`.  Here the case `p = ± 1` is
recorded for the oriented surgery `Manifold3.IsOrientedDehnSurgery`: the result is an integral
homology sphere.

## Main results

* `FurtherProofs.DInvariant.Manifold3.isOrientedDehnSurgery_one_zero`: the surgery with
  coefficient `1 / 0` gives the oriented manifold back. -/

open scoped Manifold ContDiff Topology

open Set unitInterval

namespace FurtherProofs.DInvariant.Manifold3

open _root_.Manifold3

universe u

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- **The trivial surgery.**  Oriented Dehn surgery with coefficient `1 / 0` along every
component gives the oriented manifold back, for every link and every tube that preserves the
orientation: the new solid tori are the old ones. -/
theorem isOrientedDehnSurgery_one_zero (oY : Manifold.Orientation (𝓡 3) Y) {n : ℕ}
    {L : Knot.Link (𝓡 3) Y n} (T : Knot.Tube L) (hT : T.PreservesOrientation oY) :
    IsOrientedDehnSurgery oY T (fun _ => 1) (fun _ => 0) oY := by
  refine ⟨inferInstance, hT, Subtype.val, fun i => T i, fun _ => 0, fun _ => 1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact L.complement.isOpen.isOpenEmbedding_subtypeVal
  · exact contMDiff_subtype_val
  · exact ⟨oY.restrictOpens L.complement, Manifold.Orientation.restrictOpens_preserves oY _,
      Manifold.Orientation.restrictOpens_preserves oY _⟩
  · exact fun i => T.contMDiff_self i
  · exact hT
  · ext y
    simp only [Set.mem_union, Set.mem_range, Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hy : y ∈ L.complement
    · exact Or.inl ⟨⟨y, hy⟩, rfl⟩
    · right
      rw [Knot.Link.mem_complement] at hy
      push Not at hy
      obtain ⟨i, t, ht⟩ := hy
      exact ⟨i, (t, 0), by rw [T.core]; exact ht⟩
  · intro i; simp
  · intro i y t u θ hy
    rw [hy]
    simp

end FurtherProofs.DInvariant.Manifold3
