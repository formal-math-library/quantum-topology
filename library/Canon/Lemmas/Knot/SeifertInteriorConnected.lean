/-
A connected surface in a three-manifold stays connected when its boundary curves are removed;
in space it is then path connected.
-/
import Canon.Lemmas.Knot.SeifertBoundary
import Canon.Lemmas.Knot.SeifertForm
import Canon.Lemmas.Knot.SeifertSymplecticCurves

/-!
# The interior of a connected surface with boundary curves

Let `F` be a set in a three-manifold that is a smooth surface without boundary near its points
off a set `C` (`Knot.IsSurfaceAt`) and a smooth surface with boundary curve `C` near the points
of `C` (`Knot.IsSurfaceWithEdgeAt`).  Removing the boundary curves does not disconnect `F`: near
a point of `C` the surface is a half-disc, which stays connected without its edge.  And `F \ C`
is again a smooth surface, now without boundary, near each of its points, because a chart that
flattens `F` to a plane cannot meet `C`.

* `Knot.isPreconnected_diff_of_isSurfaceWithEdgeAt`: if `F` is connected then so is `F \ C`
  (the case of a Seifert surface of a knot is `Knot.IsSeifertSurface.isPreconnected_diff`).
* `Knot.IsSurfaceAt.diff_of_isSurfaceWithEdgeAt`: near a point where `F` is a surface without
  boundary, `F \ C` is one too.
* `Knot.isPathConnected_diff_of_isSurfaceWithEdgeAt`: for `F` connected in `ℝ³`, the set
  `F \ C` is path connected.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Knot

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F C : Set M}

/-- A connected set `F` which is a smooth surface with boundary curve `C` near every point of
`C` stays connected when `C` is removed: every point of `C` has a neighbourhood in which
`F \ C` is a connected half-disc with that point in its closure. -/
theorem isPreconnected_diff_of_isSurfaceWithEdgeAt (hF : IsPreconnected F)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) : IsPreconnected (F \ C) := by
  have hloc : ∀ k ∈ C, ∃ U : Set M, IsOpen U ∧ k ∈ U ∧
      IsPreconnected (U ∩ (F \ C)) ∧ k ∈ closure (U ∩ (F \ C)) := fun k hk =>
    (hedge k hk).exists_isOpen_isPreconnected_diff hk
  have hFS : F ⊆ closure (F \ C) := by
    intro x hx
    by_cases hxC : x ∈ C
    · obtain ⟨U, -, -, -, hcl⟩ := hloc x hxC
      exact closure_mono inter_subset_right hcl
    · exact subset_closure ⟨hx, hxC⟩
  rw [isPreconnected_closed_iff]
  rintro t t' ht ht' hSt ⟨a, haS, hat⟩ ⟨b, hbS, hbt'⟩
  by_contra hne
  have hcov : F ⊆ closure (F \ C ∩ t) ∪ closure (F \ C ∩ t') := by
    rw [← closure_union]
    refine hFS.trans (closure_mono fun x hx => ?_)
    rcases hSt hx with h1 | h1
    · exact Or.inl ⟨hx, h1⟩
    · exact Or.inr ⟨hx, h1⟩
  obtain ⟨x, hxF, hx1, hx2⟩ := isPreconnected_closed_iff.1 hF _ _
    isClosed_closure isClosed_closure hcov ⟨a, haS.1, subset_closure ⟨haS, hat⟩⟩
    ⟨b, hbS.1, subset_closure ⟨hbS, hbt'⟩⟩
  by_cases hxC : x ∈ C
  · obtain ⟨U, hU, hxU, hpre, -⟩ := hloc x hxC
    obtain ⟨a', ha', ha'U⟩ := mem_closure_iff.1 hx1 U hU hxU
    obtain ⟨b', hb', hb'U⟩ := mem_closure_iff.1 hx2 U hU hxU
    obtain ⟨c, hc, hct⟩ := isPreconnected_closed_iff.1 hpre t t' ht ht'
      (inter_subset_right.trans hSt) ⟨a', ⟨ha', ha'U.1⟩, ha'U.2⟩ ⟨b', ⟨hb', hb'U.1⟩, hb'U.2⟩
    exact hne ⟨c, hc.2, hct⟩
  · exact hne ⟨x, ⟨hxF, hxC⟩, closure_minimal inter_subset_right ht hx1,
      closure_minimal inter_subset_right ht' hx2⟩

/-- Near a point `p` where `F` is a smooth surface without boundary, the set `F \ C` is one as
well, when `F` is a smooth surface with boundary curve `C` near every point of `C`: a chart
that flattens `F` to a plane has no point of `C` in its domain. -/
theorem IsSurfaceAt.diff_of_isSurfaceWithEdgeAt {p : M} (h : IsSurfaceAt F p)
    (hedge : ∀ q ∈ C, IsSurfaceWithEdgeAt F C q) : IsSurfaceAt (F \ C) p := by
  obtain ⟨φ, hφ, hp, himg⟩ := h
  have hdisj : φ.source ∩ (F \ C) = φ.source ∩ F := by
    ext q
    refine ⟨fun hq => ⟨hq.1, hq.2.1⟩, fun hq => ⟨hq.1, hq.2, fun hqC => ?_⟩⟩
    exact (IsSurfaceAt.not_isSurfaceWithEdgeAt ⟨φ, hφ, hq.1, himg⟩ hqC) (hedge q hqC)
  exact ⟨φ, hφ, hp, by rw [hdisj, himg]⟩

end Manifold

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}

/-- **A connected surface without its boundary curves is path connected.**  Let `F` be a
connected set in `ℝ³` which is a smooth surface without boundary near its points off `C` and a
smooth surface with boundary curve `C` near the points of `C`.  Then `F \ C` is path connected:
it is connected, not empty, and a smooth surface without boundary near each of its points. -/
theorem isPathConnected_diff_of_isSurfaceWithEdgeAt (hFc : IsConnected F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) :
    IsPathConnected (F \ C) := by
  have hc : ConnectedSpace ↥(F \ C) := isConnected_iff_connectedSpace.1
    ⟨nonempty_diff_of_isSurfaceWithEdgeAt hFc.nonempty hedge,
      isPreconnected_diff_of_isSurfaceWithEdgeAt hFc.isPreconnected hedge⟩
  have hpc : PathConnectedSpace ↥(F \ C) :=
    pathConnectedSpace_of_surface (C := ∅)
      (fun p hp => (hint p hp.1).diff_of_isSurfaceWithEdgeAt hedge) (fun p hp => hp.elim)
  exact isPathConnected_iff_pathConnectedSpace.2 hpc

end Knot
