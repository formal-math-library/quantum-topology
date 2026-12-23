/-
Closed surfaces embedded in a Heegaard surface.
-/
import Canon.Lemmas.Manifold3.HeegaardSurfaceClosed
import Canon.Lemmas.Surface.PlanarPoint

/-!
# Closed surfaces in a Heegaard surface

By invariance of domain a compact surface without boundary that is embedded in a connected
surface fills it.

## Main results

* `FurtherTheory.isPlanarAt_of_boundaryless`: the points of a surface without boundary are planar.
* `FurtherTheory.range_eq_of_isHeegaardSplitting`: a closed surface embedded in a Heegaard surface
  is the whole of it.
-/

open Set Topology
open scoped Manifold

namespace FurtherTheory

/-- The points of a surface whose model has no boundary are planar. -/
theorem isPlanarAt_of_boundaryless {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless] [TopologicalSpace S]
    [ChartedSpace H S] (hE : Module.finrank ℝ E = 2) (x : S) : Surface.IsPlanarAt x := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  exact ⟨(chartAt H x).transHomeomorph (I.toHomeomorph.trans
    (ContinuousLinearEquiv.ofFinrankEq (hE.trans finrank_euclideanSpace_fin.symm)).toHomeomorph),
    mem_chart_source H x⟩

/-- A nonempty compact surface without boundary embedded in a Heegaard surface fills it. -/
theorem range_eq_of_isHeegaardSplitting {M S : Type*} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace S] [CompactSpace S] [Nonempty S] {g : ℕ} {H₁ H₂ : Set M}
    (hH : Manifold3.IsHeegaardSplitting g H₁ H₂) (hS : ∀ x : S, Surface.IsPlanarAt x)
    {e : S → M} (he : IsEmbedding e) (hr : range e ⊆ H₁ ∩ H₂) : range e = H₁ ∩ H₂ := by
  obtain ⟨ι⟩ := hH.nonempty_homeomorph_inter_standard
  have : PathConnectedSpace (Surface.standard g) :=
    isPathConnected_iff_pathConnectedSpace.1 (Surface.StandardModel.isPathConnected_carrier g)
  have : PathConnectedSpace ↥(H₁ ∩ H₂) := ι.symm.surjective.pathConnectedSpace ι.symm.continuous
  have hA : ∀ y : ↥(H₁ ∩ H₂), Surface.IsPlanarAt y := fun y => by
    obtain ⟨φ, hφ⟩ := Surface.StandardModel.exists_chart g (ι y)
    exact ⟨ι.toOpenPartialHomeomorph.trans φ, ⟨trivial, hφ⟩⟩
  let j : S → ↥(H₁ ∩ H₂) := fun x => ⟨e x, hr ⟨x, rfl⟩⟩
  have hj : IsEmbedding j := .codRestrict he _ _
  have ho : IsOpen (range j) := isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨x, rfl⟩ := hy
    exact Surface.IsPlanarAt.mem_nhds_of_subtype (mem_range_self x) (hA _)
      ((Surface.isPlanarAt_homeomorph_iff hj.toHomeomorph).2 (hS x))
  have hu : range j = univ :=
    (IsClopen.eq_univ ⟨(isCompact_range hj.continuous).isClosed, ho⟩ (range_nonempty j))
  refine Subset.antisymm hr fun y hy => ?_
  obtain ⟨x, hx⟩ := hu.ge (mem_univ (⟨y, hy⟩ : ↥(H₁ ∩ H₂)))
  exact ⟨x, congrArg Subtype.val hx⟩

end FurtherTheory
