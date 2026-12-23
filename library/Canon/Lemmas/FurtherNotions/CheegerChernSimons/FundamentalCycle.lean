/-
Fundamental cycles of compact manifolds with boundary.
-/
import Canon.Lemmas.Lasagna.Decomposition.SurfaceCycle
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Triangulation.BoundarySigns

/-!
# Fundamental cycles of compact manifolds with boundary

Every compact oriented smooth manifold with boundary, of any dimension and in any universe, has a
fundamental cycle: the boundary has a collar, and a chain that represents the orientation off the
collar is pushed onto the manifold by the collapse of the collar.

## Main results

* `Manifold.small_of_compactSpace`: a compact manifold is as small as its model space.
* `Manifold.exists_isFundamentalCycle_halfSpace`: the fundamental cycle.
-/

open scoped Manifold ContDiff
open Set Module AlgebraicTopology

universe u

noncomputable section

namespace Manifold

/-- A compact space with charts in a small space is small. -/
theorem small_of_compactSpace (H : Type) [TopologicalSpace H] (M : Type u) [TopologicalSpace M]
    [CompactSpace M] [ChartedSpace H M] : Small.{0} M := by
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x : M => (chartAt H x).source)
    (fun x => (chartAt H x).open_source) fun x _ => mem_iUnion.2 ⟨x, mem_chart_source H x⟩
  have hF' : ∀ x : M, ∃ i : F, x ∈ (chartAt H (i : M)).source := fun x => by
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 (hF (mem_univ x))
    exact ⟨⟨i, hi⟩, hx⟩
  choose i hi using hF'
  refine small_of_injective (f := fun x => ((Finite.equivFin F (i x)), chartAt H (i x : M) x))
    fun x y h => ?_
  have h1 : i x = i y := (Finite.equivFin F).injective (congrArg Prod.fst h)
  have h2 : chartAt H (i x : M) x = chartAt H (i y : M) y := congrArg Prod.snd h
  rw [← h1] at h2
  exact (chartAt H (i x : M)).injOn (hi x) (h1 ▸ hi y) h2

/-- **Every compact oriented manifold with boundary has a fundamental cycle.** -/
theorem exists_isFundamentalCycle_halfSpace {m : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
    (o : Orientation (𝓡∂ (m + 1)) M) :
    ∃ z : singularChain M (m + 1), IsFundamentalCycle o z := by
  have := small_of_compactSpace (EuclideanHalfSpace (m + 1)) M
  let e : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  let _ := e.chartedSpacePullback (H := EuclideanHalfSpace (m + 1))
  have := Homeomorph.isManifold_pullback (I := 𝓡∂ (m + 1)) e ∞
  have : CompactSpace (Shrink.{0} M) := e.symm.compactSpace
  have : T2Space (Shrink.{0} M) := e.symm.t2Space
  obtain ⟨o₀, ho₀⟩ := exists_orientation_comp (I := 𝓡∂ (m + 1)) e (fun _ => rfl) o
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary (Shrink.{0} M)) :=
    BoundaryChart.boundaryChartedSpace (m + 1) (Shrink.{0} M)
  have : CompactSpace ((𝓡∂ (m + 1)).boundary (Shrink.{0} M)) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ (m + 1)) (n := ∞) (by simp)).isCompact
  obtain ⟨c, hc, hopen, h0, hpos⟩ := exists_collar_boundary_halfSpace (m := m) (M := Shrink.{0} M)
  obtain ⟨z, hz⟩ := exists_isFundamentalCycle_of_boundary_collar o₀ finrank_euclideanSpace_fin hc
    hopen.injective (by
      ext x
      constructor
      · intro hx
        exact ⟨(halfLineMk 0, ⟨x, hx⟩), halfLineCoord_mk_of_nonneg le_rfl, h0 _⟩
      · rintro ⟨p, hp, rfl⟩
        have hp1 : p.1 = halfLineMk 0 := halfLine_ext
          ((show halfLineCoord p.1 = 0 from hp).trans (halfLineCoord_mk_of_nonneg le_rfl).symm)
        have hp' : p = (halfLineMk 0, p.2) := Prod.ext hp1 rfl
        rw [hp', h0]
        exact p.2.2)
  exact ⟨_, (isFundamentalCycle_transfer_iff e (fun _ => rfl) ho₀ z).2 hz⟩

end Manifold

end
