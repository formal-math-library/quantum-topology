/-
The Khovanov obstruction to embedded spheres that generate the homology of a trace.
-/
import Canon.Lemmas.Kirby.ExoticTrace.CocoreSurface.Surface
import Canon.Lemmas.Kirby.ExoticTrace.LeeBound.ParallelBound
import Canon.Lemmas.Kirby.KnotTraceData
import Canon.Lemmas.Kirby.ZeroTrace.Gluing

/-!
# The obstruction from the Khovanov homology of cables

If an embedded sphere generates the second homology of the `(-1)`-trace of a knot `K` then some
`2r + 1` parallels of `K` bound holed discs in the ball with any `r` of them reversed, and the
Khovanov homology of the cables of a diagram of the mirror image of `K` with writhe `1` is large.
So an upper bound below this for every `r` rules out the sphere.

## Main results

* `Kirby.IsKnotTrace.exists_traceGluing`: a knot trace is glued along a tube.
* `Kirby.ExoticTrace.not_surjective_homologyMap_of_sum_finrank_lt`: the obstruction.
-/

open Metric Diagram Diagram.PD Module
open AlgebraicTopology (singularChainMap)
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {n : ℤ}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]

/-- An `n`-trace is glued from the ball and one handle along a tube whose parallel links the knot
`n` times. -/
theorem IsKnotTrace.exists_traceGluing [IsManifold (𝓡∂ 4) 1 W]
    {o : Manifold.Orientation (𝓡∂ 4) W} (h : IsKnotTrace K n W o) :
    ∃ T : Knot.Tube K, (T.corePair 0).sphereLinkingNumber 0 1 = n ∧
      Nonempty (TraceGluing T W) := by
  obtain ⟨-, T, hlk, φ, g, η, hg, hη, hgd, hηd, -⟩ := isKnotTrace_iff.1 h
  exact ⟨T, hlk, ⟨⟨φ, g, η, hg, hη, hgd, hηd⟩⟩⟩

namespace ExoticTrace

/-- **The obstruction.**  Let the code `P` be a diagram of the mirror image of `K` of writhe `1`.
If for every `r` the cable with `2r + 1` copies, oriented with the negative crossings of `r`
reversed copies, has less than `2 * C(2r+1, r)` dimensions of rational Khovanov homology in
homological degree `0` and quantum degrees at least `-1 - 2r`, then no sphere smoothly embedded in
the interior of a `(-1)`-trace of `K` generates the second homology of the trace. -/
theorem not_surjective_homologyMap_of_sum_finrank_lt {P : PD} {o : P.Orientation}
    (hP : P.IsDiagramOfSphere o K.sphereMirror) (hw : P.writhe o = 1)
    (hbound : ∀ (r : ℕ) (oδ : (P.cable fun _ => 2 * r + 1).Orientation),
      ((Finset.univ.filter fun c => (P.cable fun _ => 2 * r + 1).sign oδ c = -1).card : ℤ) =
          (2 * r + 1) ^ 2 * (Finset.univ.filter fun c => P.sign o c = -1).card +
            2 * P.writhe o * r * (r + 1) →
      ∀ M : ℤ, ∑ j ∈ Finset.Icc (-1 - 2 * (r : ℤ)) M,
        finrank ℚ (KhovanovB.homology ℚ (P.cable fun _ => 2 * r + 1) oδ 0 j) <
          2 * Nat.choose (2 * r + 1) r)
    [IsManifold (𝓡∂ 4) 1 W] {oW : Manifold.Orientation (𝓡∂ 4) W}
    (hW : IsKnotTrace K (-1) W oW) (S : InteriorSphere W) :
    ¬ Function.Surjective (HomologicalComplex.homologyMap
      (singularChainMap ℤ (⟨S.toFun, S.continuous⟩ : C(OnePoint ℂ, W))) 2).hom := by
  intro hS
  have := (isKnotTrace_iff.1 hW).1
  obtain ⟨T, hlk, ⟨G⟩⟩ := hW.exists_traceGluing
  obtain ⟨r, hr⟩ := exists_planarSurface_of_sphere G S hS
  obtain ⟨oδ, hneg, hle⟩ := exists_orientation_le_sum_finrank_homology_cable T hP
    (by rw [hw, hlk, neg_neg]) hr
  obtain ⟨M, hM⟩ := Finite.bddAbove_range
    fun x : KhovanovB.EnhancedState (P.cable fun _ => 2 * r + 1) => x.qDegree
      + ((Finset.univ.filter fun c => (P.cable fun _ => 2 * r + 1).sign oδ c = 1).card : ℤ)
      - 2 * ((Finset.univ.filter fun c =>
          (P.cable fun _ => 2 * r + 1).sign oδ c = -1).card : ℤ)
  exact (hbound r oδ hneg M).not_ge (hle M fun x => hM ⟨x, rfl⟩)

end ExoticTrace

end Kirby
