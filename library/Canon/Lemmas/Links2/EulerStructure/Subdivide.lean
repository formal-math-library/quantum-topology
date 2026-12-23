/-
The boundary of the paths that lead to the cells of a cellular subdivision.
-/
import Canon.Lemmas.EulerStructure.SubdivisionImage

/-!
# Paths to the cells of a subdivision

Let `cw'` be a cellular subdivision of a finite CW structure `cw` on `X`, and let `ξ` be an Euler
chain of `cw`.

* `Published2.EulerStructure.d_signedCellSum_path`: for paths that lead from the points of `ξ` to
  one point in each open cell of `cw'`, each starting in the open cell of `cw` where it ends, the
  boundary of the alternating sum of the paths is the alternating sum of the new points minus the
  boundary of `ξ`.
-/

universe u

open Topology Topology.CWComplex AlgebraicTopology

namespace Published2.EulerStructure

variable {X : Type u} [TopologicalSpace X] [T2Space X] {cw' cw : CWComplex (Set.univ : Set X)}
  {fin' : @CWComplex.Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
  {fin : @CWComplex.Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}

include fin' in
/-- The alternating sum of the paths from the points of an Euler chain `ξ` to the cells of a
cellular subdivision has as boundary the alternating sum of the new points minus the boundary of
`ξ`. -/
theorem d_signedCellSum_path (h : IsSubdivision cw' cw) (ξ : @EulerChain X _ cw fin)
    (γ : (Σ n, cw'.cell n) → C(stdSimplex ℝ (Fin 2), X))
    (hγ : ∀ c', ∃ c : Σ n, cw.cell n,
      γ c' (stdSimplex.vertex 1) ∈ cw.map c.1 c.2 '' Metric.ball 0 1 ∧
      γ c' (stdSimplex.vertex 0) = @EulerChain.point X _ cw fin ξ c)
    (hγ' : ∀ c' : Σ n, cw'.cell n,
      γ c' (stdSimplex.vertex 1) ∈ cw'.map c'.1 c'.2 '' Metric.ball 0 1) :
    ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom
        (@signedCellSum X _ cw' _ _ (fun c' => simplexChain (γ c'))) =
      @signedCellSum X _ cw' _ _ (fun c' => simplexChain
        (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (γ c' (stdSimplex.vertex 1)))) -
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom
          (@EulerChain.chain X _ cw fin ξ) := by
  obtain ⟨δ, hδ, hd⟩ := @IsSubdivision.exists_arcs X _ _ cw' cw fin' fin h
    (@EulerChain.point X _ cw fin ξ) (@EulerChain.point_mem X _ cw fin ξ)
    (fun c' => γ c' (stdSimplex.vertex 1)) hγ'
  have h1 (c' : Σ n, cw'.cell n) :
      δ c' (stdSimplex.vertex 1) = γ c' (stdSimplex.vertex 1) := (hδ c').choose_spec.2.2
  have h0 (c' : Σ n, cw'.cell n) :
      δ c' (stdSimplex.vertex 0) = γ c' (stdSimplex.vertex 0) := by
    obtain ⟨c, hc, hc0⟩ := hγ c'
    obtain ⟨b, hb, hb0, -⟩ := hδ c'
    have hbc : b = c := by
      by_contra hne
      have hd := @RelCWComplex.disjoint_openCell_of_ne X _ Set.univ ∅
        (@instRelCWComplex X _ Set.univ cw) b.1 c.1 b.2 c.2 hne
      exact Set.disjoint_left.1 hd (hb ⟨_, h1 c'⟩) hc
    rw [hb0, hc0, hbc]
  rw [@d_signedCellSum_simplexChain X _ cw' fin' X _ δ] at hd
  rw [@d_signedCellSum_simplexChain X _ cw' fin' X _ γ, @EulerChain.d_chain X _ cw fin ξ]
  simpa only [h0, h1] using hd

end Published2.EulerStructure
