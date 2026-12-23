/-
Invariants on graphs with diagrams in boxes.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Evaluation.RingCut
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Box.Deformation
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Box.Relation

/-!
# Invariants on graphs with diagrams in boxes

The parts of a ribbon graph in disjoint boxes of a chart may be given by diagrams between rows in
place of the drawings of expressions. Every diagram is deformed to a drawing and a deformation in
the boxes is a chain of loose moves, so an invariant on a region that contains the graph and the
boxes depends only on the values of the diagrams.

## Main results

* `LatticeConjectures.Skein.IsRegionInvariant.eq_boxGraph`: the invariant of a graph with
  diagrams in boxes is that of the graph of expressions with the same values.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] {k : Type*} [CommRing k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)}
  {ι : Type} [Finite ι] {σ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {X Y : ι → FreeMonoidalCategory (C × Bool)} {S : Shape C}
  {hψ : IsSpaceChart o ψ N} {hσ : IsBoxes σ} {hσN : ∀ j, range (σ j) ⊆ N}
  {hS : IsOuter σ (fun j => RibbonDiagramB.boundary (X j))
    (fun j => RibbonDiagramB.boundary (Y j)) S}
  {hN : shapePoints S ⊆ N} {Z : Type*} [AddCommGroup Z] [Module k Z] {f : InManifold C o → Z}
  {U : Set M}

/-- **Diagrams in boxes.** A graph whose figure consists of data outside boxes and of diagrams
`Λ j` between rows in the boxes has the invariant of the graph of expressions `D j` in the
boxes, if the value of every `Λ j` is the evaluation of `D j`. -/
theorem IsRegionInvariant.eq_boxGraph (hf : IsRegionInvariant k θ U f)
    (hθ : TensorCat.IsRibbon θ) (hSU : ψ '' shapePoints S ⊆ U)
    (hσU : ∀ j, (ψ ∘ σ j) '' Icc 0 1 ⊆ U)
    (Λ : ∀ j, Diagram (RibbonDiagramB.boundary (X j)) (RibbonDiagramB.boundary (Y j)))
    (hX : ∀ j, (RibbonDiagramB.boundary (X j)).IsCentred)
    (hY : ∀ j, (RibbonDiagramB.boundary (Y j)).IsCentred)
    (D : ∀ j, RibbonDiagramB C (X j) (Y j))
    (h : ∀ j, (Λ j).presentedVal hθ (hX j) (hY j) = (RibbonDiagramB.rowEval (X j)).hom ≫
      RibbonDiagramB.eval θ (D j) ≫ (RibbonDiagramB.rowEval (Y j)).inv)
    {T : InManifold C o}
    (hT : T.figure = Figure.image I ψ (shapeFigure S ⊔ ⨆ j, (Λ j).figure.map (σ j))) :
    f T = f (boxGraph hψ hσ hσN hS hN D) := by
  classical
  choose D₀ E hE hdef hval using fun j => exists_drawn_eval_eq hθ (Λ j) (hX j) (hY j)
  have heval : ∀ j, RibbonDiagramB.eval θ (D₀ j) = RibbonDiagramB.eval θ (D j) := fun j =>
    (cancel_mono (RibbonDiagramB.rowEval (Y j)).inv).1
      ((cancel_epi (RibbonDiagramB.rowEval (X j)).hom).1 ((hval j).symm.trans (h j)))
  rw [hf.map_isotopic (isLooseIsotopic_boxes hψ hσ hσN hS hN hSU hσU hdef hT
    (T' := boxGraph hψ hσ hσN hS hN D₀) (by simp only [figure_boxGraph, hE]))]
  obtain ⟨Φ, hΦ⟩ := hf.exists_multilinearMap (hψ := hψ) (hσ := hσ) (hσN := hσN) (hS := hS)
    (hN := hN) hθ hSU hσU
  simp only [hΦ, heval]

end LatticeConjectures.Skein
