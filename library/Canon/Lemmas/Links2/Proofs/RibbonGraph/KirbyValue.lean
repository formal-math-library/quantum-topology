/-
Values of graphs with a link coloured by formal linear combinations.
-/
import Canon.Bridge.Proofs.Export.CGP.RibbonExpression
import Canon.Bridge.Proofs.SpinModular.Pair.SphereFormula
import Canon.Lemmas.Links2.Proofs.RibbonGraph.SpaceValue
import Canon.Published2.ColourExpansion

/-!
# Values of graphs with a link coloured by formal linear combinations

The proofs evaluate a closed ribbon graph in space together with a framed link whose components have
the Kirby colour. The official value is that of a family of expressions in elementary graphs, one
for every choice of objects as colours, extended by linearity to formal linear combinations.

## Main definitions and results

* `Published2.Links.RibbonGraph.IsExpressionOf G E`: the expression `E` presents the graph `G`.
* `Published2.Links.RibbonGraph.exists_isExpressionOf`: every closed graph has an expression.
* `Published2.Links.RibbonGraph.evalSum_eq_kirbyValue`: the two values agree.
-/

universe w v u

open CategoryTheory MonoidalCategory Set
open scoped Manifold
open Canon Canon.RibbonValue Canon.Skein.RibbonLevel
open Lyubashenko.Bichrome
open RibbonGraphB (isEmbeddingOn_ofCoords3)
open RibbonDiagramB.OtherBridge (rowsExpression forgetWord bracketWord slices_forget_bracketWord)
open Published2.ColourExpansion (evalSum)

noncomputable section

namespace Published2.Links.RibbonGraph

section Sum

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]

/-- The value of a graph whose colours are sums of multiples of objects. -/
theorem evalSum_sum_single (θ : 𝟭 C ≅ 𝟭 C) {n : ℕ} {X Y : FreeMonoidalCategory (C × Bool)}
    (D : (Fin n → C) → RibbonDiagramB C X Y) {ι : Type*} [Fintype ι] (col : ι → C)
    (w : Fin n → ι → k) :
    evalSum θ D (fun i => ∑ a, Finsupp.single (col a) (w i a)) =
      ∑ f : Fin n → ι, (∏ i, w i (f i)) • RibbonDiagramB.eval θ (D (col ∘ f)) := by
  classical
  set c : Fin n → C →₀ k := fun i => ∑ a, Finsupp.single (col a) (w i a) with hc
  have happ : ∀ i V, c i V = ∑ a, if col a = V then w i a else 0 := fun i V => by
    simp [hc, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hsupp : ∀ i, (c i).support ⊆ Finset.univ.image col := fun i V hV => by
    rw [Finsupp.mem_support_iff, happ] at hV
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hV
    exact Finset.mem_image.2 ⟨a, Finset.mem_univ a, by_contra fun h => ha (if_neg h)⟩
  have h1 : evalSum θ D c = ∑ V ∈ Fintype.piFinset fun _ => Finset.univ.image col,
      (∏ i, c i (V i)) • RibbonDiagramB.eval θ (D V) := by
    refine Finset.sum_subset (Fintype.piFinset_subset _ _ hsupp) fun V _ hV => ?_
    obtain ⟨i, hi⟩ : ∃ i, V i ∉ (c i).support := by simpa using hV
    have h0 : ∏ j, c j (V j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (Finsupp.notMem_support_iff.1 hi)
    rw [h0, zero_smul]
  have h2 : ∀ V : Fin n → C, ∏ i, c i (V i) =
      ∑ f : Fin n → ι, if col ∘ f = V then ∏ i, w i (f i) else 0 := fun V => by
    simp only [happ, Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs with h
    · exact Finset.prod_congr rfl fun i _ => if_pos (congrFun h i)
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  rw [h1]
  simp only [h2, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_eq_single_of_mem (col ∘ f) (by simp) fun V _ hV => by simp [hV.symm]]
  simp

end Sum

section Expression

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

/-- The closed expression `E` presents the closed graph `G` of space: it presents a diagram whose
graph in space is isotopic to `G`. -/
def IsExpressionOf (G : ClosedGraph C)
    (E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) : Prop :=
  ∃ (D : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty) (R : D.Realisation), D.IsPresentedBy E ∧
    G.IsIsotopic (R.embedded D.colourLabelling isEmbeddingOn_ofCoords3 (subset_univ _)
      D.not_isFree_empty)

/-- Every closed graph of space is presented by an expression. -/
theorem exists_isExpressionOf (G : ClosedGraph C) : ∃ E, IsExpressionOf G E := by
  obtain ⟨G', d, hG, hd⟩ := exists_isIsotopic_isDrawing G
  let E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
    rowsExpression (bracketWord d).slices (bracketWord d).isPath
  obtain ⟨D, hD⟩ : ∃ D : RibbonGraphB.Diagram (.empty : RibbonGraphB.Boundary C) .empty,
      D.figure = E.figure := RibbonDiagramB.isDrawn E
  obtain ⟨R⟩ := RibbonGraphB.Diagram.exists_realisation D
  obtain ⟨G₁, h₁, hd₁⟩ := exists_isDrawing_of_figure_eq (bracketWord d) D R hD
  have e : (idTransfer C).mapDiagram (forgetWord (bracketWord d)) = d :=
    SlicedTangle.ext ((slices_mapDiagram_idTransfer _).trans (slices_forget_bracketWord d))
  rw [e] at hd₁
  refine ⟨E, D, R, ⟨D, hD, .refl _⟩, ?_⟩
  rw [RibbonGraphB.Diagram.colourLabelling_eq_labelling]
  exact .trans _ _ _ hG (.trans _ _ _ (Canon.Skein.OneWord.isIsotopic_of_isDrawing hd hd₁)
    (.symm _ _ h₁))

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [HasScalarEnd_o k (𝟙_ C)]

/-- The official value of an expression is the value of the graphs that it presents. -/
theorem IsExpressionOf.eval_eq {G : ClosedGraph C}
    {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (h : IsExpressionOf G E) :
    RibbonDiagramB.eval (TensorCat.otherTwist C) E = value k G • 𝟙 (𝟙_ C) := by
  obtain ⟨D, R, hD, hG⟩ := h
  rw [eval_eq_value (k := k) hD R, value_eq_of_isIsotopic hG]

/-- **The value of a graph with a link coloured by formal linear combinations.** The graph `G` with
the link `L`, coloured by the objects `V`, is presented by the expression `E V`. When the component
`i` of the link has the sum of the objects `col a` with the coefficients `w i a` as colour, the
official value is the value of `G` with this link. -/
theorem evalSum_eq_valueWithLoops {ι : Type*} [Fintype ι] {G : ClosedGraph C}
    {L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (h : Disjoint L.image G.1.image)
    {E : (Fin L.numComponents → C) →
      RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hE : ∀ V, IsExpressionOf (withLoops G L V h) (E V)) (col : ι → C)
    (w : Fin L.numComponents → ι → k) :
    evalSum (TensorCat.otherTwist C) E (fun i => ∑ a, Finsupp.single (col a) (w i a)) =
      valueWithLoops k G L col w • 𝟙 (𝟙_ C) := by
  rw [evalSum_sum_single, valueWithLoops_of_disjoint h, Finset.sum_smul]
  exact Finset.sum_congr rfl fun f _ =>
    (congrArg ((∏ i, w i (f i)) • ·) (hE (col ∘ f)).eval_eq).trans (smul_smul _ _ _)

end Expression

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [HasScalarEnd_o k (𝟙_ C)] [Fintype (Canon.SimpleClass C)]

/-- **The value of a graph with a link in the Kirby colour** is the official value when the colour
of every component of the link is the sum of the simple objects with their dimensions as
coefficients. -/
theorem evalSum_eq_kirbyValue {G : ClosedGraph C} {L : SpatialFramedLink}
    (h : Disjoint L.toFramedLink.image G.1.image)
    {E : (Fin L.toFramedLink.numComponents → C) →
      RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hE : ∀ V, IsExpressionOf (withLoops G L.toFramedLink V h) (E V)) :
    evalSum (TensorCat.otherTwist C) E
        (fun _ => ∑ s : Canon.SimpleClass C, Finsupp.single s.rep (qdim k s.rep)) =
      valueWithLoops k G L.toFramedLink (fun s : Canon.SimpleClass C => s.rep)
        (fun _ s => qdim k s.rep) • 𝟙 (𝟙_ C) :=
  evalSum_eq_valueWithLoops h hE _ _

end Published2.Links.RibbonGraph
