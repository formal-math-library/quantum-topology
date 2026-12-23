/-
Maps of cobordisms that show other expressions in place of pieces of strands.
-/
import Canon.Lemmas.FurtherTheory.Ribbonisation.ShowsIn
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.LocalReplacement

/-!
# Expressions of one value in place of pieces of strands

In a Reshetikhin–Turaev theory two versions of a graph that show expressions of the same values in
disjoint cubes have the same map.

## Main results

* `FurtherTheory.Orbifold.map_eq_of_showsIn`: expressions of the same values give one map.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR DGGPR.Spanning DefectTQFT

noncomputable section

universe v u

namespace FurtherTheory.Orbifold

/-- The column of a cube is a chart of space. -/
theorem exists_isSpaceChart_slab {C : Type u} {S S' : DecoratedSurface C}
    {W : BordismB S.surface S'.surface} {β : ℝ × ℝ × ℝ → W.carrier}
    (hβ : IsOrientedCube W.orientation β) :
    ∃ U, column ⊆ U ∧ LatticeConjectures.Skein.IsSpaceChart W.orientation (β ∘ slab) U := by
  obtain ⟨U, hU, hcU, hs, hinj, hpos⟩ := exists_slab_domain hβ
  exact ⟨U, hcU, hU, hs, hinj, hpos⟩

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {S S' : DecoratedSurface C}
  {W : BordismB S.surface S'.surface}

/-- Expressions of one value in a cube give one map. -/
theorem map_eq_of_three (Z : RTTheory k θ r) (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) {β : ℝ × ℝ × ℝ → W.carrier}
    (hβ : IsOrientedCube W.orientation β) {a : C × Bool}
    {E E' : RibbonDiagramB C (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of a)}
    (hE : RibbonDiagramB.eval θ E = RibbonDiagramB.eval θ E') {G G' : CobordismGraph W}
    (hG : ManifoldFigure.part G.figure (β '' Icc 0 1) =
      Figure.image (𝓡∂ (2 + 1)) β (threeFigure E))
    (hG' : ManifoldFigure.part G'.figure (β '' Icc 0 1) =
      Figure.image (𝓡∂ (2 + 1)) β (threeFigure E'))
    (h : ManifoldFigure.part G.figure (β '' Icc 0 1)ᶜ =
      ManifoldFigure.part G'.figure (β '' Icc 0 1)ᶜ) (n : ℤ) :
    Z.map (⟨W, G, n⟩ : DecoratedCobordism S S') = Z.map (⟨W, G', n⟩ : DecoratedCobordism S S') := by
  obtain ⟨rest, hr₁, hr₂, hrest⟩ := exists_rest (a := a) hβ G.figure fun w hw hwK => by
    obtain ⟨w₀, hw₀, -, hs⟩ := (congrArg Prod.snd hG).subset ⟨hw, hwK⟩
    rw [hs.range_eq]
    rintro _ ⟨q, rfl⟩
    exact mem_image_of_mem β ((threeFigure_subset E).2 w₀ hw₀ q)
  obtain ⟨U, hcU, hU⟩ := exists_isSpaceChart_slab hβ
  obtain ⟨F, hF⟩ := E.isDrawn
  obtain ⟨F', hF'⟩ := E'.isDrawn
  refine FieldTheoryResults.Orbifold.Local.map_eq_of_column Z (RibbonDiagramB.isCentred_boundary _)
    (RibbonDiagramB.isCentred_boundary _) hθ hr
    (fun c q hq => RibbonDiagramB.fderiv_plaque_of_figure hF c hq)
    (fun c q hq => RibbonDiagramB.fderiv_plaque_of_figure hF' c hq)
    ((RibbonDiagramB.hasValue_presentedVal hθ.1.2 E F hF).trans ?_) hU hcU hr₁ hr₂ ?_ ?_
  · rw [hE]
    exact (RibbonDiagramB.hasValue_presentedVal hθ.1.2 E' F' hF').symm
  · rw [hF]
    exact (part_compl_sup_part _ _).symm.trans ((congrArg _ hG).trans (hrest E))
  · rw [hF']
    exact (part_compl_sup_part _ _).symm.trans
      ((congrArg₂ _ h.symm hG').trans (hrest E'))

/-- **Expressions of the same values in disjoint cubes give one map.** -/
theorem map_eq_of_showsIn {ι : Type*} (Z : RTTheory k θ r) (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) [Finite ι] {G₀ : CobordismGraph W}
    {β : ι → ℝ × ℝ × ℝ → W.carrier} (hβ : ∀ i, IsOrientedCube W.orientation (β i))
    (hd : Pairwise (Function.onFun Disjoint fun i => β i '' Icc 0 1)) {a : ι → C × Bool}
    (h₀ : ∀ i, ManifoldFigure.part G₀.figure (β i '' Icc 0 1) = Figure.image (𝓡∂ (2 + 1)) (β i)
      (RibbonDiagramB.id (FreeMonoidalCategory.of (a i))).figure)
    {E E' : ∀ i, RibbonDiagramB C (FreeMonoidalCategory.of (a i)) (FreeMonoidalCategory.of (a i))}
    (hE : ∀ i, RibbonDiagramB.eval θ (E i) = RibbonDiagramB.eval θ (E' i)) {G G' : CobordismGraph W}
    (hG : ShowsIn G₀ β E G) (hG' : ShowsIn G₀ β E' G') (n : ℤ) :
    Z.map (⟨W, G, n⟩ : DecoratedCobordism S S') = Z.map (⟨W, G', n⟩ : DecoratedCobordism S S') := by
  classical
  have := Fintype.ofFinite ι
  suffices key : ∀ (s : Finset ι) (G' : CobordismGraph W),
      ShowsIn G₀ β (fun i => if i ∈ s then E' i else E i) G' →
        Z.map (⟨W, G, n⟩ : DecoratedCobordism S S') =
          Z.map (⟨W, G', n⟩ : DecoratedCobordism S S') from
    key Finset.univ G' (by simpa using hG')
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro G' hG'
    have e : G.figure = G'.figure := by
      rw [← part_compl_sup_part G.figure (⋃ i, β i '' Icc 0 1),
        ← part_compl_sup_part G'.figure (⋃ i, β i '' Icc 0 1), hG.2, hG'.2]
      congr 1
      refine part_eq_of_forall fun x hx => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact ⟨_, hi, (hG.1 i).trans (by simpa using (hG'.1 i).symm)⟩
    exact FieldTheoryResults.Orbifold.Local.map_eq_of_figure_map Z G G' (Diffeomorph.refl _ _ _)
      (CGP.isBordismEquiv_refl W) ((BordismFigure.map_id_eq _).trans e) n
  | insert j s hj ih =>
    intro G' hG'
    obtain ⟨G₁, h₁, -⟩ := exists_showsIn G₀ hβ hd h₀ fun i => if i ∈ s then E' i else E i
    refine (ih G₁ h₁).trans (map_eq_of_three Z hθ hr (hβ j) (hE j)
      (by simpa [hj, threeFigure] using h₁.1 j) (by simpa [threeFigure] using hG'.1 j) ?_ n)
    refine part_eq_of_forall fun x hx => ?_
    by_cases hx' : x ∈ ⋃ i, β i '' Icc 0 1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
      have hij : i ≠ j := by
        rintro rfl
        exact hx hi
      exact ⟨_, hi, (h₁.1 i).trans (by simpa [hij] using (hG'.1 i).symm)⟩
    · exact ⟨_, hx', h₁.2.trans hG'.2.symm⟩

end FurtherTheory.Orbifold
