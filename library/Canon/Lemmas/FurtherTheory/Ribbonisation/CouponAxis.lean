/-
A coupon with one line below it and one line above it.
-/
import Canon.Lemmas.FurtherTheory.Ribbonisation.ShowsIn

/-!
# A coupon on a line

The figure of a coupon with one line below it and one line above it: the two lines are parts of the
axis of the cube.

## Main results

* `FurtherNotions.DualGraph.figure_coupon_of`: the figure in the cube.
* `FurtherNotions.DualGraph.threeFigure_coupon`: the figure between two pieces of the line.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR.Spanning FurtherTheory.Orbifold

noncomputable section

universe v u

namespace FurtherNotions.DualGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The line of a coupon over the centre of a face is a third of the axis. -/
theorem legFigure_one (top : Bool) (X : C) :
    RibbonDiagramB.legFigure top Block.one (X, true) =
      (axisPoints (X, true) ((fun s => (if top then 2 / 3 else 0) + s / 3) '' Icc 0 1), ∅) := by
  have hy : (Block.one.app ((1 / 2 : ℝ), (1 / 2 : ℝ))).2 = 1 / 2 := by simp
  have hleg : RibbonDiagramB.leg top (1 / 2) =
      fun s => (1 / 2, 1 / 2, (if top then 2 / 3 else 0) + s / 3) := by
    have h : (1 / 4 : ℝ) - 1 / 2 / 2 = 0 := by norm_num
    exact funext fun s => by simp only [RibbonDiagramB.leg, h, mul_zero, add_zero]
  have hder : ∀ s, deriv (RibbonDiagramB.leg top (1 / 2)) s = (0, 0, 1 / 3) := fun s => by
    rw [hleg]
    exact ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
      (((hasDerivAt_id s).div_const 3).const_add _))).deriv
  refine Prod.ext (Set.ext fun z => ?_) rfl
  simp only [RibbonDiagramB.legFigure, hy, hder, mem_ofPred_eq, axisPoints, exists_mem_image]
  simp only [hleg]
  constructor
  · rintro ⟨s, hs, x, hx, y, hy, w, rfl⟩
    exact ⟨s, hs, x / 3, by positivity, y, hy, w / 3, by simp [outward, div_eq_mul_inv]⟩
  · rintro ⟨s, hs, x, hx, y, hy, w, rfl⟩
    have h3 (u : ℝ) : 3 * u * (1 / 3) = u := by ring
    exact ⟨s, hs, 3 * x, by positivity, y, hy, 3 * w, by simp [outward, -one_div, h3]⟩

/-- **The figure of a coupon** with one line below it and one line above it. -/
theorem figure_coupon_of {X Y : C} (f : X ⟶ Y) :
    (RibbonDiagramB.coupon (FreeMonoidalCategory.of (X, true))
        (FreeMonoidalCategory.of (Y, true)) f).figure =
      (axisPoints (X, true) (Icc 0 (1 / 3)) ∪ axisPoints (Y, true) (Icc (2 / 3) 1),
        {(unitSquare.domRestrict RibbonDiagramB.square, Arrow.mk f)}) := by
  have e : (RibbonDiagramB.coupon (FreeMonoidalCategory.of (X, true))
      (FreeMonoidalCategory.of (Y, true)) f).figure =
      RibbonDiagramB.legFigure false Block.one (X, true) ⊔
        RibbonDiagramB.legFigure true Block.one (Y, true) ⊔
        (∅, {(unitSquare.domRestrict RibbonDiagramB.square, Arrow.mk f)}) := by
    change (⨆ z ∈ ([Block.one].zip [(X, true)]), RibbonDiagramB.legFigure false z.1 z.2) ⊔
      (⨆ z ∈ ([Block.one].zip [(Y, true)]), RibbonDiagramB.legFigure true z.1 z.2) ⊔
      (∅, {(unitSquare.domRestrict RibbonDiagramB.square, Arrow.mk (𝟙 X ≫ f ≫ 𝟙 Y))}) = _
    simp
  have h (c : ℝ) : (fun s : ℝ => c + s / 3) '' Icc 0 1 = Icc c (c + 1 / 3) := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · exact fun ht => ⟨3 * (t - c), ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩
  rw [e, legFigure_one, legFigure_one]
  simp only [Bool.false_eq_true, if_false, if_true, h]
  refine Prod.ext ?_ (by simp)
  norm_num

/-- **The figure of a coupon on a line**, between two pieces of the line. -/
theorem threeFigure_coupon {X : C} (f : X ⟶ X) :
    threeFigure (a := (X, true)) (RibbonDiagramB.coupon _ _ f) =
      (axisPoints (X, true) (Icc 0 (7 / 12) ∪ Icc (2 / 3) 1),
        {(slab ∘ unitSquare.domRestrict RibbonDiagramB.square, Arrow.mk f)}) := by
  obtain ⟨F, hF⟩ := (RibbonDiagramB.coupon (FreeMonoidalCategory.of (X, true))
    (FreeMonoidalCategory.of (X, true)) f).isDrawn
  have hcol : columnFigure (RibbonDiagramB.coupon (FreeMonoidalCategory.of (X, true))
      (FreeMonoidalCategory.of (X, true)) f) =
      (axisPoints (X, true) (Ioc (-1) 0 ∪ Ico 1 2 ∪ (Icc 0 (1 / 3) ∪ Icc (2 / 3) 1)),
        {(unitSquare.domRestrict RibbonDiagramB.square, Arrow.mk f)}) := by
    refine (columnFigure_point _ F hF).trans ?_
    rw [axisPoints_union _ (Ioc (-1) 0 ∪ Ico 1 2) (Icc 0 (1 / 3) ∪ Icc (2 / 3) 1),
      axisPoints_union _ (Icc 0 (1 / 3))]
    exact congrArg (fun G : Figure C => (axisPoints (X, true) (Ioc (-1) 0 ∪ Ico 1 2) ∪ G.1, G.2))
      (hF.trans (figure_coupon_of f))
  rw [threeFigure_eq, hcol]
  refine Prod.ext ?_ (by simp [Figure.map])
  refine (congrArg (axisPoints (X, true) (Icc 0 (1 / 4) ∪ {1}) ∪ ·)
    (congrArg Prod.fst (map_slab_axisPoints (a := (X, true)) _))).trans ?_
  rw [← axisPoints_union]
  congr 1
  ext t
  simp only [mem_union, mem_image, mem_Icc, mem_Ioc, mem_Ico, mem_singleton_iff]
  constructor
  · rintro ((h | rfl) | ⟨s, (h | h) | h | h, rfl⟩)
    · exact Or.inl ⟨h.1, by linarith⟩
    · exact Or.inr ⟨by norm_num, le_rfl⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · intro h
    by_cases h4 : t ≤ 1 / 4 ∨ t = 1
    · exact Or.inl (h4.imp (fun h' => ⟨h.elim And.left fun h => by linarith, h'⟩) id)
    · push Not at h4
      refine Or.inr ⟨4 * t - 2, ?_, by ring⟩
      rcases h with h | h
      · rcases le_or_gt t (1 / 2) with h' | h'
        · exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
        · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      · rcases le_or_gt t (3 / 4) with h' | h'
        · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
        · exact Or.inl (Or.inr ⟨by linarith, by linarith [lt_of_le_of_ne h.2 h4.2]⟩)

end FurtherNotions.DualGraph

end
