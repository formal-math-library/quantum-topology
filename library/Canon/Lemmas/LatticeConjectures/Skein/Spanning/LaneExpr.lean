/-
A morphism through one signed colour drawn as two coupons joined by one straight ribbon.
-/
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.RibbonGraph.StackLaws

/-!
# Two coupons joined by one straight ribbon

A composite of morphisms through one signed colour is drawn by a coupon, one ribbon and a second
coupon. Between the heights of the two coupons the drawing consists of the straight vertical
ribbon over the centre of the square, and its squares lie at two known places.

## Main definitions

* `LatticeConjectures.Skein.laneExpr`: the expression.

## Main results

* `LatticeConjectures.Skein.eval_laneExpr`: its value is the composite.
* `LatticeConjectures.Skein.mem_figure_laneExpr_iff`: the drawing between the coupons.
* `LatticeConjectures.Skein.figure_laneExpr_snd`: the squares of the drawing.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB

universe w v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : FreeMonoidalCategory (C × Bool)} {a : C × Bool}

/-- The composite of `p` and `q` through the signed colour `a`, as two coupons and a ribbon. -/
def laneExpr (a : C × Bool) (p : obj X ⟶ signedObj a) (q : signedObj a ⟶ obj Y) :
    RibbonDiagramB C X Y :=
  (RibbonDiagramB.coupon X (FreeMonoidalCategory.of a) p).comp
    ((RibbonDiagramB.id (FreeMonoidalCategory.of a)).comp
      (RibbonDiagramB.coupon (FreeMonoidalCategory.of a) Y q))

/-- The value of two joined coupons is the composite. -/
theorem eval_laneExpr [BraidedCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) (p : obj X ⟶ signedObj a) (q : signedObj a ⟶ obj Y) :
    eval θ (laneExpr a p q) = p ≫ q := by
  simp only [laneExpr, eval_comp, eval_id]
  exact congrArg (p ≫ ·) (Category.id_comp q)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The row of one signed colour has its point at the centre. -/
theorem rowY_single (j : Fin (ends (FreeMonoidalCategory.of a)).length) :
    rowY (FreeMonoidalCategory.of a) j = 1 / 2 ∧ rowEnd (FreeMonoidalCategory.of a) j = a := by
  obtain ⟨j, hj⟩ := j
  obtain rfl : j = 0 := by simpa [ends] using hj
  exact ⟨by simp [rowY, places, Block.app, Block.one], rfl⟩

/-- The leg over the centre is straight. -/
theorem leg_centre (top : Bool) (s : ℝ) :
    leg top (1 / 2) s = (1 / 2, 1 / 2, (if top then 2 / 3 else 0) + s / 3) ∧
      deriv (leg top (1 / 2)) s = (0, 0, 1 / 3) := by
  have h : leg top (1 / 2) = fun s => (1 / 2, 1 / 2, (if top then 2 / 3 else 0) + s / 3) := by
    funext s
    rw [leg_apply]
    simp only [Prod.mk.injEq, true_and, and_true]
    ring
  refine ⟨congrFun h s, ?_⟩
  rw [h]
  exact ((hasDerivAt_const s _).prodMk ((hasDerivAt_const s _).prodMk
    (((hasDerivAt_id s).div_const 3).const_add _))).deriv

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The leg over the centre is the vertical line, in the heights it runs through. -/
theorem mem_legs_single_iff (top : Bool) {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (⨆ w ∈ (places (FreeMonoidalCategory.of a)).zip (ends (FreeMonoidalCategory.of a)),
        legFigure top w.1 w.2).1 ↔
      z ∈ (boundary (FreeMonoidalCategory.of a)).column ∧
        z.1.2.2 ∈ Icc (if top then 2 / 3 else 0) ((if top then 2 / 3 else 0) + 1 / 3 : ℝ) := by
  rw [mem_iSup_legFigure_iff]
  constructor
  · rintro ⟨j, s, hs, x, hx, y, hy, c, rfl⟩
    obtain ⟨h1, h2⟩ := rowY_single j
    rw [h1, h2, (leg_centre top s).1, (leg_centre top s).2]
    refine ⟨⟨_, (mem_boundary_pts_iff _).2 ⟨j, rfl⟩, x / 3, by positivity, y, hy, ?_⟩,
      ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
    simp [h1, h2]
    ring
  · rintro ⟨⟨b, hb, x, hx, y, hy, e1, e2, e3, e4, e5, e6, e7, e8⟩, hh⟩
    obtain ⟨j, rfl⟩ := (mem_boundary_pts_iff _).1 hb
    obtain ⟨h1, h2⟩ := rowY_single j
    simp only [h1, h2] at e1 e2 e5 e6 e7 e8
    refine ⟨j, 3 * (z.1.2.2 - if top then 2 / 3 else 0), ⟨by linarith [hh.1], by linarith [hh.2]⟩,
      3 * x, by positivity, y, hy, 3 * z.2.2.1.2.2, ?_⟩
    obtain ⟨⟨p1, p2, p3⟩, ⟨v1, v2, v3⟩, ⟨n1, n2, n3⟩, col⟩ := z
    dsimp only at e1 e2 e3 e4 e5 e6 e7 e8 hh ⊢
    subst e1 e2 e3 e4 e5 e6 e7 e8
    rw [h1, h2, (leg_centre top _).1, (leg_centre top _).2]
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨⟨trivial, trivial, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, trivial⟩ <;> ring

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A leg keeps to the third of the heights next to its face. -/
theorem height_of_mem_legs (top : Bool) (X : FreeMonoidalCategory (C × Bool))
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (⨆ w ∈ (places X).zip (ends X), legFigure top w.1 w.2).1) :
    z.1.2.2 ∈ Icc (if top then 2 / 3 else 0) ((if top then 2 / 3 else 0) + 1 / 3 : ℝ) := by
  obtain ⟨j, s, hs, x, -, y, -, c, rfl⟩ := (mem_iSup_legFigure_iff top X).1 hz
  rw [leg_apply]
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- **Between the coupons** the drawing is the vertical ribbon over the centre. -/
theorem mem_figure_laneExpr_iff (p : obj X ⟶ signedObj a) (q : signedObj a ⟶ obj Y)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z.1.2.2 ∈ Icc (1 / 3 : ℝ) (5 / 6)) :
    z ∈ (laneExpr a p q).figure.1 ↔ z ∈ (boundary (FreeMonoidalCategory.of a)).column := by
  obtain ⟨hz0, hz1⟩ := hz
  simp only [laneExpr, RibbonDiagramB.figure, Prod.fst_sup, sup_eq_union, mem_union,
    Figure.mem_map_squeeze_iff, mem_empty_iff_false, or_false, Boundary.mem_cylinder_iff,
    mem_legs_single_iff, Boundary.relevel_mem_column _ two_pos, relevel_height, level,
    Bool.false_eq_true, if_false, if_true, sub_zero, mem_Icc]
  constructor
  · rintro ((h | ⟨h, -⟩) | ⟨-, h⟩ | ⟨h, -⟩ | h)
    · exact absurd (height_of_mem_legs false X h).2 (by simp [relevel]; linarith)
    · exact h
    · exact h
    · exact h
    · exact absurd (height_of_mem_legs true Y h).1 (by simp [relevel]; linarith)
  · intro h
    rcases le_total z.1.2.2 (1 / 2) with h2 | h2
    · exact Or.inl (Or.inr ⟨h, by constructor <;> linarith⟩)
    rcases le_total z.1.2.2 (3 / 4) with h3 | h3
    · exact Or.inr (Or.inl ⟨by constructor <;> linarith, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, by constructor <;> linarith⟩))

/-- The squares of the drawing: those of the two coupons, squeezed to their places. -/
theorem figure_laneExpr_snd (p : obj X ⟶ signedObj a) (q : signedObj a ⟶ obj Y) :
    (laneExpr a p q).figure.2 =
      {(squeeze false ∘ unitSquare.domRestrict square,
          Arrow.mk ((rowIso X).hom ≫ p ≫ (rowIso (FreeMonoidalCategory.of a)).inv)),
        (squeeze true ∘ squeeze true ∘ unitSquare.domRestrict square,
          Arrow.mk ((rowIso (FreeMonoidalCategory.of a)).hom ≫ q ≫ (rowIso Y).inv))} := by
  simp [laneExpr, RibbonDiagramB.figure, Figure.map, iSup_legFigure_snd, Boundary.cylinder,
    Set.pair_comm]
  rfl

/-- The squares of the drawing lie outside the heights between the coupons. -/
theorem height_of_mem_figure_laneExpr_snd {p : obj X ⟶ signedObj a} {q : signedObj a ⟶ obj Y}
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ (laneExpr a p q).figure.2)
    (s : unitSquare) : (w.1 s).2.2 ∈ Icc (1 / 6 : ℝ) (1 / 3) ∪ Icc (5 / 6) (11 / 12) := by
  rw [figure_laneExpr_snd] at hw
  obtain ⟨-, hs⟩ := s.2
  rcases hw with rfl | rfl
  · left
    simp only [Function.comp_apply, Set.domRestrict, square, squeeze, level]
    constructor <;> simp <;> linarith [hs.1, hs.2]
  · right
    simp only [Function.comp_apply, Set.domRestrict, square, squeeze, level]
    constructor <;> simp <;> linarith [hs.1, hs.2]

end LatticeConjectures.Skein
