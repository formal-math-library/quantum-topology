/-
The passage in which a meridian of a line is drawn, with the line on either side.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Sliding.Balanced
import Canon.Lemmas.LatticeConjectures.Skein.Sliding.Lane
import Canon.Lemmas.RibbonDiagram.ClosureFigure
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.RibbonDiagram.SplitFigure

/-!
# The stages

A stage is a passage that creates two strands of one colour next to a line by a cup, moves them
into the outer quarters so that the line is together with one of them, lets all three rest, moves
them back and closes the two strands by the twisted evaluation. Its figure is the union of the
line, which stays in the plane `x = 1 / 2` as a graph over the height, and of the image of the
closure of a vertical strand under a smooth map of space which carries the line
`u ↦ (u, 1 / 2, 9 / 16)` to the line `u ↦ (u, 1 / 2, 1 / 2)`.

## Main definitions

* `LatticeConjectures.Skein.stageBot`, `LatticeConjectures.Skein.stageTop`,
  `LatticeConjectures.Skein.stageBot'`, `LatticeConjectures.Skein.stageTop'`: the ends of the
  stages with the line on the right and on the left.
* `LatticeConjectures.Skein.ringMap`: the smooth map, `ringMapLeft`, `ringMapRight`: its two
  cases.
* `LatticeConjectures.Skein.lineProfile`: the second coordinate of the line.

## Main results

* `LatticeConjectures.Skein.figure_stage`, `LatticeConjectures.Skein.figure_stage'`: the figures.
* `LatticeConjectures.Skein.eval_stageBot`, `LatticeConjectures.Skein.eval_stageTop` and their
  primed versions: the evaluations of the ends.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace LatticeConjectures.Skein

/-! ### Profiles -/

/-- The step of a slide. -/
abbrev slideStep : ℝ → ℝ :=
  smoothStep (1 / 3) (2 / 3)

/-- The extent to which the two lanes are open at a height. -/
def spread (t : ℝ) : ℝ :=
  slideStep (32 * t - 7) - slideStep (32 * t - 24)

/-- The height of the ring over a height of the closure. -/
def ringHeight (z : ℝ) : ℝ :=
  3 / 16 + z / 16 + 71 / 128 * smoothStep (17 / 32) (19 / 32) z

/-- The move of the second coordinate that opens the lanes with the line on the right: it carries
`1 / 8`, `1 / 4`, `3 / 8` to `1 / 8`, `1 / 2`, `13 / 16` and `[0, 1 / 2]` below `15 / 16`. -/
def openRight (y : ℝ) : ℝ :=
  y / 2 + 1 / 16 + 5 / 16 * smoothStep (1 / 8) (1 / 4) y + smoothStep (1 / 4) (3 / 8) y / 4

/-- The move of the second coordinate that opens the lanes with the line on the left. -/
def openLeft (y : ℝ) : ℝ :=
  1 - openRight (1 - y)

/-- The graph of the line on the right; `1 - lineProfile` is the one of the line on the left. -/
def lineProfile (t : ℝ) : ℝ :=
  1 / 2 + (slideStep (16 * t - 2) - slideStep (16 * t - 13)) / 4 + 3 / 16 * spread t

/-- **The map of space that carries the closure of a vertical strand onto the ring.** -/
def ringMap (e : ℝ) (g : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, (1 - spread (ringHeight p.2.2)) * (e + p.2.1 / 2) +
    spread (ringHeight p.2.2) * g (e + p.2.1 / 2), ringHeight p.2.2)

/-- The map onto the ring with the line on the right. -/
def ringMapRight : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  ringMap 0 openRight

/-- The map onto the ring with the line on the left. -/
def ringMapLeft : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  ringMap (1 / 2) openLeft

theorem contDiff_spread : ContDiff ℝ ∞ spread :=
  ((contDiff_smoothStep _ _).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
    ((contDiff_smoothStep _ _).comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem spread_of_le {t : ℝ} (h : t ≤ 11 / 48) : spread t = 0 := by
  rw [spread, slideStep, smoothStep_of_le (by norm_num) (by linarith),
    smoothStep_of_le (by norm_num) (by linarith), sub_zero]

theorem spread_of_ge {t : ℝ} (h : 37 / 48 ≤ t) : spread t = 0 := by
  rw [spread, slideStep, smoothStep_of_ge (by norm_num) (by linarith),
    smoothStep_of_ge (by norm_num) (by linarith), sub_self]

theorem spread_of_mem {t : ℝ} (h : t ∈ Icc (23 / 96 : ℝ) (73 / 96)) : spread t = 1 := by
  rw [spread, slideStep, smoothStep_of_ge (by norm_num) (by linarith [h.1]),
    smoothStep_of_le (by norm_num) (by linarith [h.2]), sub_zero]

theorem spread_mem (t : ℝ) : spread t ∈ Icc (0 : ℝ) 1 := by
  have h := monotone_smoothStep (a := 1 / 3) (b := 2 / 3) (by norm_num)
    (show 32 * t - 24 ≤ 32 * t - 7 by linarith)
  have h1 := smoothStep_le_one (1 / 3) (2 / 3) (32 * t - 7)
  have h0 := smoothStep_nonneg (1 / 3) (2 / 3) (32 * t - 24)
  rw [spread]
  constructor <;> linarith

theorem contDiff_ringHeight : ContDiff ℝ ∞ ringHeight :=
  (contDiff_const.add (contDiff_id.div_const _)).add (contDiff_const.mul (contDiff_smoothStep _ _))

theorem deriv_ringHeight_pos (z : ℝ) : 0 < deriv ringHeight z := by
  have h : HasDerivAt ringHeight
      (1 / 16 + 71 / 128 * deriv (smoothStep (17 / 32) (19 / 32)) z) z :=
    (((hasDerivAt_id z).div_const 16).const_add (3 / 16)).add
      ((((contDiff_smoothStep _ _).differentiable (by simp)) z).hasDerivAt.const_mul _)
  rw [h.deriv]
  have := deriv_smoothStep_nonneg (a := 17 / 32) (b := 19 / 32) (by norm_num) z
  positivity

theorem strictMono_ringHeight : StrictMono ringHeight :=
  strictMono_of_deriv_pos deriv_ringHeight_pos

theorem ringHeight_of_le {z : ℝ} (h : z ≤ 17 / 32) : ringHeight z = 3 / 16 + z / 16 := by
  rw [ringHeight, smoothStep_of_le (by norm_num) h]
  ring

theorem ringHeight_of_ge {z : ℝ} (h : 19 / 32 ≤ z) : ringHeight z = 95 / 128 + z / 16 := by
  rw [ringHeight, smoothStep_of_ge (by norm_num) h]
  ring

theorem contDiff_openRight : ContDiff ℝ ∞ openRight :=
  (((contDiff_id.div_const _).add contDiff_const).add
    (contDiff_const.mul (contDiff_smoothStep _ _))).add ((contDiff_smoothStep _ _).div_const _)

theorem contDiff_openLeft : ContDiff ℝ ∞ openLeft :=
  contDiff_const.sub (contDiff_openRight.comp (contDiff_const.sub contDiff_id))

theorem deriv_openRight_pos (y : ℝ) : 0 < deriv openRight y := by
  have h : HasDerivAt openRight
      (1 / 2 + 5 / 16 * deriv (smoothStep (1 / 8) (1 / 4)) y +
        deriv (smoothStep (1 / 4) (3 / 8)) y / 4) y :=
    ((((hasDerivAt_id y).div_const 2).add_const (1 / 16)).add
      ((((contDiff_smoothStep _ _).differentiable (by simp)) y).hasDerivAt.const_mul _)).add
      ((((contDiff_smoothStep _ _).differentiable (by simp)) y).hasDerivAt.div_const _)
  rw [h.deriv]
  have := deriv_smoothStep_nonneg (a := 1 / 8) (b := 1 / 4) (by norm_num) y
  have := deriv_smoothStep_nonneg (a := 1 / 4) (b := 3 / 8) (by norm_num) y
  positivity

theorem deriv_openLeft_pos (y : ℝ) : 0 < deriv openLeft y := by
  have e : deriv openLeft y = deriv openRight (1 - y) := by
    have h : HasDerivAt openLeft (-(deriv openRight (1 - y) * -1)) y :=
      ((contDiff_openRight.differentiable (by simp) (1 - y)).hasDerivAt.comp y
        ((hasDerivAt_id y).const_sub 1)).const_sub 1
    rw [h.deriv]
    ring
  rw [e]
  exact deriv_openRight_pos _

theorem openRight_values :
    openRight (1 / 8) = 1 / 8 ∧ openRight (1 / 4) = 1 / 2 ∧ openRight (3 / 8) = 13 / 16 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [openRight]
  · rw [smoothStep_of_le (by norm_num) le_rfl, smoothStep_of_le (by norm_num) (by norm_num)]
    norm_num
  · rw [smoothStep_of_ge (by norm_num) le_rfl, smoothStep_of_le (by norm_num) le_rfl]
    norm_num
  · rw [smoothStep_of_ge (by norm_num) (by norm_num), smoothStep_of_ge (by norm_num) le_rfl]
    norm_num

theorem openLeft_values :
    openLeft (5 / 8) = 3 / 16 ∧ openLeft (3 / 4) = 1 / 2 ∧ openLeft (7 / 8) = 7 / 8 := by
  obtain ⟨h1, h2, h3⟩ := openRight_values
  simp only [openLeft]
  norm_num [h1, h2, h3]

theorem contDiff_lineProfile : ContDiff ℝ ∞ lineProfile :=
  (contDiff_const.add
    ((((contDiff_smoothStep _ _).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
      ((contDiff_smoothStep _ _).comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const))).div_const _)).add
    (contDiff_const.mul contDiff_spread)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### The rows and the ends -/

/-- The structure isomorphism that opens the lanes with the line on the right. -/
def openRowsRight (a : C × Bool) (V : C) :
    ((FreeMonoidalCategory.of (V, true)).tensor (.of (V, false))).tensor (.of a) ⟶
      gapRow (.of (V, true)) (.tensor (.of (V, false)) (.of a)) :=
  (α_ (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, false))
      (FreeMonoidalCategory.of a)).hom ≫
    ((ρ_ (FreeMonoidalCategory.of (V, true))).inv ⊗ₘ
      (λ_ (FreeMonoidalCategory.tensor (.of (V, false)) (.of a))).inv)

/-- The structure isomorphism that closes the lanes with the line on the right. -/
def closeRowsRight (a : C × Bool) (V : C) :
    gapRow (.of (V, true)) (.tensor (.of (V, false)) (.of a)) ⟶
      ((FreeMonoidalCategory.of (V, true)).tensor (.of (V, false))).tensor (.of a) :=
  ((ρ_ (FreeMonoidalCategory.of (V, true))).hom ⊗ₘ
      (λ_ (FreeMonoidalCategory.tensor (.of (V, false)) (.of a))).hom) ≫
    (α_ (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, false))
      (FreeMonoidalCategory.of a)).inv

/-- **The lower end of the stage with the line on the right.** -/
def stageBot (a : C × Bool) (V : C) :
    RibbonDiagramB C (.of a) (gapRow (.of (V, true)) (.tensor (.of (V, false)) (.of a))) :=
  (RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.of a)).inv).comp
    (((RibbonDiagramB.cup V).tensor (.id (.of a))).comp (.struct (openRowsRight a V)))

/-- **The upper end of the stage with the line on the right.** -/
def stageTop (a : C × Bool) (V : C) :
    RibbonDiagramB C (gapRow (.of (V, true)) (.tensor (.of (V, false)) (.of a))) (.of a) :=
  ((RibbonDiagramB.struct (closeRowsRight a V)).comp
    (((((RibbonDiagramB.twist (.of (V, true))).tensor (.id (.of (V, false)))).tensor
          (.id (.of a))).comp
        ((RibbonDiagramB.crossing (.of (V, true)) (.of (V, false))).tensor (.id (.of a)))).comp
      (((RibbonDiagramB.cap V).tensor (.id (.of a))).comp
        (.id (FreeMonoidalCategory.unit.tensor (.of a)))))).comp
    (.struct (λ_ (FreeMonoidalCategory.of a)).hom)

/-- The structure isomorphism that opens the lanes with the line on the left. -/
def openRowsLeft (a : C × Bool) (V : C) :
    (FreeMonoidalCategory.of a).tensor
        ((FreeMonoidalCategory.of (V, true)).tensor (.of (V, false))) ⟶
      gapRow (.tensor (.of a) (.of (V, true))) (.of (V, false)) :=
  (α_ (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of (V, true))
      (FreeMonoidalCategory.of (V, false))).inv ≫
    ((ρ_ (FreeMonoidalCategory.tensor (.of a) (.of (V, true)))).inv ⊗ₘ
      (λ_ (FreeMonoidalCategory.of (V, false))).inv)

/-- The structure isomorphism that closes the lanes with the line on the left. -/
def closeRowsLeft (a : C × Bool) (V : C) :
    gapRow (.tensor (.of a) (.of (V, true))) (.of (V, false)) ⟶
      (FreeMonoidalCategory.of a).tensor
        ((FreeMonoidalCategory.of (V, true)).tensor (.of (V, false))) :=
  ((ρ_ (FreeMonoidalCategory.tensor (.of a) (.of (V, true)))).hom ⊗ₘ
      (λ_ (FreeMonoidalCategory.of (V, false))).hom) ≫
    (α_ (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of (V, true))
      (FreeMonoidalCategory.of (V, false))).hom

/-- **The lower end of the stage with the line on the left.** -/
def stageBot' (a : C × Bool) (V : C) :
    RibbonDiagramB C (.of a) (gapRow (.tensor (.of a) (.of (V, true))) (.of (V, false))) :=
  (RibbonDiagramB.struct (ρ_ (FreeMonoidalCategory.of a)).inv).comp
    (((RibbonDiagramB.id (.of a)).tensor (.cup V)).comp (.struct (openRowsLeft a V)))

/-- **The upper end of the stage with the line on the left.** -/
def stageTop' (a : C × Bool) (V : C) :
    RibbonDiagramB C (gapRow (.tensor (.of a) (.of (V, true))) (.of (V, false))) (.of a) :=
  ((RibbonDiagramB.struct (closeRowsLeft a V)).comp
    ((((RibbonDiagramB.id (.of a)).tensor
          ((RibbonDiagramB.twist (.of (V, true))).tensor (.id (.of (V, false))))).comp
        ((RibbonDiagramB.id (.of a)).tensor
          (.crossing (.of (V, true)) (.of (V, false))))).comp
      (((RibbonDiagramB.id (.of a)).tensor (.cap V)).comp
        (.id ((FreeMonoidalCategory.of a).tensor .unit))))).comp
    (.struct (ρ_ (FreeMonoidalCategory.of a)).hom)

variable (a : C × Bool) (V : C)

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem rect_values : Block.one = Block.rect 0 1 0 1 ∧ Block.lHalf = Block.rect 0 1 0 (1 / 2) ∧
    Block.rHalf = Block.rect 0 1 (1 / 2) (1 / 2) :=
  ⟨rfl, rfl, rfl⟩

/-- The figure of the inverse left unitor of a row with one entry. -/
theorem figure_leftUnitor_inv :
    (RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.of a)).inv :
        RibbonDiagramB C (.of a) (FreeMonoidalCategory.unit.tensor (.of a))).figure =
      lane (fun t => 1 / 2 + slideStep t / 4) a (Icc 0 1) := by
  simp only [RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends, List.map_cons,
    List.map_nil, List.nil_append, List.zip_cons_cons, List.zip_nil_left, List.mem_singleton,
    iSup_iSup_eq_left, rect_values, Block.comp_rect, mul_one,
    mul_zero, add_zero, tubeFigure_slide_point]
  congr 1
  funext t
  norm_num
  ring

/-- The figure of the left unitor of a row with one entry. -/
theorem figure_leftUnitor_hom :
    (RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.of a)).hom :
        RibbonDiagramB C (FreeMonoidalCategory.unit.tensor (.of a)) (.of a)).figure =
      lane (fun t => 3 / 4 - slideStep t / 4) a (Icc 0 1) := by
  simp only [RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends, List.map_cons,
    List.map_nil, List.nil_append, List.zip_cons_cons, List.zip_nil_left, List.mem_singleton,
    iSup_iSup_eq_left, rect_values, Block.comp_rect, mul_one, mul_zero, add_zero,
    tubeFigure_slide_point]
  congr 1
  funext t
  norm_num
  ring

/-- The figure of the structure isomorphism that opens the lanes with the line on the right. -/
theorem figure_openRowsRight :
    (RibbonDiagramB.struct (openRowsRight a V)).figure =
      lane (fun _ => 1 / 8) (V, true) (Icc 0 1) ⊔
        lane (fun t => 3 / 8 + 7 / 16 * slideStep t) (V, false) (Icc 0 1) ⊔
        lane (fun t => 3 / 4 + 3 / 16 * slideStep t) a (Icc 0 1) := by
  simp only [RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.append_nil, List.zip_cons_cons,
    List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false, iSup_or, iSup_sup_eq,
    iSup_iSup_eq_left, rect_values, Block.comp_rect, mul_one, mul_zero, add_zero, zero_add,
    tubeFigure_slide_point]
  rw [sup_assoc]
  norm_num [mul_comm]

/-- The figure of the structure isomorphism that closes the lanes with the line on the right. -/
theorem figure_closeRowsRight :
    (RibbonDiagramB.struct (closeRowsRight a V)).figure =
      lane (fun _ => 1 / 8) (V, true) (Icc 0 1) ⊔
        lane (fun t => 13 / 16 - 7 / 16 * slideStep t) (V, false) (Icc 0 1) ⊔
        lane (fun t => 15 / 16 - 3 / 16 * slideStep t) a (Icc 0 1) := by
  simp only [RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.append_nil, List.zip_cons_cons,
    List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false, iSup_or, iSup_sup_eq,
    iSup_iSup_eq_left, rect_values, Block.comp_rect, mul_one, mul_zero, add_zero, zero_add,
    tubeFigure_slide_point]
  rw [sup_assoc]
  norm_num [sub_eq_add_neg, mul_comm]

/-- The figure of the inverse right unitor of a row with one entry. -/
theorem figure_rightUnitor_inv :
    (RibbonDiagramB.struct (ρ_ (FreeMonoidalCategory.of a)).inv :
        RibbonDiagramB C (.of a) ((FreeMonoidalCategory.of a).tensor .unit)).figure =
      lane (fun t => 1 / 2 - slideStep t / 4) a (Icc 0 1) := by
  simp only [RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends, List.map_cons,
    List.map_nil, List.append_nil, List.zip_cons_cons, List.zip_nil_left, List.mem_singleton,
    iSup_iSup_eq_left, rect_values, Block.comp_rect, mul_one, mul_zero, add_zero,
    tubeFigure_slide_point]
  congr 1
  funext t
  norm_num
  ring

/-- The figure of the right unitor of a row with one entry. -/
theorem figure_rightUnitor_hom :
    (RibbonDiagramB.struct (ρ_ (FreeMonoidalCategory.of a)).hom :
        RibbonDiagramB C ((FreeMonoidalCategory.of a).tensor .unit) (.of a)).figure =
      lane (fun t => 1 / 4 + slideStep t / 4) a (Icc 0 1) := by
  simp only [RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends, List.map_cons,
    List.map_nil, List.append_nil, List.zip_cons_cons, List.zip_nil_left, List.mem_singleton,
    iSup_iSup_eq_left, rect_values, Block.comp_rect, mul_one, mul_zero, add_zero,
    tubeFigure_slide_point]
  congr 1
  funext t
  norm_num
  ring

/-- The figure of the structure isomorphism that opens the lanes with the line on the left. -/
theorem figure_openRowsLeft :
    (RibbonDiagramB.struct (openRowsLeft a V)).figure =
      lane (fun t => 1 / 4 - 3 / 16 * slideStep t) a (Icc 0 1) ⊔
        lane (fun t => 5 / 8 - 7 / 16 * slideStep t) (V, true) (Icc 0 1) ⊔
        lane (fun _ => 7 / 8) (V, false) (Icc 0 1) := by
  simp only [RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.append_nil, List.zip_cons_cons,
    List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false, iSup_or, iSup_sup_eq,
    iSup_iSup_eq_left, rect_values, Block.comp_rect, mul_one, mul_zero, add_zero, zero_add,
    tubeFigure_slide_point]
  rw [sup_assoc]
  norm_num [sub_eq_add_neg, mul_comm]

/-- The figure of the structure isomorphism that closes the lanes with the line on the left. -/
theorem figure_closeRowsLeft :
    (RibbonDiagramB.struct (closeRowsLeft a V)).figure =
      lane (fun t => 1 / 16 + 3 / 16 * slideStep t) a (Icc 0 1) ⊔
        lane (fun t => 3 / 16 + 7 / 16 * slideStep t) (V, true) (Icc 0 1) ⊔
        lane (fun _ => 7 / 8) (V, false) (Icc 0 1) := by
  simp only [RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.append_nil, List.zip_cons_cons,
    List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false, iSup_or, iSup_sup_eq,
    iSup_iSup_eq_left, rect_values, Block.comp_rect, mul_one, mul_zero, add_zero, zero_add,
    tubeFigure_slide_point]
  rw [sup_assoc]
  norm_num [mul_comm]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem differentiable_slideStep : Differentiable ℝ slideStep :=
  (contDiff_smoothStep _ _).differentiable (by simp)

attribute [local fun_prop] differentiable_slideStep

attribute [local fun_prop] contDiff_spread contDiff_lineProfile

/-! ### The ring -/

/-- The second coordinate, at the height `t`, of the ring over the vertical part of the closure
at `y`. -/
def ringGraph (e : ℝ) (g : ℝ → ℝ) (y t : ℝ) : ℝ :=
  (1 - spread t) * (e + y / 2) + spread t * g (e + y / 2)

theorem differentiable_ringGraph (e : ℝ) (g : ℝ → ℝ) (y : ℝ) :
    Differentiable ℝ (ringGraph e g y) := by
  have := contDiff_spread.differentiable (n := ∞) (by simp)
  unfold ringGraph
  fun_prop

theorem contDiff_ringMap (e : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (ringMap e g) := by
  have := contDiff_ringHeight
  have := contDiff_spread
  unfold ringMap
  fun_prop

/-- The derivative of the map onto the ring keeps the first coordinate direction. -/
theorem fderiv_ringMap_fst (e : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (ringMap e g) p (1, 0, 0) = (1, 0, 0) := by
  obtain ⟨x, y, z⟩ := p
  have hl : HasDerivAt (fun u : ℝ => ((u, y, z) : ℝ × ℝ × ℝ)) (1, 0, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x ((y, z) : ℝ × ℝ))
  have h := ((contDiff_ringMap e hg).differentiable (by simp) (x, y, z)).hasFDerivAt.comp_hasDerivAt
    x hl
  have h' : HasDerivAt (ringMap e g ∘ fun u : ℝ => ((u, y, z) : ℝ × ℝ × ℝ)) (1, 0, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x ((ringMap e g (0, y, z)).2))
  exact h.unique h'

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Near the lower part and near the upper part of the closure the map onto the ring is a box. -/
theorem ringMap_eventuallyEq (e : ℝ) (g : ℝ → ℝ) {p : ℝ × ℝ × ℝ} :
    (p.2.2 ≤ 1 / 2 → ringMap e g =ᶠ[nhds p] boxMap e (1 / 2) (3 / 16) (1 / 16)) ∧
      (5 / 8 ≤ p.2.2 → ringMap e g =ᶠ[nhds p] boxMap e (1 / 2) (95 / 128) (1 / 16)) := by
  constructor <;> intro h
  · filter_upwards [(isOpen_Iio.preimage (continuous_snd.comp continuous_snd)).mem_nhds
      (show p.2.2 ∈ Iio (17 / 32 : ℝ) by rw [mem_Iio]; linarith)] with q hq
    have hq' : q.2.2 < 17 / 32 := hq
    rw [ringMap, ringHeight_of_le hq'.le, spread_of_le (by linarith)]
    simp [boxMap]
    constructor <;> ring
  · filter_upwards [(isOpen_Ioi.preimage (continuous_snd.comp continuous_snd)).mem_nhds
      (show p.2.2 ∈ Ioi (19 / 32 : ℝ) by rw [mem_Ioi]; linarith)] with q hq
    have hq' : 19 / 32 < q.2.2 := hq
    rw [ringMap, ringHeight_of_ge hq'.le, spread_of_ge (by linarith)]
    simp [boxMap]
    constructor <;> ring

/-- The image of a box in the lower part of the closure. -/
theorem map_boxMap_ringMap_low (e : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {X Y : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y) (c d : ℝ) {a₀ b : ℝ}
    (hb : 0 ≤ b) (h : a₀ + b ≤ 1 / 2) :
    (f.figure.map (boxMap c d a₀ b)).map (ringMap e g) =
      f.figure.map (boxMap (e + 1 / 2 * c) (1 / 2 * d) (3 / 16 + 1 / 16 * a₀) (1 / 16 * b)) := by
  rw [← map_boxMap_boxMap f.figure c d a₀ b e (1 / 2) (3 / 16) (1 / 16),
    Figure.map_map (differentiable_boxMap _ _ _ _)
      ((contDiff_ringMap e hg).differentiable (by simp)),
    Figure.map_map (differentiable_boxMap _ _ _ _) (differentiable_boxMap _ _ _ _)]
  have hz : ∀ q : ℝ × ℝ × ℝ, q.2.2 ≤ 1 → (boxMap c d a₀ b q).2.2 ≤ 1 / 2 := fun q hq => by
    change a₀ + b * q.2.2 ≤ _
    nlinarith
  refine Figure.map_congr (fun z hz' => ?_) fun w hw q => ?_
  · exact ((ringMap_eventuallyEq e g).1 (hz _ ((figure_mem_cube f).1 z hz').2.2.2)).comp_tendsto
      (differentiable_boxMap c d a₀ b _).continuousAt
  · exact ((ringMap_eventuallyEq e g).1 (hz _ ((figure_mem_cube f).2 w hw q).2.2.le)).eq_of_nhds

/-- The image of a box in the upper part of the closure. -/
theorem map_boxMap_ringMap_high (e : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {X Y : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y) (c d : ℝ) {a₀ b : ℝ}
    (hb : 0 ≤ b) (h : 5 / 8 ≤ a₀) :
    (f.figure.map (boxMap c d a₀ b)).map (ringMap e g) =
      f.figure.map (boxMap (e + 1 / 2 * c) (1 / 2 * d) (95 / 128 + 1 / 16 * a₀) (1 / 16 * b)) := by
  rw [← map_boxMap_boxMap f.figure c d a₀ b e (1 / 2) (95 / 128) (1 / 16),
    Figure.map_map (differentiable_boxMap _ _ _ _)
      ((contDiff_ringMap e hg).differentiable (by simp)),
    Figure.map_map (differentiable_boxMap _ _ _ _) (differentiable_boxMap _ _ _ _)]
  have hz : ∀ q : ℝ × ℝ × ℝ, 0 ≤ q.2.2 → 5 / 8 ≤ (boxMap c d a₀ b q).2.2 := fun q hq => by
    change _ ≤ a₀ + b * q.2.2
    nlinarith
  refine Figure.map_congr (fun z hz' => ?_) fun w hw q => ?_
  · exact ((ringMap_eventuallyEq e g).2 (hz _ ((figure_mem_cube f).1 z hz').1.2.2)).comp_tendsto
      (differentiable_boxMap c d a₀ b _).continuousAt
  · exact ((ringMap_eventuallyEq e g).2 (hz _ ((figure_mem_cube f).2 w hw q).2.1.le)).eq_of_nhds

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a vertical part of the closure. -/
theorem map_lane_ringMap (e : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (y : ℝ) (b : C × Bool)
    {p q : ℝ} (hpq : p ≤ q) :
    (lane (fun _ => y) b (Icc p q)).map (ringMap e g) =
      lane (ringGraph e g y) b (Icc (ringHeight p) (ringHeight q)) :=
  map_lane ((contDiff_ringMap e hg).differentiable (by simp)) (differentiable_const y)
    (differentiable_ringGraph e g y) (contDiff_ringHeight.differentiable (by simp)) hpq
    (fun s _ => deriv_ringHeight_pos s) (fun _ => rfl)
    (fun _ => fderiv_ringMap_fst e hg _) b

/-- **The image of the closure of a vertical strand under the map onto the ring.** -/
theorem map_closure_ringMap (e : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))).closure.figure.map (ringMap e g) =
      (RibbonDiagramB.cup V).figure.map (boxMap e (1 / 2) (3 / 16) (1 / 32)) ⊔
        lane (ringGraph e g (1 / 4)) (V, true) (Icc (7 / 32) (25 / 32)) ⊔
        (RibbonDiagramB.twist (FreeMonoidalCategory.of (V, true))).figure.map
          (boxMap e (1 / 4) (25 / 32) (1 / 128)) ⊔
        lane (ringGraph e g (3 / 4)) (V, false) (Icc (7 / 32) (101 / 128)) ⊔
        (RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
          (FreeMonoidalCategory.of (V, false))).figure.map
          (boxMap e (1 / 2) (101 / 128) (1 / 128)) ⊔
        (RibbonDiagramB.cap V).figure.map (boxMap e (1 / 2) (51 / 64) (1 / 128)) := by
  simp only [RibbonDiagramB.closure, RibbonDiagramB.nestedCup, RibbonDiagramB.nestedCap,
    RibbonDiagramB.dualRow, figure_comp', figure_tensor', figure_id_of, Figure.map_sup,
    map_boxMap_boxMap]
  norm_num
  simp (disch := first | positivity | fun_prop) only [map_lane_boxMap]
  norm_num
  simp (disch := first | assumption | norm_num) only [map_lane_ringMap, map_boxMap_ringMap_low,
    map_boxMap_ringMap_high]
  norm_num [ringHeight_of_le, ringHeight_of_ge]
  ac_rfl

/-! ### The stages -/

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The fifteen pieces of a lane over the unit interval at the breaks of a stage. -/
theorem lane_breaks (w : ℝ → ℝ) :
    lane w a (Icc 0 1) =
      lane w a (Icc 0 (1 / 8)) ⊔ lane w a (Icc (1 / 8) (3 / 16)) ⊔
        lane w a (Icc (3 / 16) (7 / 32)) ⊔ lane w a (Icc (7 / 32) (1 / 4)) ⊔
        lane w a (Icc (1 / 4) (3 / 8)) ⊔ lane w a (Icc (3 / 8) (1 / 2)) ⊔
        lane w a (Icc (1 / 2) (5 / 8)) ⊔ lane w a (Icc (5 / 8) (3 / 4)) ⊔
        lane w a (Icc (3 / 4) (25 / 32)) ⊔ lane w a (Icc (25 / 32) (101 / 128)) ⊔
        lane w a (Icc (101 / 128) (51 / 64)) ⊔ lane w a (Icc (51 / 64) (103 / 128)) ⊔
        lane w a (Icc (103 / 128) (13 / 16)) ⊔ lane w a (Icc (13 / 16) (7 / 8)) ⊔
        lane w a (Icc (7 / 8) 1) := by
  simp (disch := norm_num) only [lane_Icc_sup]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The pieces of a lane between the cup and the twist. -/
theorem lane_breaks_up (w : ℝ → ℝ) (b : C × Bool) :
    lane w b (Icc (7 / 32) (25 / 32)) =
      lane w b (Icc (7 / 32) (1 / 4)) ⊔ lane w b (Icc (1 / 4) (3 / 8)) ⊔
        lane w b (Icc (3 / 8) (1 / 2)) ⊔ lane w b (Icc (1 / 2) (5 / 8)) ⊔
        lane w b (Icc (5 / 8) (3 / 4)) ⊔ lane w b (Icc (3 / 4) (25 / 32)) := by
  simp (disch := norm_num) only [lane_Icc_sup]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The pieces of a lane between the cup and the crossing. -/
theorem lane_breaks_down (w : ℝ → ℝ) (b : C × Bool) :
    lane w b (Icc (7 / 32) (101 / 128)) =
      lane w b (Icc (7 / 32) (1 / 4)) ⊔ lane w b (Icc (1 / 4) (3 / 8)) ⊔
        lane w b (Icc (3 / 8) (1 / 2)) ⊔ lane w b (Icc (1 / 2) (5 / 8)) ⊔
        lane w b (Icc (5 / 8) (3 / 4)) ⊔ lane w b (Icc (3 / 4) (25 / 32)) ⊔
        lane w b (Icc (25 / 32) (101 / 128)) := by
  simp (disch := norm_num) only [lane_Icc_sup]

theorem slideStep_eq_zero {t : ℝ} (h : t ≤ 1 / 3) : slideStep t = 0 :=
  smoothStep_of_le (by norm_num) h

theorem slideStep_eq_one {t : ℝ} (h : 2 / 3 ≤ t) : slideStep t = 1 :=
  smoothStep_of_ge (by norm_num) h

theorem step_arguments (t : ℝ) :
    (t - 1 / 8) / (1 / 16) = 16 * t - 2 ∧ (t - 13 / 16) / (1 / 16) = 16 * t - 13 ∧
      (t - 7 / 32) / (1 / 32) = 32 * t - 7 ∧ (t - 3 / 4) / (1 / 32) = 32 * t - 24 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The profile of the line is differentiable. -/
theorem differentiable_lineProfile : Differentiable ℝ lineProfile :=
  contDiff_lineProfile.differentiable (by simp)

/-- The extent of the lanes is differentiable. -/
theorem differentiable_spread : Differentiable ℝ spread :=
  contDiff_spread.differentiable (by simp)

attribute [local fun_prop] differentiable_lineProfile differentiable_spread

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The pieces of the line on the right. -/
theorem lineRight_pieces :
    lane lineProfile a (Icc 0 1) =
      lane (fun _ => 1 / 2) a (Icc 0 (1 / 8)) ⊔
        lane (fun t => 1 / 2 + slideStep ((t - 1 / 8) / (1 / 16)) / 4) a (Icc (1 / 8) (3 / 16)) ⊔
        lane (fun _ => 3 / 4) a (Icc (3 / 16) (7 / 32)) ⊔
        lane (fun t => 3 / 4 + 3 / 16 * slideStep ((t - 7 / 32) / (1 / 32))) a
            (Icc (7 / 32) (1 / 4)) ⊔
        lane (fun _ => 15 / 16) a (Icc (1 / 4) (3 / 8)) ⊔
        lane (fun _ => 15 / 16) a (Icc (3 / 8) (1 / 2)) ⊔
        lane (fun _ => 15 / 16) a (Icc (1 / 2) (5 / 8)) ⊔
        lane (fun _ => 15 / 16) a (Icc (5 / 8) (3 / 4)) ⊔
        lane (fun t => 15 / 16 - 3 / 16 * slideStep ((t - 3 / 4) / (1 / 32))) a
            (Icc (3 / 4) (25 / 32)) ⊔
        lane (fun _ => 3 / 4) a (Icc (25 / 32) (101 / 128)) ⊔
        lane (fun _ => 3 / 4) a (Icc (101 / 128) (51 / 64)) ⊔
        lane (fun _ => 3 / 4) a (Icc (51 / 64) (103 / 128)) ⊔
        lane (fun _ => 3 / 4) a (Icc (103 / 128) (13 / 16)) ⊔
        lane (fun t => 3 / 4 - slideStep ((t - 13 / 16) / (1 / 16)) / 4) a (Icc (13 / 16) (7 / 8)) ⊔
        lane (fun _ => 1 / 2) a (Icc (7 / 8) 1) := by
  rw [lane_breaks]
  repeat' refine congrArg₂ (· ⊔ ·) ?_ ?_
  all_goals refine lane_congr (by fun_prop) (by fun_prop) (by norm_num) (fun t ht => ?_) _
  all_goals
    obtain ⟨h, h'⟩ := mem_Icc.1 ht
    simp (disch := grind) only [lineProfile, spread, step_arguments, slideStep_eq_zero,
      slideStep_eq_one]
  all_goals ring

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The pieces of the downward strand with the line on the right. -/
theorem downRight_pieces (b : C × Bool) :
    lane (fun t => 3 / 8 + 7 / 16 * spread t) b (Icc (7 / 32) (101 / 128)) =
      lane (fun t => 3 / 8 + 7 / 16 * slideStep ((t - 7 / 32) / (1 / 32))) b
            (Icc (7 / 32) (1 / 4)) ⊔
        lane (fun _ => 13 / 16) b (Icc (1 / 4) (3 / 8)) ⊔
        lane (fun _ => 13 / 16) b (Icc (3 / 8) (1 / 2)) ⊔
        lane (fun _ => 13 / 16) b (Icc (1 / 2) (5 / 8)) ⊔
        lane (fun _ => 13 / 16) b (Icc (5 / 8) (3 / 4)) ⊔
        lane (fun t => 13 / 16 - 7 / 16 * slideStep ((t - 3 / 4) / (1 / 32))) b
            (Icc (3 / 4) (25 / 32)) ⊔
        lane (fun _ => 3 / 8) b (Icc (25 / 32) (101 / 128)) := by
  rw [lane_breaks_down]
  repeat' refine congrArg₂ (· ⊔ ·) ?_ ?_
  all_goals refine lane_congr (by fun_prop) (by fun_prop) (by norm_num) (fun t ht => ?_) _
  all_goals
    obtain ⟨h, h'⟩ := mem_Icc.1 ht
    simp (disch := grind) only [spread, step_arguments, slideStep_eq_zero,
      slideStep_eq_one]
  all_goals ring

/-- **The figure of the stage with the line on the right.** -/
theorem figure_stage :
    (passage (stageBot a V) (.id _) (.id _) (.id _) (.id _) (stageTop a V)).figure =
      lane lineProfile a (Icc 0 1) ⊔
        (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))).closure.figure.map
          ringMapRight := by
  obtain ⟨h1, h2, h3⟩ := openRight_values
  have eu : ringGraph 0 openRight (1 / 4) = fun _ => 1 / 8 := funext fun t => by
    norm_num [ringGraph, h1]
    ring
  have ed : ringGraph 0 openRight (3 / 4) = fun t => 3 / 8 + 7 / 16 * spread t := funext fun t => by
    norm_num [ringGraph, h3]
    ring
  rw [ringMapRight, map_closure_ringMap V 0 contDiff_openRight, eu, ed, lineRight_pieces,
    downRight_pieces, lane_breaks_up]
  simp only [figure_passage, stageBot, stageTop,
    figure_lanes, RibbonDiagramB.figure_id_tensor, figure_comp', figure_tensor', figure_id_of,
    figure_id_unit, map_bot, bot_sup_eq, figure_leftUnitor_inv, figure_leftUnitor_hom,
    figure_openRowsRight, figure_closeRowsRight, Figure.map_sup, map_boxMap_boxMap, leftBox,
    rightBox, layer]
  norm_num
  simp (disch := first | positivity | fun_prop) only [map_lane_boxMap]
  norm_num
  ac_rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The pieces of the line on the left. -/
theorem lineLeft_pieces :
    lane (fun t => 1 - lineProfile t) a (Icc 0 1) =
      lane (fun _ => 1 / 2) a (Icc 0 (1 / 8)) ⊔
        lane (fun t => 1 / 2 - slideStep ((t - 1 / 8) / (1 / 16)) / 4) a (Icc (1 / 8) (3 / 16)) ⊔
        lane (fun _ => 1 / 4) a (Icc (3 / 16) (7 / 32)) ⊔
        lane (fun t => 1 / 4 - 3 / 16 * slideStep ((t - 7 / 32) / (1 / 32))) a
            (Icc (7 / 32) (1 / 4)) ⊔
        lane (fun _ => 1 / 16) a (Icc (1 / 4) (3 / 8)) ⊔
        lane (fun _ => 1 / 16) a (Icc (3 / 8) (1 / 2)) ⊔
        lane (fun _ => 1 / 16) a (Icc (1 / 2) (5 / 8)) ⊔
        lane (fun _ => 1 / 16) a (Icc (5 / 8) (3 / 4)) ⊔
        lane (fun t => 1 / 16 + 3 / 16 * slideStep ((t - 3 / 4) / (1 / 32))) a
            (Icc (3 / 4) (25 / 32)) ⊔
        lane (fun _ => 1 / 4) a (Icc (25 / 32) (101 / 128)) ⊔
        lane (fun _ => 1 / 4) a (Icc (101 / 128) (51 / 64)) ⊔
        lane (fun _ => 1 / 4) a (Icc (51 / 64) (103 / 128)) ⊔
        lane (fun _ => 1 / 4) a (Icc (103 / 128) (13 / 16)) ⊔
        lane (fun t => 1 / 4 + slideStep ((t - 13 / 16) / (1 / 16)) / 4) a (Icc (13 / 16) (7 / 8)) ⊔
        lane (fun _ => 1 / 2) a (Icc (7 / 8) 1) := by
  rw [lane_breaks]
  repeat' refine congrArg₂ (· ⊔ ·) ?_ ?_
  all_goals refine lane_congr (by fun_prop) (by fun_prop) (by norm_num) (fun t ht => ?_) _
  all_goals
    obtain ⟨h, h'⟩ := mem_Icc.1 ht
    simp (disch := grind) only [lineProfile, spread, step_arguments, slideStep_eq_zero,
      slideStep_eq_one]
  all_goals ring

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The pieces of the upward strand with the line on the left. -/
theorem upLeft_pieces (b : C × Bool) :
    lane (fun t => 5 / 8 - 7 / 16 * spread t) b (Icc (7 / 32) (25 / 32)) =
      lane (fun t => 5 / 8 - 7 / 16 * slideStep ((t - 7 / 32) / (1 / 32))) b
            (Icc (7 / 32) (1 / 4)) ⊔
        lane (fun _ => 3 / 16) b (Icc (1 / 4) (3 / 8)) ⊔
        lane (fun _ => 3 / 16) b (Icc (3 / 8) (1 / 2)) ⊔
        lane (fun _ => 3 / 16) b (Icc (1 / 2) (5 / 8)) ⊔
        lane (fun _ => 3 / 16) b (Icc (5 / 8) (3 / 4)) ⊔
        lane (fun t => 3 / 16 + 7 / 16 * slideStep ((t - 3 / 4) / (1 / 32))) b
            (Icc (3 / 4) (25 / 32)) := by
  rw [lane_breaks_up]
  repeat' refine congrArg₂ (· ⊔ ·) ?_ ?_
  all_goals refine lane_congr (by fun_prop) (by fun_prop) (by norm_num) (fun t ht => ?_) _
  all_goals
    obtain ⟨h, h'⟩ := mem_Icc.1 ht
    simp (disch := grind) only [spread, step_arguments, slideStep_eq_zero,
      slideStep_eq_one]
  all_goals ring

/-- **The figure of the stage with the line on the left.** -/
theorem figure_stage' :
    (passage (stageBot' a V) (.id _) (.id _) (.id _) (.id _) (stageTop' a V)).figure =
      lane (fun t => 1 - lineProfile t) a (Icc 0 1) ⊔
        (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))).closure.figure.map ringMapLeft := by
  obtain ⟨h1, h2, h3⟩ := openLeft_values
  have eu : ringGraph (1 / 2) openLeft (1 / 4) = fun t => 5 / 8 - 7 / 16 * spread t :=
    funext fun t => by
      norm_num [ringGraph, h1]
      ring
  have ed : ringGraph (1 / 2) openLeft (3 / 4) = fun _ => 7 / 8 := funext fun t => by
    norm_num [ringGraph, h3]
    ring
  rw [ringMapLeft, map_closure_ringMap V (1 / 2) contDiff_openLeft, eu, ed, lineLeft_pieces,
    upLeft_pieces, lane_breaks_down]
  simp only [figure_passage, stageBot', stageTop',
    figure_lanes, RibbonDiagramB.figure_id_tensor, figure_comp', figure_tensor', figure_id_of,
    figure_id_unit, map_bot, sup_bot_eq, figure_rightUnitor_inv, figure_rightUnitor_hom,
    figure_openRowsLeft, figure_closeRowsLeft, Figure.map_sup, map_boxMap_boxMap, leftBox,
    rightBox, layer]
  norm_num
  simp (disch := first | positivity | fun_prop) only [map_lane_boxMap]
  norm_num
  ac_rfl

/-! ### The evaluations -/

section Eval

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The bracketing of the upper end of a stage. -/
theorem comp_top {X₁ X₂ X₃ X₄ X₅ X₆ X₇ : C} (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) (f₃ : X₃ ⟶ X₄)
    (f₄ : X₄ ⟶ X₅) (f₅ : X₅ ⟶ X₆) (f₆ : X₆ ⟶ X₇) :
    ((f₁ ≫ f₂) ≫ ((f₃ ≫ f₄) ≫ (f₅ ≫ 𝟙 X₆))) ≫ f₆ = f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ := by
  simp

variable [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The evaluation of the lower end of the stage with the line on the right. -/
theorem eval_stageBot :
    RibbonDiagramB.eval θ (stageBot a V) = wideIn (L := .of (V, true))
      (R := .tensor (.of (V, false)) (.of a)) ((λ_ _).inv ≫
        η_ V (Vᘁ : C) ▷ RibbonDiagramB.obj (.of a) ≫
          (α_ V (Vᘁ : C) (RibbonDiagramB.obj (.of a))).hom) := by
  simp only [stageBot, openRowsRight, RibbonDiagramB.eval_comp, RibbonDiagramB.eval_tensor,
    RibbonDiagramB.eval_struct, RibbonDiagramB.eval_id, RibbonDiagramB.eval_cup,
    Functor.map_comp, RibbonDiagramB.project_map_tensorHom,
    RibbonDiagramB.project_map_leftUnitor_inv, RibbonDiagramB.project_map_rightUnitor_inv,
    RibbonDiagramB.project_map_associator_hom]
  simp only [wideIn, ← tensorHom_id]
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

/-- The evaluation of the upper end of the stage with the line on the right. -/
theorem eval_stageTop :
    RibbonDiagramB.eval θ (stageTop a V) = wideOut (L := .of (V, true))
      (R := .tensor (.of (V, false)) (.of a))
        ((α_ V (Vᘁ : C) (RibbonDiagramB.obj (.of a))).inv ≫
          (θ.hom.app V ▷ (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom ≫ ε_ V (Vᘁ : C)) ▷
            RibbonDiagramB.obj (.of a) ≫ (λ_ _).hom) := by
  simp only [stageTop, closeRowsRight, RibbonDiagramB.eval_comp, RibbonDiagramB.eval_tensor,
    RibbonDiagramB.eval_struct, RibbonDiagramB.eval_id, RibbonDiagramB.eval_cap,
    RibbonDiagramB.eval_crossing, RibbonDiagramB.eval_twist,
    Functor.map_comp, RibbonDiagramB.project_map_tensorHom,
    RibbonDiagramB.project_map_leftUnitor_hom, RibbonDiagramB.project_map_rightUnitor_hom,
    RibbonDiagramB.project_map_associator_inv, tensorHom_id, comp_whiskerRight, Category.assoc]
  simp only [wideOut, ← tensorHom_id]
  exact comp_top ..

/-- The evaluation of the lower end of the stage with the line on the left. -/
theorem eval_stageBot' :
    RibbonDiagramB.eval θ (stageBot' a V) = wideIn (L := .tensor (.of a) (.of (V, true)))
      (R := .of (V, false)) ((ρ_ _).inv ≫
        RibbonDiagramB.obj (.of a) ◁ η_ V (Vᘁ : C) ≫
          (α_ (RibbonDiagramB.obj (.of a)) V (Vᘁ : C)).inv) := by
  simp only [stageBot', openRowsLeft, RibbonDiagramB.eval_comp, RibbonDiagramB.eval_tensor,
    RibbonDiagramB.eval_struct, RibbonDiagramB.eval_id, RibbonDiagramB.eval_cup,
    Functor.map_comp, RibbonDiagramB.project_map_tensorHom,
    RibbonDiagramB.project_map_rightUnitor_inv, RibbonDiagramB.project_map_leftUnitor_inv,
    RibbonDiagramB.project_map_associator_inv]
  simp only [wideIn, ← id_tensorHom]
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

/-- The evaluation of the upper end of the stage with the line on the left. -/
theorem eval_stageTop' :
    RibbonDiagramB.eval θ (stageTop' a V) = wideOut (L := .tensor (.of a) (.of (V, true)))
      (R := .of (V, false))
        ((α_ (RibbonDiagramB.obj (.of a)) V (Vᘁ : C)).hom ≫ RibbonDiagramB.obj (.of a) ◁
          (θ.hom.app V ▷ (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom ≫ ε_ V (Vᘁ : C)) ≫ (ρ_ _).hom) := by
  simp only [stageTop', closeRowsLeft, RibbonDiagramB.eval_comp, RibbonDiagramB.eval_tensor,
    RibbonDiagramB.eval_struct, RibbonDiagramB.eval_id, RibbonDiagramB.eval_cap,
    RibbonDiagramB.eval_crossing, RibbonDiagramB.eval_twist,
    Functor.map_comp, RibbonDiagramB.project_map_tensorHom,
    RibbonDiagramB.project_map_leftUnitor_hom, RibbonDiagramB.project_map_rightUnitor_hom,
    RibbonDiagramB.project_map_associator_hom, tensorHom_id,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  simp only [wideOut, ← tensorHom_id, ← id_tensorHom]
  exact comp_top ..

end Eval

end LatticeConjectures.Skein
