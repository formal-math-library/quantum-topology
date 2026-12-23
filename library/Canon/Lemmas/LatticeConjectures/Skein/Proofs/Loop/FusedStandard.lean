/-
The drawing of the expression of a coupon below three coupons.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.FusedShape
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value

/-!
# The value of a coupon below three coupons

The expression of a coupon from nothing below the juxtaposition of three coupons is drawn by one
of the drawings of `FusedShape`, so all of them have its value.

## Main definitions

* `LatticeConjectures.Skein.FusedData.standard`: the drawing of the expression.

## Main results

* `LatticeConjectures.Skein.FusedData.IsGood.exists_diagram_figure`: the diagram of a drawing has
  the value of the composite.
-/

open CategoryTheory MonoidalCategory Set Function RibbonGraphB RibbonDiagramB Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u}

/-- The left end of the part of the row in which each of the three rows stands. -/
def rowOffset : Fin 3 → ℝ :=
  ![0, 1 / 2, 3 / 4]

/-- The width of the part of the row in which each of the three rows stands. -/
def rowWidth : Fin 3 → ℝ :=
  ![1 / 2, 1 / 4, 1 / 4]

/-- The three parts of the row follow each other inside the interval. -/
theorem rowWidth_spec :
    (∀ i, 0 < rowWidth i ∧ 0 ≤ rowOffset i ∧ rowOffset i + rowWidth i ≤ 1 ∧
      rowOffset i + rowWidth i / 2 = topPlace i) ∧
      ∀ i j : Fin 3, i < j → rowOffset i + rowWidth i ≤ rowOffset j := by
  refine ⟨fun i => ?_, fun i j h => ?_⟩
  · fin_cases i <;> norm_num [rowOffset, rowWidth, topPlace]
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd h (by decide) | norm_num [rowOffset, rowWidth]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The map of the cube onto a layer of one half in height and the part of the row from `o` of
width `w`. -/
def layerMap (top : Bool) (o w : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, o + w * p.2.1, (RibbonGraphB.level top + p.2.2) / 2)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A layer keeps the framing of a leg. -/
theorem legFigure_map_layerMap (top h : Bool) (o w : ℝ) (m : Block) (c : C × Bool) :
    (legFigure h m c).map (layerMap top o w) =
      curveFigure (layerMap top o w ∘ leg h (m.app (1 / 2, 1 / 2)).2) (fun _ => (1, 0, 0))
        (outward c.2) c.1 := by
  have hd : ∀ p : ℝ × ℝ × ℝ, HasFDerivAt (layerMap top o w)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((w • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
          ((1 / 2 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))) p := fun p => by
    refine hasFDerivAt_fst.prodMk ((((hasFDerivAt_fst.comp p hasFDerivAt_snd).const_mul w).const_add
      o).prodMk ?_)
    refine (((hasFDerivAt_snd.comp p hasFDerivAt_snd).const_add
      (RibbonGraphB.level top)).const_mul (1 / 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun q => ?_)
    simp only [Function.comp_apply]
    ring
  rw [show legFigure h m c = curveFigure (leg h (m.app (1 / 2, 1 / 2)).2)
      (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward c.2) c.1 from rfl, curveFigure,
    curveFigureOn_map (fun p => (hd p).differentiableAt)
      ((contDiff_leg h _).differentiable (by simp))]
  congr 1
  funext s
  rw [(hd _).fderiv]
  simp

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The union over the entries of a product of rows is that over the two rows. -/
theorem iSup_zip_tensor (X Y : FreeMonoidalCategory (C × Bool))
    (g : Block → C × Bool → Figure C) :
    (⨆ z ∈ (places (X.tensor Y)).zip (ends (X.tensor Y)), g z.1 z.2) =
      (⨆ z ∈ (places X).zip (ends X), g (Block.lHalf.comp z.1) z.2) ⊔
        ⨆ z ∈ (places Y).zip (ends Y), g (Block.rHalf.comp z.1) z.2 := by
  simp only [places, ends]
  rw [List.zip_append (by rw [List.length_map, length_places]), List.zip_map_left,
    List.zip_map_left]
  simp only [List.mem_append, iSup_or, iSup_sup_eq, List.mem_map, iSup_exists, iSup_and]
  congr 1 <;>
  · rw [iSup_comm]
    refine iSup_congr fun z => ?_
    rw [iSup_comm]
    exact iSup_congr fun _ => iSup_iSup_eq_right

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The union over the entries of a row by their numbers. -/
theorem iSup_zip_eq (X : FreeMonoidalCategory (C × Bool)) (g : Block → C × Bool → Figure C) :
    (⨆ z ∈ (places X).zip (ends X), g z.1 z.2) =
      ⨆ j : Fin (ends X).length,
        g ((places X)[j.1]'(by rw [length_places]; exact j.2)) (rowEnd X j) := by
  refine (iSup_mem_list_eq_iSup_fin ((places X).zip (ends X))
    (by rw [List.length_zip, length_places, min_self]) (fun z => g z.1 z.2)).trans ?_
  simp only [List.getElem_zip]
  rfl

/-- The centre of a place in the left or right half. -/
theorem app_half_comp (m : Block) :
    ((Block.lHalf.comp m).app (1 / 2, 1 / 2)).2 = (m.app (1 / 2, 1 / 2)).2 / 2 ∧
      ((Block.rHalf.comp m).app (1 / 2, 1 / 2)).2 =
        1 / 2 + (m.app (1 / 2, 1 / 2)).2 / 2 := by
  constructor <;>
    simp [Block.comp, Block.app, Block.lin, Block.lHalf, Block.rHalf, Block.rect] <;> ring

namespace FusedData

variable {W : Fin 3 → FreeMonoidalCategory (C × Bool)} {t : Fin 3 → C × Bool} (F : FusedData W)

variable (W) in
/-- The drawing of the expression of a coupon below three coupons. -/
def standard : FusedData W where
  level := ![1 / 6, 1 / 3, 2 / 3, 5 / 6]
  root x := 1 / 4 + x / 2
  coupon i x := rowOffset i + rowWidth i * (1 / 4 + x / 2)
  lane a s :=
    rowOffset a.1 + rowWidth a.1 * rowY (W a.1) a.2 +
        (1 - smoothStep (1 / 3) (2 / 3) (2 * s)) *
          (1 / 4 - (rowOffset a.1 + rowWidth a.1 * rowY (W a.1) a.2) / 2) +
      rowWidth a.1 * (smoothStep (1 / 3) (2 / 3) (2 * s - 1) * (1 / 4 - rowY (W a.1) a.2 / 2))
  topLine i _ := topPlace i

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The drawing of the expression satisfies the conditions. -/
theorem isGood_standard : (standard W).IsGood := by
  obtain ⟨hw, hsep⟩ := rowWidth_spec
  have hy : ∀ a : LaneIndex W, rowY (W a.1) a.2 ∈ Ioo (0 : ℝ) 1 := fun a => rowY_mem _ _
  have hY : ∀ a : LaneIndex W,
      rowOffset a.1 + rowWidth a.1 * rowY (W a.1) a.2 ∈ Ioo (0 : ℝ) 1 := fun a => by
    obtain ⟨h1, h2, h3, -⟩ := hw a.1
    constructor <;> nlinarith [(hy a).1, (hy a).2]
  have hlo : ∀ a s, s ≤ (1 / 2 : ℝ) → (standard W).lane a s =
      rowOffset a.1 + rowWidth a.1 * rowY (W a.1) a.2 +
        (1 - smoothStep (1 / 3) (2 / 3) (2 * s)) *
          (1 / 4 - (rowOffset a.1 + rowWidth a.1 * rowY (W a.1) a.2) / 2) := fun a s hs => by
    change _ + _ + _ = _
    rw [smoothStep_of_le (show (1 / 3 : ℝ) < 2 / 3 by norm_num)
      (show 2 * s - 1 ≤ 1 / 3 by linarith)]
    ring
  have hhi : ∀ a s, (1 / 2 : ℝ) ≤ s → (standard W).lane a s = rowOffset a.1 + rowWidth a.1 *
      (rowY (W a.1) a.2 +
        smoothStep (1 / 3) (2 / 3) (2 * s - 1) * (1 / 4 - rowY (W a.1) a.2 / 2)) := fun a s hs => by
    change _ + _ + _ = _
    rw [smoothStep_of_ge (show (1 / 3 : ℝ) < 2 / 3 by norm_num)
      (show 2 / 3 ≤ 2 * s by linarith)]
    ring
  have hbend : ∀ {y σ : ℝ}, y ∈ Ioo (0 : ℝ) 1 → σ ∈ Icc (0 : ℝ) 1 →
      y + σ * (1 / 4 - y / 2) ∈ Ioo (0 : ℝ) 1 := fun hy hσ => by
    constructor <;> nlinarith [hy.1, hy.2, hσ.1, hσ.2]
  have hstep : ∀ x : ℝ, smoothStep (1 / 3) (2 / 3) x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  have hrow : ∀ a b : LaneIndex W, laneLt a b →
      rowOffset a.1 + rowWidth a.1 * rowY (W a.1) a.2 <
        rowOffset b.1 + rowWidth b.1 * rowY (W b.1) b.2 := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ (h | ⟨h, hj⟩)
    · have := hsep i i' h
      nlinarith [(hy ⟨i, j⟩).2, (hy ⟨i', j'⟩).1, (hw i).1, (hw i').1]
    · obtain rfl : i = i' := h
      exact add_lt_add_right (mul_lt_mul_of_pos_left (strictMono_rowY _ hj) (hw i).1) _
  exact {
    level_strictMono := Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i <;> simp [standard] <;> norm_num
    level_mem := fun i => by fin_cases i <;> norm_num [standard]
    contDiff_root := contDiff_const.add (contDiff_id.div_const _)
    contDiff_coupon := fun i =>
      contDiff_const.add (contDiff_const.mul (contDiff_const.add (contDiff_id.div_const _)))
    contDiff_lane := fun a => (contDiff_const.add ((contDiff_const.sub
      ((contDiff_smoothStep _ _).comp (contDiff_const.mul contDiff_id))).mul contDiff_const)).add
      (contDiff_const.mul (((contDiff_smoothStep _ _).comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul contDiff_const))
    contDiff_topLine := fun i => contDiff_const
    deriv_root_pos := fun x _ => by simp [standard]
    deriv_coupon_pos := fun i x _ => by simpa [standard] using (hw i).1
    root_mem := by norm_num [standard]
    coupon_mem := fun i => by
      obtain ⟨h1, h2, h3, -⟩ := hw i
      constructor <;> simp only [standard] <;> nlinarith
    coupon_lt := fun i j h => by
      have := hsep i j h
      simp only [standard]
      nlinarith [(hw i).1, (hw j).1]
    lane_mem := fun a s hs => by
      obtain ⟨h1, h2, h3, -⟩ := hw a.1
      rcases le_total s (1 / 2) with h | h
      · rw [hlo a s h]
        exact hbend (hY a) ⟨by linarith [(hstep (2 * s)).2], by linarith [(hstep (2 * s)).1]⟩
      · rw [hhi a s h]
        obtain ⟨h4, h5⟩ := hbend (hy a) (hstep (2 * s - 1))
        constructor <;> nlinarith
    lane_lt := fun a b hab s hs => by
      rcases le_total s (1 / 2) with h | h
      · rw [hlo a s h, hlo b s h]
        nlinarith [hrow a b hab, (hstep (2 * s)).1, (hstep (2 * s)).2]
      · rw [hhi a s h, hhi b s h]
        have hσ := hstep (2 * s - 1)
        obtain ⟨i, j⟩ := a
        obtain ⟨i', j'⟩ := b
        rcases hab with h' | ⟨h', hj⟩
        · nlinarith [hsep i i' h', (hw i).1, (hw i').1, (hbend (hy ⟨i, j⟩) hσ).2,
            (hbend (hy ⟨i', j'⟩) hσ).1]
        · obtain rfl : i = i' := h'
          refine add_lt_add_right (mul_lt_mul_of_pos_left ?_ (hw i).1) _
          nlinarith [strictMono_rowY (W i) hj, hσ.1, hσ.2]
    lane_zero := fun a => by
      rw [hlo a 0 (by norm_num)]
      obtain ⟨h1, h2⟩ := hY a
      rw [smoothStep_of_le (show (1 / 3 : ℝ) < 2 / 3 by norm_num) (by norm_num)]
      constructor <;> simp only [standard] <;> linarith
    lane_one := fun a => by
      rw [hhi a 1 (by norm_num)]
      obtain ⟨h1, h2⟩ := hy a
      rw [smoothStep_of_ge (show (1 / 3 : ℝ) < 2 / 3 by norm_num) (by norm_num)]
      constructor <;> simp only [standard] <;> nlinarith [(hw a.1).1]
    topLine_mem := fun i s _ => by fin_cases i <;> norm_num [standard, topPlace]
    topLine_lt := fun i j h s _ => by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd h (by decide) | norm_num [standard, topPlace]
    topLine_zero := fun i => by
      constructor <;> simp only [standard, ← (hw i).2.2.2] <;> linarith [(hw i).1]
    topLine_one := fun i => Eventually.of_forall fun _ => rfl }

/-- The figure of the lower coupon in the expression. -/
theorem map_squeeze_bottom (φ : 𝟙_ C ⟶ obj (bottomRow W)) :
    (RibbonDiagramB.coupon FreeMonoidalCategory.unit (bottomRow W) φ).figure.map (squeeze false) =
      (⨆ a : LaneIndex W, curveFigure
        (layerMap false 0 1 ∘ leg true (rowOffset a.1 + rowWidth a.1 * rowY (W a.1) a.2))
        (fun _ => (1, 0, 0)) (outward (rowEnd (W a.1) a.2).2) (rowEnd (W a.1) a.2).1) ⊔
      (∅, {(unitSquare.domRestrict fun q =>
        ((1 / 2 : ℝ), 1 / 4 + q.1 / 2, levelLine (1 / 6) (1 / 3) q.2),
        Arrow.mk ((rowIso (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).hom ≫ φ ≫
          (rowIso (bottomRow W)).inv))}) := by
  have hsq : squeeze false = layerMap false 0 1 := by
    funext p; simp [squeeze, layerMap]
  simp only [RibbonDiagramB.figure, Figure.map_sup, hsq]
  rw [show (⨆ z ∈ (places (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).zip
      (ends FreeMonoidalCategory.unit), legFigure (C := C) false z.1 z.2) = ⊥ by
    simp [places, RibbonDiagramB.ends]]
  rw [show Figure.map (layerMap false 0 1) (⊥ : Figure C) = ⊥ from
    Prod.ext (image_empty _) (image_empty _), bot_sup_eq]
  congr 1
  · rw [iSup_zip_tensor (W 0) _ fun m c => legFigure true m c,
      iSup_zip_tensor (W 1) (W 2) fun m c => legFigure true (Block.rHalf.comp m) c,
      iSup_zip_eq (W 0) fun m c => legFigure true (Block.lHalf.comp m) c,
      iSup_zip_eq (W 1) fun m c => legFigure true (Block.rHalf.comp (Block.lHalf.comp m)) c,
      iSup_zip_eq (W 2) fun m c => legFigure true (Block.rHalf.comp (Block.rHalf.comp m)) c]
    simp only [Figure.map_sup, Figure.map_iSup, legFigure_map_layerMap, app_half_comp]
    rw [iSup_sigma, _root_.iSup_fin_three, sup_assoc]
    congr 1
    · refine iSup_congr fun j => ?_
      simp only [rowY, rowOffset, rowWidth, Matrix.cons_val_zero]
      congr 3
      ring
    congr 1
    · refine iSup_congr fun j => ?_
      simp only [rowY, rowOffset, rowWidth, Matrix.cons_val_one, Matrix.cons_val_zero]
      congr 3
      ring
    · refine iSup_congr fun j => ?_
      simp only [rowY, rowOffset, rowWidth, Matrix.cons_val]
      congr 3
      ring
  · refine Prod.ext (image_empty _) ?_
    simp only [Figure.map, image_singleton]
    refine congrArg (fun w => ({w} : Set _)) (Prod.ext (funext fun q => ?_) rfl)
    simp [layerMap, square, levelLine, RibbonGraphB.level, Set.domRestrict]
    ring

/-- The figure of one of the upper coupons in the expression. -/
theorem map_layerMap_coupon (i : Fin 3)
    (f : obj (W i) ⟶ obj (FreeMonoidalCategory.of (t i))) :
    (RibbonDiagramB.coupon (W i) (FreeMonoidalCategory.of (t i)) f).figure.map
        (layerMap true (rowOffset i) (rowWidth i)) =
      (⨆ j : Fin (ends (W i)).length, curveFigure
        (layerMap true (rowOffset i) (rowWidth i) ∘ leg false (rowY (W i) j))
        (fun _ => (1, 0, 0)) (outward (rowEnd (W i) j).2) (rowEnd (W i) j).1) ⊔
      curveFigure (layerMap true (rowOffset i) (rowWidth i) ∘ leg true (1 / 2))
        (fun _ => (1, 0, 0)) (outward (t i).2) (t i).1 ⊔
      (∅, {(unitSquare.domRestrict fun q =>
        ((1 / 2 : ℝ), rowOffset i + rowWidth i * (1 / 4 + q.1 / 2),
          levelLine (2 / 3) (5 / 6) q.2),
        Arrow.mk ((rowIso (W i)).hom ≫ f ≫ (rowIso (FreeMonoidalCategory.of (t i))).inv))}) := by
  simp only [RibbonDiagramB.figure, Figure.map_sup]
  rw [iSup_zip_eq (W i) fun m c => legFigure false m c,
    show (⨆ z ∈ (places (FreeMonoidalCategory.of (t i))).zip
      (ends (FreeMonoidalCategory.of (t i))), legFigure true z.1 z.2) =
        legFigure true Block.one (t i) by simp [places, RibbonDiagramB.ends]]
  simp only [Figure.map_iSup, legFigure_map_layerMap]
  congr 2
  · rw [show (Block.one.app (1 / 2, 1 / 2)).2 = (1 / 2 : ℝ) by
      simp [Block.app, Block.one]]
  · refine Prod.ext (image_empty _) ?_
    simp only [Figure.map, image_singleton]
    refine congrArg (fun w => ({w} : Set _)) (Prod.ext (funext fun q => ?_) rfl)
    simp [layerMap, square, levelLine, RibbonGraphB.level, Set.domRestrict]
    ring

omit [RightRigidCategory C] [MonoidalCategory C] in
/-- The two legs at a lane of the standard drawing are the lane. -/
theorem standard_lane_figure (a : LaneIndex W) (σ : ℝ) (X : C) :
    curveFigure (layerMap false 0 1 ∘ leg true (rowOffset a.1 + rowWidth a.1 * rowY (W a.1) a.2))
        (fun _ => (1, 0, 0)) σ X ⊔
      curveFigure (layerMap true (rowOffset a.1) (rowWidth a.1) ∘ leg false (rowY (W a.1) a.2))
        (fun _ => (1, 0, 0)) σ X =
    curveFigure (fun s => ((1 / 2 : ℝ), (standard W).laneCurve a s)) (fun _ => (1, 0, 0)) σ X := by
  have hc : Differentiable ℝ fun s => ((1 / 2 : ℝ), (standard W).laneCurve a s) :=
    (contDiff_const.prodMk (((isGood_standard (W := W)).contDiff_lane a).prodMk
      (contDiff_const.add (contDiff_const.mul contDiff_id)))).differentiable (by simp)
  have hlm : ∀ (top : Bool) o w, ContDiff ℝ ∞ (layerMap top o w) := fun top o w =>
    contDiff_fst.prodMk ((contDiff_const.add (contDiff_const.mul
      contDiff_snd.fst)).prodMk ((contDiff_const.add contDiff_snd.snd).div_const _))
  have himg : ∀ c lo hi : ℝ, (fun s => 2 * s + c) '' Icc lo hi = Icc (2 * lo + c) (2 * hi + c) :=
    fun c lo hi => by
      ext x
      simp only [mem_image, mem_Icc]
      exact ⟨fun ⟨s, hs, e⟩ => ⟨by linarith, by linarith⟩,
        fun hx => ⟨(x - c) / 2, ⟨by linarith, by linarith⟩, by ring⟩⟩
  conv_rhs => rw [curveFigure, ← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) ≤ 1 by norm_num), curveFigureOn_union]
  congr 1
  · rw [curveFigureOn_congr (γ' := fun s => (layerMap false 0 1 ∘
        leg true (rowOffset a.1 + rowWidth a.1 * rowY (W a.1) a.2)) (2 * s + 0))
      (ν' := fun _ => (1, 0, 0)) (by norm_num) hc
      (((hlm _ _ _).comp (contDiff_leg _ _)).comp
        ((contDiff_const.mul contDiff_id).add contDiff_const) |>.differentiable (by simp))
      (fun s hs => ?_) (fun _ _ => rfl),
      curveFigureOn_comp_affine_of_pos _ (layerMap false 0 1 ∘
        leg true (rowOffset a.1 + rowWidth a.1 * rowY (W a.1) a.2)) (fun _ => (1, 0, 0))
        σ X (by norm_num : (0 : ℝ) < 2) 0, himg]
    · norm_num [curveFigure]
    · simp only [Function.comp_apply, layerMap, leg, laneCurve, standard, levelLine,
        RibbonGraphB.level, if_true, Bool.false_eq_true, if_false, add_zero,
        smoothStep_of_le (show (1 / 3 : ℝ) < 2 / 3 by norm_num)
          (show 2 * s - 1 ≤ 1 / 3 by linarith [hs.2])]
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp
      ring
  · rw [curveFigureOn_congr (γ' := fun s => (layerMap true (rowOffset a.1) (rowWidth a.1) ∘
        leg false (rowY (W a.1) a.2)) (2 * s + -1))
      (ν' := fun _ => (1, 0, 0)) (by norm_num) hc
      (((hlm _ _ _).comp (contDiff_leg _ _)).comp
        ((contDiff_const.mul contDiff_id).add contDiff_const) |>.differentiable (by simp))
      (fun s hs => ?_) (fun _ _ => rfl),
      curveFigureOn_comp_affine_of_pos _ (layerMap true (rowOffset a.1) (rowWidth a.1) ∘
        leg false (rowY (W a.1) a.2)) (fun _ => (1, 0, 0))
        σ X (by norm_num : (0 : ℝ) < 2) (-1), himg]
    · norm_num [curveFigure]
    · simp only [Function.comp_apply, layerMap, leg, laneCurve, standard, levelLine,
        RibbonGraphB.level, if_true, Bool.false_eq_true, if_false, ← sub_eq_add_neg,
        smoothStep_of_ge (show (1 / 3 : ℝ) < 2 / 3 by norm_num)
          (show 2 / 3 ≤ 2 * s by linarith [hs.1])]
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp <;> ring

/-- **The expression is drawn by the standard drawing.** -/
theorem figure_fusedExpr (φ : 𝟙_ C ⟶ obj (bottomRow W))
    (f : ∀ i, obj (W i) ⟶ obj (FreeMonoidalCategory.of (t i))) :
    (fusedExpr W t φ f).figure = (standard W).figure t φ f := by
  have hl : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p := contDiff_id
  have hsq : ∀ (A : Block) (top : Bool) (o w : ℝ), (∀ p : ℝ × ℝ, A.app p = (p.1, o + w * p.2)) →
      squeeze top ∘ Block.tube (fun _ => A) = layerMap top o w := fun A top o w hA => by
    funext p
    simp [squeeze, layerMap, Block.tube, hA]
  have hup : ∀ (F₀ F₁ F₂ : Figure C),
      (F₀.map (Block.tube fun _ => Block.lHalf) ⊔
          (F₁.map (Block.tube fun _ => Block.lHalf) ⊔
            F₂.map (Block.tube fun _ => Block.rHalf)).map
            (Block.tube fun _ => Block.rHalf)).map (squeeze true) =
        F₀.map (layerMap true 0 (1 / 2)) ⊔ F₁.map (layerMap true (1 / 2) (1 / 4)) ⊔
          F₂.map (layerMap true (3 / 4) (1 / 4)) := by
    intro F₀ F₁ F₂
    have hs : Differentiable ℝ (squeeze true) := (contDiff_squeeze true).differentiable (by simp)
    have ht : ∀ A : Block, Differentiable ℝ (Block.tube fun _ => A) := fun A =>
      (Block.contDiff_tube contDiff_const).differentiable (by simp)
    simp only [Figure.map_sup, Figure.map_map (ht _) hs, Figure.map_map (ht _) (hs.comp (ht _))]
    rw [sup_assoc]
    congr 1
    · rw [hsq Block.lHalf true 0 (1 / 2) fun p => by
        simp [Block.app, Block.lHalf, Block.rect]; ring]
    congr 1 <;> refine congrArg (fun g => Figure.map g _) (funext fun p => ?_) <;>
      simp [squeeze, layerMap, Block.tube, Block.app, Block.lHalf, Block.rHalf,
        Block.rect] <;> ring
  have htop : ∀ i, layerMap true (rowOffset i) (rowWidth i) ∘ leg true (1 / 2) =
      fun s => ((1 / 2 : ℝ), (standard W).topCurve i s) := fun i => by
    funext s
    simp only [Function.comp_apply, layerMap, leg, topCurve, standard, levelLine,
      RibbonGraphB.level, if_true, ← (rowWidth_spec.1 i).2.2.2]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp <;> ring
  change (RibbonDiagramB.coupon FreeMonoidalCategory.unit (bottomRow W) φ).figure.map
      (squeeze false) ⊔
    ((RibbonDiagramB.coupon (W 0) _ (f 0)).figure.map (Block.tube fun _ => Block.lHalf) ⊔
      ((RibbonDiagramB.coupon (W 1) _ (f 1)).figure.map (Block.tube fun _ => Block.lHalf) ⊔
        (RibbonDiagramB.coupon (W 2) _ (f 2)).figure.map (Block.tube fun _ => Block.rHalf)).map
        (Block.tube fun _ => Block.rHalf)).map (squeeze true) = _
  rw [hup, map_squeeze_bottom φ,
    show layerMap true 0 (1 / 2) = layerMap true (rowOffset 0) (rowWidth 0) from rfl,
    show layerMap true (1 / 2) (1 / 4) = layerMap true (rowOffset 1) (rowWidth 1) from rfl,
    show layerMap true (3 / 4) (1 / 4) = layerMap true (rowOffset 2) (rowWidth 2) from rfl,
    map_layerMap_coupon 0, map_layerMap_coupon 1, map_layerMap_coupon 2]
  simp only [figure, ← standard_lane_figure, ← htop, iSup_sup_eq, _root_.iSup_fin_three, iSup_sigma]
  refine Prod.ext ?_ ?_
  · ext z
    simp only [Prod.fst_sup, sup_eq_union, mem_union, mem_empty_iff_false, or_false]
    tauto
  · have hr : ∀ g : Fin 3 → (unitSquare → ℝ × ℝ × ℝ) × Arrow C,
        range g = {g 0, g 1, g 2} := fun g => by
      ext x; simp [Fin.exists_fin_succ, eq_comm]
    simp only [Prod.snd_sup, Prod.snd_iSup, curveFigure, curveFigureOn_snd, sup_eq_union,
      iSup_eq_iUnion, iUnion_empty, empty_union, union_empty, hr]
    ext z
    simp [standard]
    tauto

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The value of the expression. -/
theorem eval_fusedExpr (φ : 𝟙_ C ⟶ obj (bottomRow W))
    (f : ∀ i, obj (W i) ⟶ obj (FreeMonoidalCategory.of (t i))) :
    RibbonDiagramB.eval θ (fusedExpr W t φ f) = φ ≫ (f 0 ⊗ₘ (f 1 ⊗ₘ f 2)) := by
  simp only [fusedExpr, eval_comp, eval_tensor, eval_coupon]
  rfl

variable {F} in
/-- **The diagram of a coupon below three coupons has the value of the composite.** -/
theorem IsGood.exists_diagram_figure (hθ : TensorCat.IsRibbon θ) (h : F.IsGood)
    (φ : 𝟙_ C ⟶ obj (bottomRow W))
    (f : ∀ i, obj (W i) ⟶ obj (FreeMonoidalCategory.of (t i))) :
    ∃ Λ : Diagram (boundary (C := C) FreeMonoidalCategory.unit) (boundary (topRow t)),
      Λ.figure = F.figure t φ f ∧
        Λ.presentedVal hθ (isCentred_boundary _) (isCentred_boundary _) =
          (rowEval FreeMonoidalCategory.unit).hom ≫
            RibbonDiagramB.eval θ (fusedExpr W t φ f) ≫ (rowEval (topRow t)).inv := by
  set col := fusedColouring W t φ f
  have hA := isCentred_boundary (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))
  have hB := isCentred_boundary (topRow t)
  set P := fun u => (F.mix (standard W) u).planar t with hP
  have hgood : ∀ u ∈ Icc (0 : ℝ) 1, (P u).IsGood col (boundary FreeMonoidalCategory.unit)
      (boundary (topRow t)) := fun u hu => (h.mix isGood_standard hu).isGood_planar φ f
  have h0 : F.mix (standard W) 0 = F := by
    obtain ⟨_, _, _, _, _⟩ := F
    simp [FusedData.mix]
  have h1 : F.mix (standard W) 1 = standard W := by
    simp [FusedData.mix, standard]
  obtain ⟨D, hD⟩ := (hgood 0 (left_mem_Icc.2 zero_le_one)).exists_diagram hA hB
  obtain ⟨D', hD'⟩ := (hgood 1 (right_mem_Icc.2 zero_le_one)).exists_diagram hA hB
  refine ⟨D, ?_, ?_⟩
  · rw [← shapeFigure_shape, hD]
    simp only [hP, h0]
    exact F.shapeFigure_planar φ f
  · have hF : D'.figure = (fusedExpr W t φ f).figure := by
      rw [figure_fusedExpr, ← shapeFigure_shape, hD']
      simp only [hP, h1]
      exact (standard W).shapeFigure_planar φ f
    refine (PlanarCurves.presentedVal_eq_of_family hθ P (fun r => ?_) (fun c => ?_) (fun c => ?_)
      (fun c => ?_) hgood hA hB hD hD').trans (hasValue_presentedVal hθ _ D' hF)
    · have hmix : ∀ {f g : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
          ContDiff ℝ ∞ fun z : ℝ × ℝ => (1 - z.1) * f z.2 + z.1 * g z.2 := fun hf hg =>
        ((contDiff_const.sub contDiff_fst).mul (hf.comp contDiff_snd)).add
          (contDiff_fst.mul (hg.comp contDiff_snd))
      have hlev : ∀ i, ContDiff ℝ ∞ fun z : ℝ × ℝ => (F.mix (standard W) z.1).level i := fun i =>
        ((contDiff_const.sub contDiff_fst).mul contDiff_const).add
          (contDiff_fst.mul contDiff_const)
      obtain ⟨a | i, rfl⟩ := (fusedEnum W).surjective r <;>
        simp only [hP, planar_curve, Sum.elim_inl, Sum.elim_inr, laneCurve, topCurve, levelLine]
      · exact (hmix (h.contDiff_lane a) (isGood_standard.contDiff_lane a)).prodMk
          ((hlev 1).add (((hlev 2).sub (hlev 1)).mul contDiff_snd))
      · exact (hmix (h.contDiff_topLine i) (isGood_standard.contDiff_topLine i)).prodMk
          ((hlev 3).add ((contDiff_const.sub (hlev 3)).mul contDiff_snd))
    · have hmix : ∀ {f g : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
          ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => (1 - z.1) * f z.2.1 + z.1 * g z.2.1 := fun hf hg =>
        ((contDiff_const.sub contDiff_fst).mul (hf.comp contDiff_snd.fst)).add
          (contDiff_fst.mul (hg.comp contDiff_snd.fst))
      change Fin 4 at c
      induction c using Fin.cases with
      | zero => exact hmix h.contDiff_root isGood_standard.contDiff_root
      | succ i => exact hmix (h.contDiff_coupon i) (isGood_standard.contDiff_coupon i)
    · change Fin 4 at c
      induction c using Fin.cases <;>
        exact ((contDiff_const.sub contDiff_id).mul contDiff_const).add
          (contDiff_id.mul contDiff_const)
    · have hlev : ∀ i, ContDiff ℝ ∞ fun u : ℝ => (F.mix (standard W) u).level i := fun i =>
        ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
      change Fin 4 at c
      induction c using Fin.cases with
      | zero => exact (hlev 1).sub (hlev 0)
      | succ i => exact (hlev 3).sub (hlev 2)

end FusedData

end LatticeConjectures.Skein
