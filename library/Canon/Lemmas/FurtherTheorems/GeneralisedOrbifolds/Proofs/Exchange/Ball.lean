/-
The balls of the patterns of moves with any colours.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanBallMirror
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.Dissection

/-!
# The balls of the patterns of moves with any colours

The two sides of a pattern of moves are coloured by an object at every one of the ten triangles and
a morphism at every one of the five tetrahedra.  The column of a drawable plan draws both sides for
all colours, so the colours have a value as soon as the values of the two drawings agree up to a
scalar.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.PatternBall σ P`: the dissected balls of a pattern.
* `FurtherTheorems.GeneralisedOrbifolds.PatternBall.HasValue`: the colours with drawings in a ratio.
* `FurtherTheorems.GeneralisedOrbifolds.planBall`, `planBallMirror`: the balls of a plan.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.hasValue_plan`, `hasValue_plan_mirror`: the colours of a plan.
-/

open Set Filter Function CategoryTheory MonoidalCategory TensorCat RibbonGraphB
open DGGPR.Spanning (column columnSlab)
open DefectTQFT DefectTQFT.MoveBall DefectTQFT.MoveBall.PatternPlan FieldTheoryResults.Orbifold
open LatticeConjectures.Skein (IsSpaceChart)
open scoped Manifold ContDiff Topology

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

/-- **A dissected ball of the pattern `P` with the sign `σ`**: in the first system the tetrahedra
miss the places in `P`, in the second the others, and the signs alternate with the missing place. -/
structure PatternBall (σ : Bool) (P : Finset (Fin 5)) where
  /-- The number of free faces. -/
  count : ℕ
  /-- The dissected ball. -/
  ball : Dissection Bool count
  /-- The missing places. -/
  miss : ∀ i, Fin (ball.system i).card ↪ Fin 5
  cell_eq_iff : ∀ i t t' y y', (ball.system i).cell t y = (ball.system i).cell t' y' ↔
    ModelBall.point (miss i t) y = ModelBall.point (miss i t') y'
  point_eq_of_frontier : ∀ i i' t t' y y', (ball.system i).cell t y = (ball.system i').cell t' y' →
    ((ball.system i).cell t y : ℝ × ℝ × ℝ) ∈ frontier ball.space →
      ModelBall.point (miss i t) y = ModelBall.point (miss i' t') y'
  mem_frontier_iff : ∀ i t y, ((ball.system i).cell t y : ℝ × ℝ × ℝ) ∈ frontier ball.space ↔
    ∃ l, l ∉ range (miss i) ∧ ModelBall.point (miss i t) y l = 0
  range_false : range (miss false) = (P : Set (Fin 5))
  range_true : range (miss true) = (P : Set (Fin 5))ᶜ
  positive : ∀ i t, (ball.system i).positive t = cellSign σ i (miss i t)

variable {σ : Bool} {P : Finset (Fin 5)}

/-- The dissected ball read backwards. -/
def _root_.FurtherTheorems.GeneralisedOrbifolds.Dissection.swap {n : ℕ} (B : Dissection Bool n) :
    Dissection Bool n where
  space := B.space
  isCompact_space := B.isCompact_space
  system i := B.system !i
  outer i := B.outer !i
  outer_injective i := B.outer_injective !i
  mate_eq_none_iff i := B.mate_eq_none_iff !i
  cell_outer i i' := B.cell_outer (!i) !i'
  germ_outer i i' := B.germ_outer (!i) !i'
  outgoing_outer i i' := B.outgoing_outer (!i) !i'
  isInnerRegular i := B.isInnerRegular !i

/-- **The ball read backwards** is that of the opposite pattern. -/
def PatternBall.swap (Q : PatternBall σ P) : PatternBall (!σ) Pᶜ where
  count := Q.count
  ball := Q.ball.swap
  miss i := Q.miss !i
  cell_eq_iff i := Q.cell_eq_iff !i
  point_eq_of_frontier i i' := Q.point_eq_of_frontier (!i) !i'
  mem_frontier_iff i := Q.mem_frontier_iff !i
  range_false := by
    rw [Finset.coe_compl]
    exact Q.range_true
  range_true := by
    rw [Finset.coe_compl, compl_compl]
    exact Q.range_false
  positive i t := by
    refine (Q.positive (!i) t).trans ?_
    cases i <;> cases σ <;> simp [cellSign, ← Nat.not_even_iff_odd] <;> rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] {k : Type w} [Semiring k] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)

/-- The picture of the ball read backwards. -/
def Dissection.Picture.swap {n : ℕ} {B : Dissection Bool n} (D : B.Picture C) :
    B.swap.Picture C where
  data i := D.data !i
  obj_outer i i' := D.obj_outer (!i) !i'
  bottom := D.bottom
  top := D.top
  isCentred_bottom := D.isCentred_bottom
  isCentred_top := D.isCentred_top
  drawing i := D.drawing !i
  drawing_upright i := D.drawing_upright !i
  chart := D.chart
  domain := D.domain
  isSpaceChart := D.isSpaceChart
  column_subset := D.column_subset
  mapsTo_chart := D.mapsTo_chart
  rest := D.rest
  rest_strands := D.rest_strands
  rest_coupons := D.rest_coupons
  figure_eq i := D.figure_eq !i

/-- **The colours `X` and the coupons `g` have drawings in the ratio `r₀ : r₁`**: the cell that
misses `l` has the colour `X l j` at the face `j` and the coupon `g l`; `r₁` times the drawing of
the second system is `r₀` times that of the first. -/
def PatternBall.HasValue (Q : PatternBall σ P) (X : Fin 5 → Fin 4 → C) (g : Fin 5 → Arrow C)
    (r₀ r₁ : k) : Prop :=
  ∃ D : Q.ball.Picture C, (∀ i t j, (D.data i).obj (t, j) = X (Q.miss i t) j) ∧
    (∀ i t, Arrow.mk ((D.data i).coupon t) = g (Q.miss i t)) ∧ D.HasRatio hθ r₀ r₁

variable {hθ} {X : Fin 5 → Fin 4 → C} {g : Fin 5 → Arrow C} {r₀ r₁ : k}

/-- The values of the ball read backwards. -/
theorem PatternBall.HasValue.swap {Q : PatternBall σ P} (h : Q.HasValue hθ X g r₀ r₁) :
    Q.swap.HasValue hθ X g r₁ r₀ := by
  obtain ⟨D, hobj, hcoupon, hrel⟩ := h
  exact ⟨D.swap, fun i => hobj !i, fun i => hcoupon !i, Eq.symm hrel⟩

variable (hθ) {K : Set (ℝ × ℝ × ℝ)}

/-- **Five cells make a ball.** -/
def fiveBall (F : FiveCells K P) (σ : Bool) (hK : IsCompact K)
    (hreg : ∀ i, (F.system σ i).IsInnerRegular)
    (hgerm : ∀ a ∈ P, ∀ b ∉ P, ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, 0 ≤ w.2.2 →
      cellChart (F.cell a) (TetraSystem.inward (TetraSystem.place a b) w.1 w.2.1 w.2.2) =
        cellChart (F.cell b) (TetraSystem.inward (TetraSystem.place b a) w.1 w.2.1 w.2.2)) :
    PatternBall σ P where
  count := (P ×ˢ Pᶜ).card
  ball :=
    { space := K
      isCompact_space := hK
      system := F.system σ
      outer := FiveCells.outer
      outer_injective := FiveCells.outer_injective
      mate_eq_none_iff := F.mate_eq_none_iff σ
      cell_outer := F.cell_outer σ
      germ_outer := fun i i' m => by
        have key : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, 0 ≤ w.2.2 →
            cellChart (F.cell (missed P false (FiveCells.outer false m).1))
                (TetraSystem.inward (FiveCells.outer false m).2 w.1 w.2.1 w.2.2) =
              cellChart (F.cell (missed P true (FiveCells.outer true m).1))
                (TetraSystem.inward (FiveCells.outer true m).2 w.1 w.2.1 w.2.2) := by
          simp only [FiveCells.outer, missed_slot, Bool.not_false, Bool.not_true]
          exact hgerm _ (freeEnd_mem P false m) _ (freeEnd_not_mem P false m)
        cases i <;> cases i'
        exacts [Eventually.of_forall fun w _ => rfl, key,
          key.mono fun w h hw => (h hw).symm, Eventually.of_forall fun w _ => rfl]
      outgoing_outer := F.outgoing_outer σ
      isInnerRegular := hreg }
  miss i := (missed P i).toEmbedding
  cell_eq_iff i t t' y y' := F.cell_eq_iff i _ (missed_mem P i t) _ (missed_mem P i t') y y'
  point_eq_of_frontier i i' t t' y y' e hf := by
    cases i <;> cases i'
    · exact (F.cell_eq_iff false _ (missed_mem P false t) _ (missed_mem P false t') y y').1 e
    · exact F.point_eq_of_cell_eq _ (missed_mem P false t) _
        (Finset.mem_compl.1 (missed_mem P true t')) y y' e hf
    · refine (F.point_eq_of_cell_eq _ (missed_mem P false t') _
        (Finset.mem_compl.1 (missed_mem P true t)) y' y e.symm ?_).symm
      exact congrArg Subtype.val e ▸ hf
    · exact (F.cell_eq_iff true _ (missed_mem P true t) _ (missed_mem P true t') y y').1 e
  mem_frontier_iff i t y := by
    refine (F.mem_frontier_iff i _ (missed_mem P i t) y).trans
      (exists_congr fun l => and_congr_left' (not_congr ?_))
    show l ∈ sideSet P i ↔ l ∈ range (missed P i)
    rw [range_missed]
    rfl
  range_false := range_missed P false
  range_true := (range_missed P true).trans (Finset.coe_compl P)
  positive i t := rfl

variable {plan : PatternPlan} {spotOf : Fin 5 → Fin 5 → Bool × Fin 3} {ht : plan.IsTurning}
  {E : EndTurns} (hd : plan.IsDrawable P spotOf σ ht E)
  (ho : ∀ m, plan.places m ∈ P ↔ layerSide m = false)

/-- **The ball of a plan.** -/
abbrev planBall (σ : Bool)
    (hreg : ∀ i, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsInnerRegular) :
    PatternBall σ P :=
  fiveBall (squeezedCells plan.isTilt_tiltMap ho) σ isCompact_ballSpace hreg
    (germ_squeezedCells plan.isTilt_tiltMap ho)

/-- **The ball of a plan for the opposite sign.** -/
abbrev planBallMirror (σ : Bool)
    (hreg : ∀ i, ((squeezedCells plan.isTilt_tiltMap ho).mirror.system σ i).IsInnerRegular) :
    PatternBall σ P :=
  fiveBall (squeezedCells plan.isTilt_tiltMap ho).mirror σ
    (isCompact_ballSpace.image MoveBall.mirror.continuous) hreg
    ((squeezedCells plan.isTilt_tiltMap ho).mirror_germ (germ_squeezedCells plan.isTilt_tiltMap ho))

/-- The ends of the drawings of a plan, with the colours of the system `d`. -/
abbrev dataEnd (d : ((squeezedCells plan.isTilt_tiltMap ho).system σ false).DualData C)
    (top : Bool) : Boundary C :=
  hd.planBoundary (fun e => d.obj (FiveCells.outer false e)) (endDirection ho σ) top

section Drawings

variable {d : ∀ i, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).DualData C}
  (hobj : ∀ i i' m, (d i).obj (FiveCells.outer i m) = (d i').obj (FiveCells.outer i' m))
  (hord : plan.IsOrdered) (hclear : plan.IsClear)
  (hreg : ∀ i, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsInnerRegular)
include hobj hord hclear hreg

omit [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- **The two drawings of a pattern.** -/
theorem isDrawnBy_data (i : Bool) : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsDrawnBy
      ((bands ht).shape.turnedRead E) (plan.cuts P spotOf i) (d i)
      (dataEnd hd ho (d false) false) (dataEnd hd ho (d false) true) :=
  isDrawnBy hd ho (hreg i)
    (fun _ hk _ hk' _ _ hu _ hq e =>
      eq_of_read_square_eq ht ho hd.coreTilt hd.steep hord hclear hk hk' hu hq e)
    (fun e => hobj i false e) fun e => FiveCells.outgoing_outer _ σ i false e

/-- **The colours of a plan** from the values of its drawings. -/
theorem hasValue_plan (hX : ∀ i t j, (d i).obj (t, j) = X (missed P i t) j)
    (hg : ∀ i t, Arrow.mk ((d i).coupon t) = g (missed P i t))
    (hval : r₁ • (isDrawnBy_data hd ho hobj hord hclear hreg true).drawing.presentedVal hθ
        (hd.isCentred_planBoundary _ _ _) (hd.isCentred_planBoundary _ _ _) =
      r₀ • (isDrawnBy_data hd ho hobj hord hclear hreg false).drawing.presentedVal hθ
        (hd.isCentred_planBoundary _ _ _) (hd.isCentred_planBoundary _ _ _)) :
    (planBall ho σ hreg).HasValue hθ X g r₀ r₁ := by
  have htail := fun i => freeTail_system hd ho d hobj false i
  obtain ⟨hstr, hcou⟩ := (isDrawnBy_data hd ho hobj hord hclear hreg
    false).freeTail_notMem_squash (isColumnedBy hd ho)
      (fun c _ hu => spaceChart_leg_mem_core hd ho (i := false) c hu)
      ((bands ht).shape.turnedRead_turnedChart E)
  exact ⟨{
    data := d
    obj_outer := hobj
    bottom := _
    top := _
    isCentred_bottom := hd.isCentred_planBoundary _ _ _
    isCentred_top := hd.isCentred_planBoundary _ _ _
    drawing := fun i => (isDrawnBy_data hd ho hobj hord hclear hreg i).drawing
    drawing_upright := fun i x q _ =>
      (isDrawnBy_data hd ho hobj hord hclear hreg i).drawing_upright x q
    chart := planChart ht E
    domain := planDomain ht E
    isSpaceChart := isSpaceChart_planChart ht E
    column_subset := column_subset_planDomain ht E
    mapsTo_chart := mapsTo_planChart ht E
    rest := _
    rest_strands := hstr
    rest_coupons := hcou
    figure_eq := fun i => by
      rw [htail i]
      exact TetraSystem.IsDrawnBy.image_spaceFigure_squash _ (isColumnedBy hd ho)
        (fun c _ hu => spaceChart_leg_mem_core hd ho (i := i) c hu)
        ((bands ht).shape.contDiff_turnedChart E) ((bands ht).shape.turnedChart_turnedRead E)
        fun t _ hq => turnedChart_readSquare_mem_core hd ho (i := i) t hq }, hX, hg, hval⟩

end Drawings

section Mirror

variable (d : ∀ i, ((squeezedCells plan.isTilt_tiltMap ho).mirror.system (!σ) i).DualData C)

/-- The colours of a mirrored system without coupons, on the original one. -/
def withoutCoupons (i : Bool) : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).DualData C :=
  ⟨(d i).obj, (d i).obj_mate, fun _ => 0⟩

variable {d} (hobj : ∀ i i' m, (d i).obj (FiveCells.outer i m) = (d i').obj (FiveCells.outer i' m))
  (hord : plan.IsOrdered) (hclear : plan.IsClear)
  (hreg : ∀ i, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsInnerRegular)
  (hreg' : ∀ i, ((squeezedCells plan.isTilt_tiltMap ho).mirror.system (!σ) i).IsInnerRegular)
include hobj hord hclear hreg hreg'

omit [RightRigidCategory C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- **The two mirrored drawings of a pattern**, from the top to the bottom. -/
theorem isDrawnBy_data_mirror (i : Bool) :
    ((squeezedCells plan.isTilt_tiltMap ho).mirror.system (!σ) i).IsDrawnBy
      (turnedReadMirror ht E) (plan.cuts P spotOf i) (d i)
      (dataEnd hd ho (withoutCoupons ho d false) true)
      (dataEnd hd ho (withoutCoupons ho d false) false) :=
  (squeezedCells plan.isTilt_tiltMap ho).isDrawnBy_mirror σ i
    (isDrawnBy_data (d := withoutCoupons ho d) hd ho hobj hord hclear hreg i) (hreg' i) _
    fun _ => rfl

/-- **The colours of a plan for the opposite sign** from the values of its drawings. -/
theorem hasValue_plan_mirror (hX : ∀ i t j, (d i).obj (t, j) = X (missed P i t) j)
    (hg : ∀ i t, Arrow.mk ((d i).coupon t) = g (missed P i t))
    (hval : r₁ • (isDrawnBy_data_mirror hd ho hobj hord hclear hreg hreg' true).drawing.presentedVal
        hθ (hd.isCentred_planBoundary _ _ _) (hd.isCentred_planBoundary _ _ _) =
      r₀ • (isDrawnBy_data_mirror hd ho hobj hord hclear hreg hreg' false).drawing.presentedVal
        hθ (hd.isCentred_planBoundary _ _ _) (hd.isCentred_planBoundary _ _ _)) :
    (planBallMirror ho (!σ) hreg').HasValue hθ X g r₀ r₁ := by
  let F := squeezedCells plan.isTilt_tiltMap ho
  have hdrawn := isDrawnBy_data (d := withoutCoupons ho d) hd ho hobj hord hclear hreg
  have hcol : ∀ i, (F.mirror.system (!σ) i).IsColumnedBy (turnedReadMirror ht E)
      (plan.cuts P spotOf i) (plan.fars P spotOf i) := fun i =>
    F.isColumnedBy_mirror σ i (hreg i) (hdrawn i).positive_map
      (fun x hx => ((hdrawn i).cut_mem x hx).1.le) (isColumnedBy hd ho)
  have htail : ∀ i, (d false).freeTail (plan.fars P spotOf false) =
      (d i).freeTail (plan.fars P spotOf i) := fun i => by
    refine Prod.ext ?_ rfl
    exact (F.freeTail_mirror σ false (withoutCoupons ho d false) _ fun _ => rfl).trans
      ((congrArg _ (congrArg Prod.fst (freeTail_system hd ho (withoutCoupons ho d) hobj
        false i))).trans
      (F.freeTail_mirror σ i (withoutCoupons ho d i) _ fun _ => rfl).symm)
  obtain ⟨hstr, hcou⟩ := (isDrawnBy_data_mirror hd ho hobj hord hclear hreg hreg'
    false).freeTail_notMem_squash (hcol false)
      (fun c _ hu => spaceChart_mirror_leg_mem_core hd ho (i := false) c hu)
      (turnedReadMirror_turnedChartMirror ht E)
  exact ⟨{
    data := d
    obj_outer := hobj
    bottom := _
    top := _
    isCentred_bottom := hd.isCentred_planBoundary _ _ _
    isCentred_top := hd.isCentred_planBoundary _ _ _
    drawing := fun i => (isDrawnBy_data_mirror hd ho hobj hord hclear hreg hreg' i).drawing
    drawing_upright := fun i x q _ =>
      (isDrawnBy_data_mirror hd ho hobj hord hclear hreg hreg' i).drawing_upright x q
    chart := planChartMirror ht E
    domain := upsideDown ⁻¹' planDomain ht E
    isSpaceChart := planChartMirror_eq ht E ▸ isSpaceChart_mirror (isSpaceChart_planChart ht E)
    column_subset := fun _ hq => column_subset_planDomain ht E (upsideDown_mem_column.2 hq)
    mapsTo_chart := mapsTo_planChartMirror ht E
    rest := _
    rest_strands := hstr
    rest_coupons := hcou
    figure_eq := fun i => by
      rw [htail i]
      exact TetraSystem.IsDrawnBy.image_spaceFigure_squash _ (hcol i)
        (fun c _ hu => spaceChart_mirror_leg_mem_core hd ho (i := i) c hu)
        (contDiff_turnedChartMirror ht E) (turnedChartMirror_turnedReadMirror ht E)
        fun t _ hq => turnedChartMirror_readSquare_mem_core hd ho (i := i) t hq }, hX, hg, hval⟩

end Mirror

end FurtherTheorems.GeneralisedOrbifolds

end
