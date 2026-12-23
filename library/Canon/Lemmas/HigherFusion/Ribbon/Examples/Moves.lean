import Canon.Lemmas.HigherFusion.Ribbon.Examples.FlatValues
import Canon.Lemmas.HigherFusion.Ribbon.Examples.PlanePaths
import Canon.Lemmas.Bordism.Higher.Calculus
import Canon.Lemmas.Bordism.Higher.IntSimplex

/-!
# Moves between cells with one gap

Between cells with one gap in each of the first two directions and one interval in the last there
are diagonal affine pictures: a window in the gap of the source is stretched onto the gap of the
target and the heights are mapped onto a part of those of the target, possibly one height.  These
data form convex sets, so a natural family of labellings gives a picture the same element after
every move.

## Main definitions and results

* `HigherFusion.Shape`: the intervals of a cell with one gap.
* `HigherFusion.Move`: the diagonal affine data.
* `HigherFusion.GroupExample.IsNatural.moveValue_eq`: moves do not change the element.
-/

open Set Filter Topology CategoryTheory HigherBord
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

/-- The intervals, over a simplex of parameters, of a cell with one gap in each of the first two
directions and one interval in the last. -/
abbrev Shape (l : ℕ) : Type :=
  {I : ∀ i, IntSimplex (squareLen i) l // ∀ i, ∀ j j', j < j' → ∀ s, (I i).b j s < (I i).a j' s}

namespace Shape

variable {l : ℕ} (C : Shape l)

/-- The cell of a shape. -/
abbrev cell : Cell := ⟨l, squareLen, C⟩

/-- The lower ends of the gaps. -/
def gapLo (i : Fin 2) (s : ExtSimplex l) : ℝ := (C.1 i.castSucc).b 0 s

/-- The upper ends of the gaps. -/
def gapHi (i : Fin 2) (s : ExtSimplex l) : ℝ := (C.1 i.castSucc).a (Fin.last _) s

/-- The lower end of the interval of heights. -/
def bottom (s : ExtSimplex l) : ℝ := (C.1 2).a 0 s

/-- The upper end of the interval of heights. -/
def top (s : ExtSimplex l) : ℝ := (C.1 2).b (Fin.last _) s

/-- The gaps are not empty. -/
theorem gapLo_lt_gapHi (i : Fin 2) (s : ExtSimplex l) : C.gapLo i s < C.gapHi i s := by
  refine C.2 _ _ _ ?_ s
  fin_cases i <;> exact Nat.zero_lt_one

/-- The interval of heights is not degenerate. -/
theorem bottom_lt_top (s : ExtSimplex l) : C.bottom s < C.top s :=
  (C.1 2).lt 0 s

/-- The intervals restricted along an operator on the parameters. -/
def restrict {m : ℕ} (α : Fin (m + 1) →o Fin (l + 1)) : Shape m :=
  ⟨fun i => (C.1 i).spatial α, fun i _ _ h s => C.2 i _ _ h (ExtSimplex.map α s)⟩

/-- The operator of a restriction. -/
def restrictOperator {m : ℕ} (α : Fin (m + 1) →o Fin (l + 1)) :
    CellOperator (C.restrict α).cell C.cell :=
  ⟨(α, fun _ => OrderHom.id), fun _ _ _ => ⟨le_rfl, le_rfl⟩⟩

/-- The strand region of a cell with one gap: the points over the gaps and in the heights. -/
theorem mem_tubeSpace {x : SpacePoint l} :
    x ∈ C.cell.tubeSpace ↔ (∀ i : Fin 2, x.1 i.castSucc ∈ Ioo (C.gapLo i x.2) (C.gapHi i x.2)) ∧
      x.1 2 ∈ Ioo (C.bottom x.2) (C.top x.2) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, h.1 2⟩
    have hbox := h.1 i.castSucc
    have hns : ¬ C.cell.InSlab i.castSucc x := by
      fin_cases i
      · exact h.2.1
      · exact h.2.2
    exact ⟨lt_of_not_ge fun hle => hns ⟨0, hbox.1.le, hle⟩,
      lt_of_not_ge fun hle => hns ⟨Fin.last _, hle, hbox.2.le⟩⟩
  · rintro ⟨hg, hz⟩
    have hns : ∀ i : Fin 2, ¬ C.cell.InSlab i.castSucc x := by
      rintro i ⟨j, h1, h2⟩
      have hj : j = 0 ∨ j = Fin.last _ := by
        fin_cases i <;>
        · rcases (show (j : ℕ) = 0 ∨ (j : ℕ) = 1 by
            have : (j : ℕ) < 1 + 1 := j.2
            omega) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
      rcases hj with rfl | rfl
      · exact absurd h2 (not_le.2 (hg i).1)
      · exact absurd h1 (not_le.2 (hg i).2)
    refine ⟨fun i => ?_, hns 0, hns 1⟩
    induction i using Fin.lastCases with
    | last => exact hz
    | cast i => exact ⟨((C.1 _).lt 0 _).trans (hg i).1, (hg i).2.trans ((C.1 _).lt _ _)⟩

/-- Over the heights every point lies over the interval. -/
theorem inSlab {x : SpacePoint l} (h : x.1 2 ∈ Icc (C.bottom x.2) (C.top x.2)) :
    C.cell.InSlab 2 x :=
  ⟨0, h⟩

end Shape

/-- A smooth function of the parameters is one of the vectors retracted to the simplex. -/
theorem contDiff_retract_of_isSmooth {l : ℕ} {g : ExtSimplex l → ℝ} (h : ExtSimplex.IsSmooth g) :
    ContDiff ℝ ∞ fun v : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) => g (retractToSimplex v.2) := by
  obtain ⟨G, hG, hg⟩ := h
  simp only [← hg]
  exact hG.comp ((contDiff_retractToSimplex l).comp contDiff_snd)

/-- The data of a diagonal affine picture of a cell with one gap in another. -/
@[ext]
structure Move {l : ℕ} (J : Shape l) (C : Shape 0) where
  /-- The lower ends of the window. -/
  lo : Fin 2 → ExtSimplex l → ℝ
  /-- The upper ends of the window. -/
  hi : Fin 2 → ExtSimplex l → ℝ
  /-- The image of the lowest height. -/
  low : ExtSimplex l → ℝ
  /-- The image of the highest height. -/
  high : ExtSimplex l → ℝ
  smooth_lo : ∀ i, ExtSimplex.IsSmooth (lo i)
  smooth_hi : ∀ i, ExtSimplex.IsSmooth (hi i)
  smooth_low : ExtSimplex.IsSmooth low
  smooth_high : ExtSimplex.IsSmooth high
  gapLo_le : ∀ i s, J.gapLo i s ≤ lo i s
  lo_lt_hi : ∀ i s, lo i s < hi i s
  le_gapHi : ∀ i s, hi i s ≤ J.gapHi i s
  bottom_le : ∀ s, C.bottom (ExtSimplex.vertex 0) ≤ low s
  low_le_high : ∀ s, low s ≤ high s
  high_le : ∀ s, high s ≤ C.top (ExtSimplex.vertex 0)
  bottom_lt_high : ∀ s, C.bottom (ExtSimplex.vertex 0) < high s
  low_lt_top : ∀ s, low s < C.top (ExtSimplex.vertex 0)

namespace Move

variable {l : ℕ} {J : Shape l} {C : Shape 0} (M : Move J C)

/-- The factors in the horizontal directions. -/
def scale (i : Fin 2) (s : ExtSimplex l) : ℝ :=
  (C.gapHi i (ExtSimplex.vertex 0) - C.gapLo i (ExtSimplex.vertex 0)) / (M.hi i s - M.lo i s)

/-- The factor of the heights. -/
def heightScale (s : ExtSimplex l) : ℝ := (M.high s - M.low s) / (J.top s - J.bottom s)

/-- The affine map. -/
def affine (x : SpacePoint l) : Fin 3 → ℝ :=
  Fin.snoc
    (fun i => C.gapLo i (ExtSimplex.vertex 0) + (x.1 i.castSucc - M.lo i x.2) * M.scale i x.2)
    (M.low x.2 + (x.1 2 - J.bottom x.2) * M.heightScale x.2)

/-- The points over the window. -/
def window : Set (SpacePoint l) :=
  {x | (∀ i : Fin 2, x.1 i.castSucc ∈ Ioo (M.lo i x.2) (M.hi i x.2)) ∧
    x.1 2 ∈ Ioo (J.bottom x.2) (J.top x.2)}

/-- The paths of frames of a move. -/
def frameAt (s : ExtSimplex l) (t : unitInterval) : Matrix (Fin 3) (Fin 3) ℝ :=
  blockMatrix (Matrix.diagonal fun i => (1 - (t : ℝ)) * M.scale i s + t)
    ((1 - (t : ℝ)) * M.heightScale s + t)

/-- The horizontal factors are positive. -/
theorem scale_pos (i : Fin 2) (s : ExtSimplex l) : 0 < M.scale i s :=
  div_pos (sub_pos.2 (C.gapLo_lt_gapHi i _)) (sub_pos.2 (M.lo_lt_hi i s))

/-- The vertical factor is not negative. -/
theorem heightScale_nonneg (s : ExtSimplex l) : 0 ≤ M.heightScale s :=
  div_nonneg (sub_nonneg.2 (M.low_le_high s)) (sub_pos.2 (J.bottom_lt_top s)).le

/-- The affine map is smooth. -/
theorem contDiff_affine :
    ContDiff ℝ ∞ fun v : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) => M.affine (spaceRetract v) := by
  refine contDiff_pi.2 fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    simp only [affine, Fin.snoc_last, heightScale, spaceRetract]
    exact (contDiff_retract_of_isSmooth M.smooth_low).add
      ((((contDiff_apply ℝ ℝ (2 : Fin 3)).comp contDiff_fst).sub
        (contDiff_retract_of_isSmooth ((J.1 2).smooth_a 0))).mul
      (((contDiff_retract_of_isSmooth M.smooth_high).sub
          (contDiff_retract_of_isSmooth M.smooth_low)).div
        ((contDiff_retract_of_isSmooth ((J.1 2).smooth_b _)).sub
          (contDiff_retract_of_isSmooth ((J.1 2).smooth_a 0)))
        fun v => (sub_pos.2 (J.bottom_lt_top _)).ne'))
  | cast i =>
    simp only [affine, Fin.snoc_castSucc, scale, spaceRetract]
    exact contDiff_const.add
      ((((contDiff_apply ℝ ℝ i.castSucc).comp contDiff_fst).sub
        (contDiff_retract_of_isSmooth (M.smooth_lo i))).mul
      (contDiff_const.div ((contDiff_retract_of_isSmooth (M.smooth_hi i)).sub
          (contDiff_retract_of_isSmooth (M.smooth_lo i)))
        fun v => (sub_pos.2 (M.lo_lt_hi i _)).ne'))

/-- The affine map is continuous. -/
theorem continuous_affine : Continuous M.affine :=
  (M.contDiff_affine.continuous.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).congr fun x => by
      simp only [Function.comp_apply, spaceRetract, retractToSimplex_val]

/-- The points over the window go to the strand region of the target. -/
theorem affine_mem {x : SpacePoint l} (hx : x ∈ M.window) :
    ((M.affine x, ExtSimplex.vertex 0) : SpacePoint 0) ∈ C.cell.tubeSpace := by
  refine (Shape.mem_tubeSpace C).2 ⟨fun i => ?_, ?_⟩
  · simp only [affine, Fin.snoc_castSucc]
    have h1 := mul_pos (sub_pos.2 (hx.1 i).1) (M.scale_pos i x.2)
    have h2 : (M.hi i x.2 - M.lo i x.2) * M.scale i x.2 =
        C.gapHi i (ExtSimplex.vertex 0) - C.gapLo i (ExtSimplex.vertex 0) :=
      mul_div_cancel₀ _ (sub_pos.2 (M.lo_lt_hi i x.2)).ne'
    have h3 := mul_lt_mul_of_pos_right (sub_lt_sub_right (hx.1 i).2 (M.lo i x.2))
      (M.scale_pos i x.2)
    exact ⟨by linarith, by linarith⟩
  · change M.affine x (Fin.last 2) ∈ _
    simp only [affine, Fin.snoc_last]
    have hT := sub_pos.2 (J.bottom_lt_top x.2)
    have h2 : (J.top x.2 - J.bottom x.2) * M.heightScale x.2 = M.high x.2 - M.low x.2 :=
      mul_div_cancel₀ _ hT.ne'
    have hθ := sub_pos.2 hx.2.1
    rcases (M.low_le_high x.2).eq_or_lt with h | h
    · have : M.heightScale x.2 = 0 := by simp [heightScale, h]
      rw [this, mul_zero, add_zero]
      exact ⟨h ▸ M.bottom_lt_high x.2, M.low_lt_top x.2⟩
    · have hσ : 0 < M.heightScale x.2 := div_pos (sub_pos.2 h) hT
      have h3 := mul_lt_mul_of_pos_right (sub_lt_sub_right hx.2.2 (J.bottom x.2)) hσ
      exact ⟨by nlinarith [M.bottom_le x.2, mul_pos hθ hσ], by linarith [M.high_le x.2]⟩

/-- Only points over the window go to the gaps of the target. -/
theorem mem_window {x : SpacePoint l} (hz : x.1 2 ∈ Ioo (J.bottom x.2) (J.top x.2))
    (h : ((M.affine x, ExtSimplex.vertex 0) : SpacePoint 0) ∈ C.cell.tubeSpace) :
    x ∈ M.window := by
  refine ⟨fun i => ?_, hz⟩
  have h' := ((Shape.mem_tubeSpace C).1 h).1 i
  simp only [affine, Fin.snoc_castSucc, mem_Ioo] at h'
  have h2 : (M.hi i x.2 - M.lo i x.2) * M.scale i x.2 =
      C.gapHi i (ExtSimplex.vertex 0) - C.gapLo i (ExtSimplex.vertex 0) :=
    mul_div_cancel₀ _ (sub_pos.2 (M.lo_lt_hi i x.2)).ne'
  constructor
  · by_contra hc
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hc)) (M.scale_pos i x.2).le]
  · by_contra hc
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hc)) (M.scale_pos i x.2).le]

/-- The set of points over the window is open. -/
theorem isOpen_window : IsOpen M.window := by
  simp only [window, ofPred_and, ofPred_forall]
  refine (isOpen_iInter_of_finite fun i => ?_).inter ?_
  · exact (isOpen_lt ((Cell.continuous_of_isSmooth (M.smooth_lo i)).comp continuous_snd)
      ((continuous_apply i.castSucc).comp continuous_fst)).inter
      (isOpen_lt ((continuous_apply i.castSucc).comp continuous_fst)
        ((Cell.continuous_of_isSmooth (M.smooth_hi i)).comp continuous_snd))
  · exact (isOpen_lt ((Cell.continuous_of_isSmooth ((J.1 2).smooth_a 0)).comp continuous_snd)
      ((continuous_apply (2 : Fin 3)).comp continuous_fst)).inter
      (isOpen_lt ((continuous_apply (2 : Fin 3)).comp continuous_fst)
        ((Cell.continuous_of_isSmooth ((J.1 2).smooth_b _)).comp continuous_snd))

/-- The derivative of a move is its diagonal matrix. -/
theorem spaceJacobian_indicator {x : SpacePoint l} (hx : x ∈ M.window) :
    spaceJacobian (M.window.indicator M.affine) x =
      blockMatrix (Matrix.diagonal fun i => M.scale i x.2) (M.heightScale x.2) := by
  let D := LinearMap.toContinuousLinearMap (Matrix.toLin'
    (blockMatrix (Matrix.diagonal fun i => M.scale i x.2) (M.heightScale x.2)))
  have he : (fun y => M.window.indicator M.affine (y, x.2)) =ᶠ[𝓝 x.1]
      fun y => D y + M.affine (0, x.2) :=
    eventually_of_mem ((M.isOpen_window.preimage
      (continuous_id.prodMk continuous_const)).mem_nhds hx) fun y hy => by
        refine (indicator_of_mem (s := M.window) hy _).trans (funext fun i => ?_)
        simp only [D, Pi.add_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
          blockMatrix_mulVec]
        induction i using Fin.lastCases with
        | last => simp [affine, -Fin.reduceLast]; ring
        | cast i => simp [affine, Matrix.mulVec_diagonal, -Fin.reduceLast]; ring
  rw [spaceJacobian, he.fderiv_eq, (D.hasFDerivAt.add_const _).fderiv]
  exact LinearMap.toMatrix'_toLin' _

/-- A move is a tube. -/
theorem isTubeMap :
    IsTubeMap J.cell C.cell (OrderHom.const _ 0) M.window (M.window.indicator M.affine) := by
  have hev : ∀ x ∈ M.window, M.window.indicator M.affine x = M.affine x := fun x hx =>
    indicator_of_mem hx _
  have hp : ∀ s : ExtSimplex l,
      ExtSimplex.map (OrderHom.const (Fin (l + 1)) (0 : Fin 1)) s = ExtSimplex.vertex 0 :=
    map_const_eq_vertex 0
  have hsub : ∀ (x : SpacePoint l) (w : Fin 3 → ℝ), ∃ v : Fin 3 → ℝ, v 2 = 0 ∧
      (blockMatrix (Matrix.diagonal fun i => M.scale i x.2) (M.heightScale x.2) *ᵥ v) 0 = w 0 ∧
      (blockMatrix (Matrix.diagonal fun i => M.scale i x.2) (M.heightScale x.2) *ᵥ v) 1 = w 1 :=
    fun x w => ⟨![w 0 / M.scale 0 x.2, w 1 / M.scale 1 x.2, 0], rfl,
      by simp [blockMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        mul_div_cancel₀ _ (M.scale_pos 0 x.2).ne'],
      by simp [blockMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        mul_div_cancel₀ _ (M.scale_pos 1 x.2).ne']⟩
  have hslab : ∀ x ∈ M.window, C.cell.InSlab 2
      (M.window.indicator M.affine x,
        ExtSimplex.map (OrderHom.const (Fin (l + 1)) (0 : Fin 1)) x.2) := fun x hx => by
    rw [hev x hx, hp]
    have h := ((Shape.mem_tubeSpace C).1 (M.affine_mem hx)).2
    exact C.inSlab ⟨h.1.le, h.2.le⟩
  dsimp only [IsTubeMap]
  refine ⟨M.isOpen_window, fun x hx => (Shape.mem_tubeSpace J).2 ⟨fun i =>
      ⟨(M.gapLo_le i _).trans_lt (hx.1 i).1, (hx.1 i).2.trans_le (M.le_gapHi i _)⟩, hx.2⟩,
    fun x hx => indicator_of_notMem hx _, fun x hx => ?_, ?_, fun x hx w => ?_, fun x hx => ?_,
    fun x hx h0 => ⟨hslab x hx, fun v => ?_⟩, fun x hx _ =>
      ⟨hslab x hx, fun v hv => ?_, fun w => ?_⟩,
    fun L hL hLc => ?_, fun L hL hLc W hW hWc => ?_⟩
  · rw [hev x hx, hp]
    exact M.affine_mem hx
  · exact M.contDiff_affine.contDiffOn.congr fun v hv => hev _ hv
  · rw [M.spaceJacobian_indicator hx]
    obtain ⟨v, -, hv⟩ := hsub x w
    exact ⟨v, hv⟩
  · rw [M.spaceJacobian_indicator hx, det_blockMatrix, Matrix.det_diagonal]
    exact mul_nonneg (Finset.prod_nonneg fun i _ => (M.scale_pos i x.2).le)
      (M.heightScale_nonneg x.2)
  · rw [M.spaceJacobian_indicator hx, det_blockMatrix, Matrix.det_diagonal, mul_eq_zero,
      or_iff_right (Finset.prod_pos fun i _ => M.scale_pos i x.2).ne'] at h0
    rw [M.spaceJacobian_indicator hx, blockMatrix_mulVec, h0, zero_mul]
    exact Fin.snoc_last (α := fun _ : Fin 3 => ℝ) _ _
  · rw [M.spaceJacobian_indicator hx, blockMatrix_mulVec, hv, mul_zero]
    exact Fin.snoc_last (α := fun _ : Fin 3 => ℝ) _ _
  · rw [M.spaceJacobian_indicator hx]
    exact hsub x w
  · let clamp : Fin 3 → Set ℝ := Fin.lastCases ((fun y : SpacePoint l => M.affine y 2) '' L)
      fun i => Icc (C.gapLo i (ExtSimplex.vertex 0)) (C.gapHi i (ExtSimplex.vertex 0))
    refine ⟨(fun c => ((c, ExtSimplex.vertex 0) : SpacePoint 0)) '' pi univ clamp, ?_, ?_,
      fun x hx hxL => ?_⟩
    · rintro _ ⟨c, hc, rfl⟩ i
      have := hc i (mem_univ i)
      induction i using Fin.lastCases with
      | last =>
        simp only [clamp, Fin.lastCases_last] at this
        obtain ⟨y, hy, hyc⟩ := this
        have hz : y.1 2 ∈ Ioo (J.bottom y.2) (J.top y.2) := hL hy 2
        let y' : SpacePoint l :=
          (Fin.snoc (fun j : Fin 2 => (M.lo j y.2 + M.hi j y.2) / 2) (y.1 2), y.2)
        have he : y'.1 2 = y.1 2 := by simp [y', Fin.snoc]
        have hy' : y' ∈ M.window := ⟨fun i => by
          simp only [y', Fin.snoc_castSucc, mem_Ioo]
          constructor <;> linarith [M.lo_lt_hi i y.2], by rw [he]; exact hz⟩
        have hm := ((Shape.mem_tubeSpace C).1 (M.affine_mem hy')).2
        have hc2 : M.affine y' (Fin.last 2) = c (Fin.last 2) := by
          refine Eq.trans ?_ hyc
          simp only [affine, Fin.snoc_last, he]
          exact (Fin.snoc_last (α := fun _ : Fin 3 => ℝ) _ _).symm
        change C.bottom _ < c (Fin.last 2) ∧ c (Fin.last 2) < C.top _
        rw [← hc2]
        exact hm
      | cast i =>
        simp only [clamp, Fin.lastCases_castSucc] at this
        exact ⟨((C.1 _).lt 0 _).trans_le this.1, this.2.trans_lt ((C.1 _).lt _ _)⟩
    · refine (isCompact_univ_pi fun i => ?_).image (continuous_id.prodMk continuous_const)
      induction i using Fin.lastCases with
      | last =>
        simp only [clamp, Fin.lastCases_last]
        exact hLc.image ((continuous_apply (2 : Fin 3)).comp M.continuous_affine)
      | cast i =>
        simp only [clamp, Fin.lastCases_castSucc]
        exact isCompact_Icc
    · refine ⟨_, fun i _ => ?_, Prod.ext (hev x hx).symm (hp x.2).symm⟩
      induction i using Fin.lastCases with
      | last =>
        simp only [clamp, Fin.lastCases_last]
        exact ⟨x, hxL, rfl⟩
      | cast i =>
        simp only [clamp, Fin.lastCases_castSucc]
        exact Ioo_subset_Icc_self (((Shape.mem_tubeSpace C).1 (M.affine_mem hx)).1 i)
  · convert hLc.inter_right (hWc.isClosed.preimage (f := fun x : SpacePoint l =>
      ((M.affine x, ExtSimplex.vertex 0) : SpacePoint 0))
        (M.continuous_affine.prodMk continuous_const)) using 1
    ext x
    constructor
    · rintro ⟨hx, hxL, hxW⟩
      rw [hev x hx, hp] at hxW
      exact ⟨hxL, hxW⟩
    · rintro ⟨hxL, hxW⟩
      have hx := M.mem_window (hL hxL 2) (hW hxW)
      exact ⟨hx, hxL, by rw [hev x hx, hp]; exact hxW⟩

/-- The framed picture of a move. -/
def picture : FramedPictureCell.mk J.cell ⟶ FramedPictureCell.mk C.cell :=
  ⟨⟨(⟨(OrderHom.const _ 0, M.window, M.window.indicator M.affine), M.isTubeMap⟩, 1,
      M.window.indicator fun x t => M.frameAt x.2 t), by
    have hc : ∀ i, Continuous (M.scale i) := fun i =>
      continuous_const.div ((Cell.continuous_of_isSmooth (M.smooth_hi i)).sub
        (Cell.continuous_of_isSmooth (M.smooth_lo i))) fun s => (sub_pos.2 (M.lo_lt_hi i s)).ne'
    have hσ : Continuous M.heightScale :=
      ((Cell.continuous_of_isSmooth M.smooth_high).sub
        (Cell.continuous_of_isSmooth M.smooth_low)).div
        ((Cell.continuous_of_isSmooth ((J.1 2).smooth_b _)).sub
          (Cell.continuous_of_isSmooth ((J.1 2).smooth_a 0)))
        fun s => (sub_pos.2 (J.bottom_lt_top s)).ne'
    dsimp only [IsFraming]
    refine ⟨fun x hx t => ?_, ?_, fun x hx => ?_, fun x hx t ht => ?_, fun x hx => ?_⟩
    · rw [indicator_of_notMem hx]
      rfl
    · refine ContinuousOn.congr (f := fun p : SpacePoint l × unitInterval =>
        M.frameAt p.1.2 p.2) (Continuous.continuousOn ?_) fun p hp =>
          congrFun (indicator_of_mem hp.1 _) p.2
      simp only [frameAt]
      exact continuous_blockMatrix (Continuous.matrix_diagonal (continuous_pi fun i => by fun_prop))
        (by fun_prop)
    · rw [indicator_of_mem hx]
      refine Eq.trans ?_ (M.spaceJacobian_indicator hx).symm
      simp [frameAt]
    · rw [indicator_of_mem hx, frameAt, det_blockMatrix, Matrix.det_diagonal]
      have ht' : (0 : ℝ) < t := ht
      refine mul_pos (Finset.prod_pos fun i _ => ?_) ?_
      · nlinarith [M.scale_pos i x.2, t.2.2]
      · nlinarith [M.heightScale_nonneg x.2, t.2.2]
    · rw [indicator_of_mem hx, frameAt]
      simp only [Set.Icc.coe_one, sub_self, zero_mul, zero_add, Matrix.diagonal_one]
      exact blockMatrix_one.trans rfl⟩, rfl⟩

/-- The map of a move on its window. -/
theorem picture_ψ {x : SpacePoint l} (hx : x ∈ M.window) :
    M.picture.1.tube.ψ x = M.affine x :=
  indicator_of_mem (s := M.window) hx M.affine

/-- The frames of a move on its window. -/
theorem picture_frame {x : SpacePoint l} (hx : x ∈ M.window) (t : unitInterval) :
    M.picture.1.frame x t = M.frameAt x.2 t :=
  congrFun (indicator_of_mem (s := M.window) hx
    fun (y : SpacePoint l) u => M.frameAt y.2 u) t

/-- A move restricted along an operator on the parameters. -/
def restrict {m : ℕ} (α : Fin (m + 1) →o Fin (l + 1)) : Move (J.restrict α) C where
  lo i s := M.lo i (ExtSimplex.map α s)
  hi i s := M.hi i (ExtSimplex.map α s)
  low s := M.low (ExtSimplex.map α s)
  high s := M.high (ExtSimplex.map α s)
  smooth_lo i := (M.smooth_lo i).comp_map _
  smooth_hi i := (M.smooth_hi i).comp_map _
  smooth_low := M.smooth_low.comp_map _
  smooth_high := M.smooth_high.comp_map _
  gapLo_le i _ := M.gapLo_le i _
  lo_lt_hi i _ := M.lo_lt_hi i _
  le_gapHi i _ := M.le_gapHi i _
  bottom_le _ := M.bottom_le _
  low_le_high _ := M.low_le_high _
  high_le _ := M.high_le _
  bottom_lt_high _ := M.bottom_lt_high _
  low_lt_top _ := M.low_lt_top _

/-- The operator of a restriction, followed by a move, is the restricted move. -/
theorem restrictOperator_comp {m : ℕ} (α : Fin (m + 1) →o Fin (l + 1)) :
    BoxCell.toFramed.map (J.restrictOperator α) ≫ M.picture = (M.restrict α).picture := by
  set e := J.restrictOperator α
  have hmap : ∀ x : SpacePoint m, x ∈ (CellOperator.tube e).U →
      (CellOperator.tube e).toTarget x = (x.1, ExtSimplex.map α x.2) := fun x hx =>
    Prod.ext (indicator_of_mem (f := Prod.fst) hx) rfl
  have hU : (BoxCell.toFramed.map e ≫ M.picture).1.tube.U = (M.restrict α).picture.1.tube.U := by
    ext x
    change (x ∈ (CellOperator.tube e).U ∧ (CellOperator.tube e).toTarget x ∈ M.window) ↔
      x ∈ (M.restrict α).window
    constructor
    · rintro ⟨hx, hT⟩
      rw [hmap x hx] at hT
      exact hT
    · intro hx
      have hm : ((x.1, ExtSimplex.map α x.2) : SpacePoint l) ∈ J.cell.tubeSpace :=
        (Shape.mem_tubeSpace J).2 ⟨fun i =>
          ⟨(M.gapLo_le i _).trans_lt (hx.1 i).1, (hx.1 i).2.trans_le (M.le_gapHi i _)⟩, hx.2⟩
      have hx' : x ∈ (CellOperator.tube e).U := ⟨hm.1, hm⟩
      exact ⟨hx', by rw [hmap x hx']; exact hx⟩
  refine FramedPictureCell.hom_ext_of_eqOn (OrderHom.ext _ _ rfl) hU (fun x hx => ?_)
    fun x hx t => ?_
  · obtain ⟨h1, h2⟩ := (show x ∈ TubeMap.compSet _ _ from hU.ge hx)
    refine ((TubeMap.compMap_of_mem _ _ ⟨h1, h2⟩).trans (M.picture_ψ h2)).trans
      (Eq.trans ?_ ((M.restrict α).picture_ψ hx).symm)
    exact congrArg M.affine (hmap x h1)
  · obtain ⟨h1, h2⟩ := (show x ∈ TubeMap.compSet _ _ from hU.ge hx)
    refine (Picture.compFrame_of_mem _ _ ⟨h1, h2⟩ t).trans ?_
    refine (congrArg₂ (· * ·) (M.picture_frame h2 t)
      (congrFun (indicator_of_mem (s := (CellOperator.tube e).U) h1
        (1 : SpacePoint m → unitInterval → Matrix (Fin 3) (Fin 3) ℝ)) t)).trans ?_
    refine (mul_one _).trans (Eq.trans ?_ ((M.restrict α).picture_frame hx t).symm)
    change M.frameAt (ExtSimplex.map α x.2) t = _
    simp only [frameAt, scale, heightScale, restrict, Shape.restrict, Shape.top, Shape.bottom,
      IntSimplex.spatial_a, IntSimplex.spatial_b]

/-- The inclusion as a move, of a cell whose gaps lie in those of the source and whose heights
are those of the source. -/
def inclusion (J C : Shape 0)
    (h : ∀ i s, J.gapLo i s ≤ C.gapLo i s ∧ C.gapHi i s ≤ J.gapHi i s) : Move J C where
  lo := C.gapLo
  hi := C.gapHi
  low := C.bottom
  high := C.top
  smooth_lo i := (C.1 i.castSucc).smooth_b 0
  smooth_hi i := (C.1 i.castSucc).smooth_a _
  smooth_low := (C.1 2).smooth_a 0
  smooth_high := (C.1 2).smooth_b _
  gapLo_le i s := (h i s).1
  lo_lt_hi := C.gapLo_lt_gapHi
  le_gapHi i s := (h i s).2
  bottom_le s := by rw [Subsingleton.elim s (ExtSimplex.vertex 0)]
  low_le_high s := (C.bottom_lt_top s).le
  high_le s := by rw [Subsingleton.elim s (ExtSimplex.vertex 0)]
  bottom_lt_high s := by rw [Subsingleton.elim s (ExtSimplex.vertex 0)]; exact C.bottom_lt_top _
  low_lt_top s := by rw [Subsingleton.elim s (ExtSimplex.vertex 0)]; exact C.bottom_lt_top _

/-- The inclusion as a move does not move points and has the unit frames. -/
theorem inclusion_apply {J C : Shape 0}
    (h : ∀ i s, J.gapLo i s ≤ C.gapLo i s ∧ C.gapHi i s ≤ J.gapHi i s)
    (hb : ∀ s, J.bottom s = C.bottom s) (ht : ∀ s, J.top s = C.top s) (x : SpacePoint 0) :
    (inclusion J C h).affine x = x.1 ∧ ∀ t, (inclusion J C h).frameAt x.2 t = 1 := by
  obtain ⟨y, s⟩ := x
  obtain rfl : s = ExtSimplex.vertex 0 := Subsingleton.elim _ _
  have hs : ∀ i, (inclusion J C h).scale i (ExtSimplex.vertex 0) = 1 := fun i =>
    div_self (sub_pos.2 (C.gapLo_lt_gapHi i _)).ne'
  have hσ : (inclusion J C h).heightScale (ExtSimplex.vertex 0) = 1 := by
    simp only [heightScale, hb, ht]
    exact div_self (sub_pos.2 (C.bottom_lt_top _)).ne'
  refine ⟨funext fun i => ?_, fun t => ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      simp only [affine, Fin.snoc_last, hσ, mul_one, hb]
      exact add_sub_cancel _ _
    | cast i =>
      simp only [affine, Fin.snoc_castSucc, hs, mul_one]
      exact add_sub_cancel _ _
  · simp [frameAt, hs, hσ, blockMatrix_one]

/-- The move of a cell to itself. -/
protected abbrev id (C : Shape 0) : Move C C := inclusion C C fun _ _ => ⟨le_rfl, le_rfl⟩

/-- The move of a cell to itself is the identity. -/
theorem picture_id (C : Shape 0) : (Move.id C).picture = 𝟙 (FramedPictureCell.mk C.cell) := by
  have hid := fun x : SpacePoint 0 =>
    inclusion_apply (J := C) (C := C) (fun _ _ => ⟨le_rfl, le_rfl⟩) (fun _ => rfl) (fun _ => rfl) x
  have hU : (Move.id C).picture.1.tube.U = (𝟙 (FramedPictureCell.mk C.cell) :
      FramedPictureCell.mk C.cell ⟶ _).1.tube.U := by
    refine Eq.trans ?_ (TubeMap.id_U C.cell).symm
    ext x
    exact (Shape.mem_tubeSpace C).symm
  refine FramedPictureCell.hom_ext_of_eqOn
    (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)) hU
    (fun x hx => ?_) fun x hx t => ?_
  · have hx' : x ∈ C.cell.tubeSpace := (TubeMap.id_U C.cell).le hx
    exact ((Move.id C).picture_ψ (hU.ge hx)).trans ((hid x).1.trans (TubeMap.id_ψ _ hx').symm)
  · have hx' : x ∈ C.cell.tubeSpace := (TubeMap.id_U C.cell).le hx
    exact ((Move.id C).picture_frame (hU.ge hx) t).trans (((hid x).2 t).trans
      (congrFun (indicator_of_mem (s := C.cell.tubeSpace) hx'
        (1 : SpacePoint 0 → unitInterval → Matrix (Fin 3) (Fin 3) ℝ)) t).symm)

end Move

/-- A segment between two numbers along a smooth function is smooth. -/
theorem isSmooth_segment {l : ℕ} {τ : ExtSimplex l → ℝ} (hτ : ExtSimplex.IsSmooth τ) (a b : ℝ) :
    ExtSimplex.IsSmooth fun s => a + τ s * (b - a) :=
  (ExtSimplex.isSmooth_const a).add (hτ.mul (ExtSimplex.isSmooth_const _))

/-- A segment between bounded numbers is bounded. -/
theorem segment_le {t a b a' b' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : a ≤ a') (h' : b ≤ b') :
    a + t * (b - a) ≤ a' + t * (b' - a') := by
  nlinarith [mul_nonneg ht.1 (sub_nonneg.2 h'), mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 h)]

/-- A segment between strictly bounded numbers is strictly bounded. -/
theorem segment_lt {t a b a' b' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : a < a') (h' : b < b') :
    a + t * (b - a) < a' + t * (b' - a') := by
  rcases ht.1.eq_or_lt with rfl | h0
  · simpa using h
  · nlinarith [mul_pos h0 (sub_pos.2 h'), mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 h.le)]

namespace Shape

/-- The intervals moving linearly between two cells along a function of the parameters. -/
def interpolate {l : ℕ} (τ : ExtSimplex l → ℝ) (hτ : ExtSimplex.IsSmooth τ)
    (hτI : ∀ s, τ s ∈ Icc (0 : ℝ) 1) (J₀ J₁ : Shape 0) : Shape l :=
  ⟨fun i =>
    { a := fun j s => (J₀.1 i).a j (ExtSimplex.vertex 0) +
        τ s * ((J₁.1 i).a j (ExtSimplex.vertex 0) - (J₀.1 i).a j (ExtSimplex.vertex 0))
      b := fun j s => (J₀.1 i).b j (ExtSimplex.vertex 0) +
        τ s * ((J₁.1 i).b j (ExtSimplex.vertex 0) - (J₀.1 i).b j (ExtSimplex.vertex 0))
      smooth_a := fun _ => isSmooth_segment hτ _ _
      smooth_b := fun _ => isSmooth_segment hτ _ _
      lt := fun j s => segment_lt (hτI s) ((J₀.1 i).lt j _) ((J₁.1 i).lt j _)
      a_mono := fun j j' h s =>
        segment_le (hτI s) ((J₀.1 i).a_mono j j' h _) ((J₁.1 i).a_mono j j' h _)
      b_mono := fun j j' h s =>
        segment_le (hτI s) ((J₀.1 i).b_mono j j' h _) ((J₁.1 i).b_mono j j' h _) },
    fun i j j' h s => segment_lt (hτI s) (J₀.2 i j j' h _) (J₁.2 i j j' h _)⟩

end Shape

/-- The move moving linearly between two moves to one cell. -/
def Move.interpolate {l : ℕ} {τ : ExtSimplex l → ℝ} (hτ : ExtSimplex.IsSmooth τ)
    (hτI : ∀ s, τ s ∈ Icc (0 : ℝ) 1) {J₀ J₁ C : Shape 0} (M₀ : Move J₀ C) (M₁ : Move J₁ C) :
    Move (Shape.interpolate τ hτ hτI J₀ J₁) C where
  lo i s := M₀.lo i (ExtSimplex.vertex 0) +
    τ s * (M₁.lo i (ExtSimplex.vertex 0) - M₀.lo i (ExtSimplex.vertex 0))
  hi i s := M₀.hi i (ExtSimplex.vertex 0) +
    τ s * (M₁.hi i (ExtSimplex.vertex 0) - M₀.hi i (ExtSimplex.vertex 0))
  low s := M₀.low (ExtSimplex.vertex 0) +
    τ s * (M₁.low (ExtSimplex.vertex 0) - M₀.low (ExtSimplex.vertex 0))
  high s := M₀.high (ExtSimplex.vertex 0) +
    τ s * (M₁.high (ExtSimplex.vertex 0) - M₀.high (ExtSimplex.vertex 0))
  smooth_lo _ := isSmooth_segment hτ _ _
  smooth_hi _ := isSmooth_segment hτ _ _
  smooth_low := isSmooth_segment hτ _ _
  smooth_high := isSmooth_segment hτ _ _
  gapLo_le i s := segment_le (hτI s) (M₀.gapLo_le i _) (M₁.gapLo_le i _)
  lo_lt_hi i s := segment_lt (hτI s) (M₀.lo_lt_hi i _) (M₁.lo_lt_hi i _)
  le_gapHi i s := segment_le (hτI s) (M₀.le_gapHi i _) (M₁.le_gapHi i _)
  bottom_le s := by simpa using segment_le (hτI s) (M₀.bottom_le _) (M₁.bottom_le _)
  low_le_high s := segment_le (hτI s) (M₀.low_le_high _) (M₁.low_le_high _)
  high_le s := by simpa using segment_le (hτI s) (M₀.high_le _) (M₁.high_le _)
  bottom_lt_high s := by
    simpa using segment_lt (hτI s) (M₀.bottom_lt_high (ExtSimplex.vertex 0))
      (M₁.bottom_lt_high (ExtSimplex.vertex 0))
  low_lt_top s := by
    simpa using segment_lt (hτI s) (M₀.low_lt_top (ExtSimplex.vertex 0))
      (M₁.low_lt_top (ExtSimplex.vertex 0))

namespace GroupExample

variable {A : Type} [AddCommGroup A] {K : Cell}

/-- The element of a picture after a move. -/
def moveValue (δ : Family A K) {J C : Shape 0} (M : Move J C)
    (f : FramedPictureCell.mk C.cell ⟶ FramedPictureCell.mk K) : A :=
  (δ J.cell (M.picture ≫ f)).1 (fun _ => 0) (fun _ => Fin.last _)

/-- The element after a move only depends on the numbers of the move. -/
theorem moveValue_congr (δ : Family A K) {J J' C : Shape 0} {M : Move J C} {M' : Move J' C}
    (hJ : J = J') (hlo : M.lo = M'.lo) (hhi : M.hi = M'.hi) (hlow : M.low = M'.low)
    (hhigh : M.high = M'.high) (f : FramedPictureCell.mk C.cell ⟶ FramedPictureCell.mk K) :
    moveValue δ M f = moveValue δ M' f := by
  subst hJ
  obtain rfl : M = M' := Move.ext hlo hhi hlow hhigh
  rfl

/-- Moves do not change the element of a picture. -/
theorem IsNatural.moveValue_eq {δ : Family A K} (h : IsNatural δ) {J C : Shape 0} (M : Move J C)
    (f : FramedPictureCell.mk C.cell ⟶ FramedPictureCell.mk K) :
    moveValue δ M f = (δ C.cell f).1 (fun _ => 0) (fun _ => Fin.last _) := by
  let τ : ExtSimplex 1 → ℝ := fun s => Real.smoothTransition (s.1 1)
  have hτ : ExtSimplex.IsSmooth τ :=
    (ExtSimplex.isSmooth_coord 1).comp_contDiff Real.smoothTransition.contDiff
  have hτI : ∀ s, τ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let N := Move.interpolate hτ hτI M (Move.id C)
  have key : ∀ i : Fin 2, moveValue δ (N.restrict (OrderHom.const _ i)) f =
      (δ (Shape.interpolate τ hτ hτI J C).cell (N.picture ≫ f)).1 (fun _ => 0)
        (fun _ => Fin.last _) := fun i => by
    refine (congrArg (fun u => (δ _ u).1 (fun _ => 0) (fun _ => Fin.last _))
      (((congrArg (· ≫ f) (N.restrictOperator_comp (OrderHom.const _ i))).symm.trans
        (Category.assoc _ _ _)))).trans
      (h _ _ ((Shape.interpolate τ hτ hτI J C).restrictOperator _) (N.picture ≫ f) _ _)
  have hv : ∀ (i : Fin 2) (s : ExtSimplex 0),
      ExtSimplex.map (OrderHom.const (Fin 1) i) s = ExtSimplex.vertex i := map_const_eq_vertex
  have hv0 : ∀ s : ExtSimplex 0,
      ExtSimplex.map (0 : Fin 1 → Fin 2) s = ExtSimplex.vertex 0 := hv 0
  have hv1 : ∀ s : ExtSimplex 0,
      ExtSimplex.map (1 : Fin 1 → Fin 2) s = ExtSimplex.vertex 1 := hv 1
  have h0 : τ (ExtSimplex.vertex 0) = 0 := by simp [τ, ExtSimplex.vertex]
  have h1 : τ (ExtSimplex.vertex 1) = 1 := by simp [τ, ExtSimplex.vertex]
  have hs : ∀ s : ExtSimplex 0, ExtSimplex.vertex 0 = s := fun s => Subsingleton.elim _ _
  have e0 : moveValue δ (N.restrict (OrderHom.const _ 0)) f = moveValue δ M f := by
    refine moveValue_congr δ (Subtype.ext (funext fun i => ?_)) ?_ ?_ ?_ ?_ f
    · ext j s <;>
        simp [Shape.restrict, Shape.interpolate, IntSimplex.spatial, hv0, h0, hs s]
    all_goals ext
    all_goals rename_i x
    all_goals obtain rfl := hs x
    all_goals simp [N, Move.restrict, Move.interpolate, hv0, h0]
  have e1 : moveValue δ (N.restrict (OrderHom.const _ 1)) f = moveValue δ (Move.id C) f := by
    refine moveValue_congr δ (Subtype.ext (funext fun i => ?_)) ?_ ?_ ?_ ?_ f
    · ext j s <;>
        simp [Shape.restrict, Shape.interpolate, IntSimplex.spatial, hv1, h1, hs s]
    all_goals ext
    all_goals rename_i x
    all_goals obtain rfl := hs x
    all_goals simp [N, Move.restrict, Move.interpolate, Move.inclusion, hv1, h1]
  rw [← e0, key 0, ← key 1, e1, moveValue, Move.picture_id, Category.id_comp]

end GroupExample

end HigherFusion
