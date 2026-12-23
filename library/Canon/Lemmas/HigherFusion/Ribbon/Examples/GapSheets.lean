import Canon.Lemmas.HigherFusion.Ribbon.Examples.Flux
import Canon.Lemmas.HigherFusion.Ribbon.Examples.SingleSheet
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Straightening

/-!
# Flat pictures over one gap

Flat data over one gap of a cell at the middle height of an interval are flat data of the square,
followed by a move onto the cell at the corners of the gap and its operator.  Pulled back along
these, a natural family that vanishes at the identity is one on the square that vanishes at the
identity.

## Main definitions and results

* `HigherFusion.Move.full`: the move of the whole cell onto another.
* `HigherFusion.gapPicture`: the picture of the square onto a gap of a cell.
* `HigherFusion.FlatSheets.toSquare`: flat data over one gap as flat data of the square.
* `HigherFusion.FlatSheets.toSquare_comp`: the picture factors through that of the gap.
* `HigherFusion.GroupExample.IsNatural.pullback_gapPicture`: the pulled back family.
-/

open Set Filter Topology CategoryTheory HigherBord
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

/-- The move of all of a cell with one gap onto another. -/
def Move.full (J C : Shape 0) : Move J C where
  lo := J.gapLo
  hi := J.gapHi
  low := C.bottom
  high := C.top
  smooth_lo i := (J.1 i.castSucc).smooth_b 0
  smooth_hi i := (J.1 i.castSucc).smooth_a _
  smooth_low := (C.1 2).smooth_a 0
  smooth_high := (C.1 2).smooth_b _
  gapLo_le _ _ := le_rfl
  lo_lt_hi := J.gapLo_lt_gapHi
  le_gapHi _ _ := le_rfl
  bottom_le s := by rw [Subsingleton.elim s (ExtSimplex.vertex 0)]
  low_le_high s := (C.bottom_lt_top s).le
  high_le s := by rw [Subsingleton.elim s (ExtSimplex.vertex 0)]
  bottom_lt_high s := by rw [Subsingleton.elim s (ExtSimplex.vertex 0)]; exact C.bottom_lt_top _
  low_lt_top s := by rw [Subsingleton.elim s (ExtSimplex.vertex 0)]; exact C.bottom_lt_top _

namespace Cell.GapIndex

/-- The corners of a gap differ in both directions. -/
theorem lo_lt_hi {K : Cell} (q : K.GapIndex) (i : Fin 2) : q.lo i < q.hi i :=
  Fin.castSucc_lt_succ

/-- The cell with one gap at the corners of a gap. -/
def shape {K : Cell} (q : K.GapIndex) (k : Fin (K.dim + 1)) (j : Fin (K.len 2 + 1)) : Shape 0 :=
  Shape.ofCorners K k q.lo q.hi q.lo_lt_hi j

/-- The operator of the corners of a gap. -/
def operator {K : Cell} (q : K.GapIndex) (k : Fin (K.dim + 1)) (j : Fin (K.len 2 + 1)) :
    CellOperator (q.shape k j).cell K :=
  Shape.cornerOperator K k q.lo q.hi q.lo_lt_hi j

/-- The ends of the gap and of the heights at the corners. -/
theorem shape_ends {K : Cell} (q : K.GapIndex) (k : Fin (K.dim + 1)) (j : Fin (K.len 2 + 1))
    (s : ExtSimplex 0) :
    (∀ i, (q.shape k j).gapLo i s = (K.I i.castSucc).b (q i).castSucc (ExtSimplex.vertex k) ∧
      (q.shape k j).gapHi i s = (K.I i.castSucc).a (q i).succ (ExtSimplex.vertex k)) ∧
      (q.shape k j).bottom s = (K.I 2).a j (ExtSimplex.vertex k) ∧
      (q.shape k j).top s = (K.I 2).b j (ExtSimplex.vertex k) := by
  have hlast : ∀ i : Fin 2,
      (Fin.last (squareLen i.castSucc) : Fin (squareLen i.castSucc + 1)) ≠ 0 := by
    intro i
    fin_cases i <;> decide
  refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · change (K.I i.castSucc).b (Shape.cornerIndex K q.lo q.hi q.lo_lt_hi j i.castSucc 0)
      (ExtSimplex.vertex k) = _
    simp only [Shape.cornerIndex, Fin.lastCases_castSucc, DFunLike.coe, ↓reduceIte]
    rfl
  · change (K.I i.castSucc).a (Shape.cornerIndex K q.lo q.hi q.lo_lt_hi j i.castSucc (Fin.last _))
      (ExtSimplex.vertex k) = _
    simp only [Shape.cornerIndex, Fin.lastCases_castSucc, DFunLike.coe, if_neg (hlast i)]
    rfl
  all_goals rfl

end Cell.GapIndex

/-- The picture of the square onto a gap of a cell. -/
def gapPicture {K : Cell} (q : K.GapIndex) (k : Fin (K.dim + 1)) (j : Fin (K.len 2 + 1)) :
    FramedPictureCell.mk (square 0) ⟶ FramedPictureCell.mk K :=
  (Move.full Shape.standard (q.shape k j)).picture ≫ BoxCell.toFramed.map (q.operator k j)

namespace FlatSheets

variable {K : Cell} (D : FlatSheets K) (q : K.GapIndex) (j : Fin (K.len 2 + 1))

/-- Half the widths of a gap. -/
def halfWidth (i : Fin 2) : ℝ :=
  ((K.I i.castSucc).a (q i).succ (ExtSimplex.vertex D.vertex) -
    (K.I i.castSucc).b (q i).castSucc (ExtSimplex.vertex D.vertex)) / 2

/-- Half the length of an interval of heights. -/
def halfLength : ℝ :=
  ((K.I 2).b j (ExtSimplex.vertex D.vertex) - (K.I 2).a j (ExtSimplex.vertex D.vertex)) / 2

/-- Half widths are positive. -/
theorem halfWidth_pos (i : Fin 2) : 0 < D.halfWidth q i := by
  have := K.separated i.castSucc (Fin.castSucc_lt_succ (i := q i)) (ExtSimplex.vertex D.vertex)
  simp only [halfWidth]
  linarith

/-- Half lengths are positive. -/
theorem halfLength_pos : 0 < D.halfLength j := by
  have := (K.I 2).lt j (ExtSimplex.vertex D.vertex)
  simp only [halfLength]
  linarith

/-- The factors of the frames of the picture onto a gap. -/
def gapFactor (i : Fin 2) (s : unitInterval) : ℝ := (1 - (s : ℝ)) * D.halfWidth q i + s

/-- The factor of the heights of the frames of the picture onto a gap. -/
def heightFactor (s : unitInterval) : ℝ := (1 - (s : ℝ)) * D.halfLength j + s

/-- The factors are positive. -/
theorem factor_pos (i : Fin 2) (s : unitInterval) :
    0 < D.gapFactor q i s ∧ 0 < D.heightFactor j s := by
  have h := D.halfWidth_pos q i
  have h' := D.halfLength_pos j
  simp only [gapFactor, heightFactor]
  rcases eq_or_lt_of_le s.2.1 with h0 | h0
  · simp [← h0, h, h']
  · exact ⟨by nlinarith [s.2.2], by nlinarith [s.2.2]⟩

/-- Flat data over one gap, read in the square. -/
def toSquare (hq : ∀ x ∈ D.U, K.InGap q (D.φ x) (ExtSimplex.vertex D.vertex))
    (hj : ∀ x ∈ D.U, D.height x = K.slabHeight j (ExtSimplex.vertex D.vertex)) :
    FlatSheets (square 0) where
  vertex := 0
  U := D.U
  φ x i := (D.φ x i - K.gapCentre q (ExtSimplex.vertex D.vertex) i) / D.halfWidth q i
  height _ := -2
  frame x s := blockMatrix (Matrix.diagonal fun i => (D.gapFactor q i s)⁻¹)
    (D.heightFactor j s)⁻¹ * D.frame x s
  isOpen := D.isOpen
  mem_gap := D.mem_gap
  mem_tubeSpace x hx := by
    refine mem_tubeSpace_square.2 ⟨?_, by norm_num [targetPoint, Fin.snoc]⟩
    rw [show Fin.init (targetPoint (K := square 0) 0 _ (-2 : ℝ)).1 = _ from Fin.init_snoc ..]
    intro i
    rw [mem_Ioo, lt_div_iff₀ (D.halfWidth_pos q i), div_lt_iff₀ (D.halfWidth_pos q i)]
    have := hq x hx i
    simp only [halfWidth, Cell.gapCentre]
    constructor <;> linarith
  inSlab x _ := inSlab_square (by norm_num [targetPoint, Fin.snoc])
  exists_bounds := ⟨-2, -2,
    by change 4 * ((0 : ℕ) : ℝ) - 3 < -2; norm_num,
    by change (-2 : ℝ) < 4 * (((Fin.last 0 : Fin (0 + 1)) : ℕ) : ℝ) - 1; norm_num [Fin.val_last],
    fun _ _ => ⟨le_rfl, le_rfl⟩⟩
  smooth := contDiffOn_pi.2 fun i =>
    (((contDiff_apply ℝ ℝ i).comp_contDiffOn D.smooth).sub contDiffOn_const).div_const _
  smooth_height := contDiffOn_const
  continuous_frame := by
    refine ContinuousOn.mul (Continuous.continuousOn ?_) D.continuous_frame
    refine continuous_blockMatrix (Continuous.matrix_diagonal (continuous_pi fun i =>
      (Continuous.inv₀ ?_ fun p => (D.factor_pos q j i p.2).1.ne')))
      (Continuous.inv₀ ?_ fun p => (D.factor_pos q j 0 p.2).2.ne')
    · unfold gapFactor
      fun_prop
    · unfold heightFactor
      fun_prop
  deriv x hx := by
    obtain ⟨L, hL, hf, hd, -⟩ := D.deriv x hx
    refine ⟨Matrix.diagonal (fun i => (D.halfWidth q i)⁻¹) * L, ?_, ?_, ?_, hasFDerivAt_const _ _⟩
    · rw [Matrix.det_mul, Matrix.det_diagonal]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ =>
        (inv_pos.2 (D.halfWidth_pos q i)).ne') hL
    · rw [hf, blockMatrix_mul, mul_zero]
      simp [gapFactor]
    · have h := hasFDerivAt_pi.2 fun i : Fin 2 => (((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 2 => ℝ) i).hasFDerivAt.comp x hd).sub_const
          (K.gapCentre q (ExtSimplex.vertex D.vertex) i)).mul_const (D.halfWidth q i)⁻¹
      simp only [div_eq_mul_inv]
      exact h.congr_fderiv (ContinuousLinearMap.ext fun v => funext fun i => by
        simp [Matrix.mulVec_diagonal])
  det_pos x hx s hs := by
    rw [Matrix.det_mul, det_blockMatrix, Matrix.det_diagonal]
    exact mul_pos (mul_pos (Finset.prod_pos fun i _ => inv_pos.2 (D.factor_pos q j i s).1)
      (inv_pos.2 (D.factor_pos q j 0 s).2)) (D.det_pos x hx s hs)
  frame_one x hx := by
    rw [D.frame_one x hx, mul_one]
    simp [gapFactor, heightFactor, blockMatrix_one]
  proper W hW hWc := by
    set p := ExtSimplex.vertex D.vertex
    let Y : Set (Fin 2 → ℝ) := (fun w : SpacePoint 0 => fun i : Fin 2 =>
      K.gapCentre q p i + D.halfWidth q i * w.1 i.castSucc) '' W
    have hY : IsCompact Y := hWc.image (continuous_pi fun i => continuous_const.add
      (continuous_const.mul ((continuous_apply i.castSucc).comp continuous_fst)))
    have hYgap : ∀ y ∈ Y, ∃ q : K.GapIndex, K.InGap q y p := by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨q, fun i => ?_⟩
      have := (mem_tubeSpace_square.1 (hW hw)).1 i
      simp only [Fin.init, mem_Ioo] at this
      have hpos := D.halfWidth_pos q i
      simp only [halfWidth, Cell.gapCentre] at hpos ⊢
      constructor <;> nlinarith
    have hh := Cell.inSlab_slabHeight (J := K) j p
    have hlen := (K.I 2).lt j p
    obtain ⟨hW', hW'c⟩ := K.isCompact_targetPoint_image D.vertex hY hYgap
      (lo := K.slabHeight j p) (hi := K.slabHeight j p)
      (Cell.innerHeight_slabHeight j p).1 (Cell.innerHeight_slabHeight j p).2
    have hS := D.proper _ hW' hW'c
    set S := {x | x ∈ D.U ∧ targetPoint D.vertex (D.φ x) (D.height x) ∈
      (fun r : (Fin 2 → ℝ) × ℝ => targetPoint D.vertex r.1 r.2) ''
        (Y ×ˢ Icc (K.slabHeight j p) (K.slabHeight j p))}
    have hcont : ContinuousOn (fun x => (targetPoint (0 : Fin ((square 0).dim + 1))
        (fun i => (D.φ x i - K.gapCentre q p i) / D.halfWidth q i) (-2) : SpacePoint 0)) S := by
      refine ContinuousOn.prodMk (continuousOn_pi.2 fun d => ?_) continuousOn_const
      induction d using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact continuousOn_const
      | cast i =>
        simp only [Fin.snoc_castSucc]
        exact ((((continuous_apply i).comp_continuousOn D.smooth.continuousOn).sub
          continuousOn_const).div_const _).mono fun x hx => hx.1
    convert hS.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed hS.isClosed hWc.isClosed)
      inter_subset_left using 1
    ext x
    constructor
    · rintro ⟨hx, hxW⟩
      refine ⟨⟨hx, (D.φ x, D.height x), ⟨⟨_, hxW, funext fun i => ?_⟩, ?_⟩, rfl⟩, hxW⟩
      · have := (D.halfWidth_pos q i).ne'
        simp only [targetPoint, Fin.snoc_castSucc]
        rw [mul_div_cancel₀ _ this, add_sub_cancel]
      · rw [hj x hx]
        exact ⟨le_rfl, le_rfl⟩
    · rintro ⟨⟨hx, -⟩, hxW⟩
      exact ⟨hx, hxW⟩

/-- The picture of flat data over one gap factors through the picture onto the gap. -/
theorem toSquare_comp (hq : ∀ x ∈ D.U, K.InGap q (D.φ x) (ExtSimplex.vertex D.vertex))
    (hj : ∀ x ∈ D.U, D.height x = K.slabHeight j (ExtSimplex.vertex D.vertex)) :
    (D.toSquare q j hq hj).picture ≫ gapPicture q D.vertex j = D.picture := by
  set E := D.toSquare q j hq hj
  set C := q.shape D.vertex j
  set M := Move.full Shape.standard C
  set e := q.operator D.vertex j
  have hends := fun s => q.shape_ends D.vertex j s
  have hscale : ∀ i s, M.scale i s = D.halfWidth q i := fun i s => by
    simp only [Move.scale, M, Move.full, (Shape.gap_standard i s).1, (Shape.gap_standard i s).2, C,
      ((hends _).1 i).1, ((hends _).1 i).2, halfWidth]
    norm_num
  have hσ : ∀ s, M.heightScale s = D.halfLength j := fun s => by
    simp only [Move.heightScale, M, Move.full, (Shape.heights_standard s).1,
      (Shape.heights_standard s).2, C, (hends s).2.1, (hends s).2.2, halfLength]
    norm_num
  have hwin : ∀ x : SpacePoint 0, x ∈ M.window ↔
      Fin.init x.1 ∈ squareGap ∧ x.1 2 ∈ Ioo (-3 : ℝ) (-1) := fun x => by
    change (∀ i : Fin 2, _ ∈ Ioo (Shape.standard.gapLo i x.2) (Shape.standard.gapHi i x.2)) ∧
      _ ∈ Ioo (Shape.standard.bottom x.2) (Shape.standard.top x.2) ↔ _
    simp only [fun i => (Shape.gap_standard i x.2).1, fun i => (Shape.gap_standard i x.2).2,
      (Shape.heights_standard x.2).1, (Shape.heights_standard x.2).2]
    rfl
  -- the points in the middle height of the square over the images
  let T : (Fin 2 → ℝ) → SpacePoint 0 := fun x => targetPoint (K := square 0) 0 (E.φ x) (-2)
  have hTw : ∀ x ∈ D.U, T x ∈ M.window := fun x hx =>
    (hwin _).2 ⟨(mem_tubeSpace_square.1 (E.mem_tubeSpace x hx)).1,
      (mem_tubeSpace_square.1 (E.mem_tubeSpace x hx)).2⟩
  have hTM : ∀ x ∈ D.U, M.picture.1.tube.toTarget (T x) =
      ((Fin.snoc (D.φ x) (D.height x), ExtSimplex.vertex 0) : SpacePoint 0) := fun x hx => by
    refine Prod.ext ((M.picture_ψ (hTw x hx)).trans (funext fun d => ?_)) (Subsingleton.elim _ _)
    induction d using Fin.lastCases with
    | last =>
      simp only [Move.affine, Fin.snoc_last, hσ]
      change C.bottom (T x).2 + (_ - Shape.standard.bottom (T x).2) * _ = _
      simp only [C, (hends _).2.1, (Shape.heights_standard _).1, hj x hx, Cell.slabHeight,
        halfLength, T, targetPoint]
      simp [Fin.snoc]
      ring
    | cast i =>
      simp only [Move.affine, Fin.snoc_castSucc, hscale]
      change C.gapLo i (ExtSimplex.vertex 0) + (_ - Shape.standard.gapLo i (T x).2) * _ = _
      simp only [C, ((hends _).1 i).1, (Shape.gap_standard i _).1, T, targetPoint,
        Fin.snoc_castSucc, E, toSquare]
      rw [sub_neg_eq_add, add_mul, div_mul_cancel₀ _ (D.halfWidth_pos q i).ne']
      simp only [Cell.gapCentre, halfWidth]
      ring
  have hmap : ∀ s : ExtSimplex 0, ExtSimplex.map e.1.1 s = ExtSimplex.vertex D.vertex :=
    map_const_eq_vertex _
  have hey : ∀ x ∈ D.U, M.picture.1.tube.toTarget (T x) ∈ (CellOperator.tube e).U := fun x hx => by
    rw [hTM x hx]
    have h := M.affine_mem (hTw x hx)
    have hy : ((Fin.snoc (D.φ x) (D.height x), ExtSimplex.vertex 0) : SpacePoint 0) =
        (M.affine (T x), ExtSimplex.vertex 0) :=
      Prod.ext ((congrArg Prod.fst (hTM x hx)).symm.trans (M.picture_ψ (hTw x hx))) rfl
    refine ⟨by rw [hy]; exact h.1, ?_⟩
    rw [hmap]
    exact D.mem_tubeSpace x hx
  have hI : ∀ _ : ExtSimplex 0, (0 : ℝ) ∈ Icc (0 : ℝ) 1 := fun _ => left_mem_Icc.2 zero_le_one
  have hpt : ∀ z ∈ D.picture.1.tube.U, E.picture.1.tube.toTarget z = T (Fin.init z.1) := fun z hz =>
    Prod.ext (E.constFamily.picture_ψ (ExtSimplex.isSmooth_const 0) hI hz) (Subsingleton.elim _ _)
  have hU : (E.picture ≫ gapPicture q D.vertex j).1.tube.U = D.picture.1.tube.U := by
    ext z
    change z ∈ E.picture.1.tube.U ∧ E.picture.1.tube.toTarget z ∈ M.window ∧
      M.picture.1.tube.toTarget (E.picture.1.tube.toTarget z) ∈ (CellOperator.tube e).U ↔ _
    constructor
    · exact fun h => h.1
    · intro hz
      rw [hpt z hz]
      exact ⟨hz, hTw _ hz.1.1, hey _ hz.1.1⟩
  refine FramedPictureCell.hom_ext_of_eqOn (OrderHom.ext _ _ (funext fun _ => rfl)) hU
    (fun z hz => ?_) fun z hz t => ?_
  · obtain ⟨h1, h2⟩ := (show z ∈ TubeMap.compSet _ _ from hU.ge hz)
    refine (TubeMap.compMap_of_mem _ _ ⟨h1, h2⟩).trans ?_
    refine (TubeMap.compMap_of_mem _ _ h2).trans ?_
    refine (indicator_of_mem (f := Prod.fst) h2.2).trans ?_
    rw [hpt z hz]
    exact (congrArg Prod.fst (hTM (Fin.init z.1) hz.1.1)).trans
      (D.constFamily.picture_ψ (ExtSimplex.isSmooth_const 0) hI hz).symm
  · obtain ⟨h1, h2⟩ := (show z ∈ TubeMap.compSet _ _ from hU.ge hz)
    refine (Picture.compFrame_of_mem _ _ ⟨h1, h2⟩ t).trans ?_
    refine (congrArg₂ (· * ·) ((Picture.compFrame_of_mem _ _ h2 t).trans
      (congrArg₂ (· * ·) (congrFun (indicator_of_mem (s := (CellOperator.tube e).U) h2.2
        (1 : SpacePoint 0 → unitInterval → Matrix (Fin 3) (Fin 3) ℝ)) t) (M.picture_frame h2.1 t)))
      (E.constFamily.picture_frame (ExtSimplex.isSmooth_const 0) hI h1 t)).trans ?_
    refine Eq.trans ?_ (D.constFamily.picture_frame (ExtSimplex.isSmooth_const 0) hI hz t).symm
    simp only [Move.frameAt, hscale, hσ, Pi.one_apply, one_mul]
    change blockMatrix _ _ * (blockMatrix _ _ * D.frame (Fin.init z.1) t) = _
    rw [← mul_assoc, blockMatrix_mul, Matrix.diagonal_mul_diagonal]
    have h1' : ∀ i, ((1 - (t : ℝ)) * D.halfWidth q i + t) * (D.gapFactor q i t)⁻¹ = 1 := fun i =>
      mul_inv_cancel₀ (D.factor_pos q j i t).1.ne'
    have h2' : ((1 - (t : ℝ)) * D.halfLength j + t) * (D.heightFactor j t)⁻¹ = 1 :=
      mul_inv_cancel₀ (D.factor_pos q j 0 t).2.ne'
    simp only [h1', h2', Matrix.diagonal_one, blockMatrix_one, one_mul]
    rfl

end FlatSheets

namespace GroupExample

variable {A : Type} [AddCommGroup A]

/-- The labellings of the square that are zero at the corners are zero. -/
theorem Labels.eq_zero_of_corner {β : Labels A (square 0)}
    (hβ : β.1 (fun _ => 0) (fun _ => Fin.last _) = 0) (P Q : (square 0).GridPoint) :
    β.1 P Q = 0 := by
  by_cases hd : ∃ i, Q i ≤ P i
  · exact β.2.1 P Q hd
  · push Not at hd
    have hlen : ∀ i : Fin 2, (square 0).len i.castSucc = 1 := fun i => by fin_cases i <;> rfl
    have hP : P = fun _ => 0 := funext fun i => Fin.ext (by
      have := (hd i : (P i : ℕ) < Q i)
      have := (Q i).2
      have := hlen i
      simp only [Fin.val_zero]
      omega)
    have hQ : Q = fun _ => Fin.last _ := funext fun i => Fin.ext (by
      have := (hd i : (P i : ℕ) < Q i)
      have := (Q i).2
      have := hlen i
      simp only [Fin.val_last]
      omega)
    rw [hP, hQ]
    exact hβ

/-- A family pulled back along a picture. -/
def Family.pullback {K K' : Cell} (δ : Family A K)
    (T : FramedPictureCell.mk K' ⟶ FramedPictureCell.mk K) : Family A K' :=
  fun J g => δ J (g ≫ T)

/-- A natural family vanishing at the identity pulls back along the picture onto a gap to one. -/
theorem IsNatural.pullback_gapPicture {K : Cell} {δ : Family A K} (h : IsNatural δ)
    (h1 : ∀ P Q, (δ K (𝟙 _)).1 P Q = 0) (q : K.GapIndex) (k : Fin (K.dim + 1))
    (j : Fin (K.len 2 + 1)) :
    IsNatural (δ.pullback (gapPicture q k j)) ∧
      ∀ P Q, ((δ.pullback (gapPicture q k j)) (square 0) (𝟙 _)).1 P Q = 0 := by
  refine ⟨fun J' J e f P Q => ?_, fun P Q => Labels.eq_zero_of_corner ?_ P Q⟩
  · exact (congrArg (fun u => (δ J' u).1 P Q) (Category.assoc ..)).trans (h J' J e _ P Q)
  · change (δ (square 0) (𝟙 _ ≫ gapPicture q k j)).1 _ _ = 0
    rw [Category.id_comp]
    refine (h.moveValue_eq (Move.full Shape.standard (q.shape k j))
      (BoxCell.toFramed.map (q.operator k j))).trans ?_
    refine Eq.trans ?_ (h1 q.lo q.hi)
    exact (congrArg (fun u => (δ (q.shape k j).cell u).1 (fun _ => 0) fun _ => Fin.last _)
      (Category.comp_id _).symm).trans (h.value_ofCorners k q.lo q.hi q.lo_lt_hi j (𝟙 _))

/-- Flat data over one gap have the element of their data in the square. -/
theorem squareValue_toSquare {K : Cell} (δ : Family A K) (D : FlatSheets K) (q : K.GapIndex)
    (j : Fin (K.len 2 + 1))
    (hq : ∀ x ∈ D.U, K.InGap q (D.φ x) (ExtSimplex.vertex D.vertex))
    (hj : ∀ x ∈ D.U, D.height x = K.slabHeight j (ExtSimplex.vertex D.vertex)) :
    squareValue δ D =
      squareValue (δ.pullback (gapPicture q D.vertex j)) (D.toSquare q j hq hj) := by
  rw [squareValue, ← D.toSquare_comp q j hq hj]
  rfl

end GroupExample

end HigherFusion
