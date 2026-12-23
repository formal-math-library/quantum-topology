import Canon.Lemmas.HigherFusion.Ribbon.Examples.Corners
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Slice

/-!
# Straightening pictures of cells with one gap

Over the middle height a picture out of a cell with one gap is flat: it is the data of its slice
there, read in the coordinates of the square.  Moving a cell with one gap onto its middle height
does not change the element of a natural family, so every picture has that of flat data.

## Main definitions and results

* `HigherFusion.Move.toMiddle`: the move of the square onto the middle height.
* `HigherFusion.FlatSheets.straighten`: the slice at the middle height as flat data.
* `HigherFusion.GroupExample.IsNatural.squareValue_straighten`: the element is the same.
-/

open Set Filter Topology CategoryTheory HigherBord
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

/-- A compact subset of an open interval lies in a closed interval inside it. -/
theorem exists_Icc_superset {a b : ℝ} (hab : a < b) {C : Set ℝ} (hC : IsCompact C)
    (hsub : C ⊆ Ioo a b) : ∃ lo hi, a < lo ∧ hi < b ∧ C ⊆ Icc lo hi := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨(a + b) / 2, (a + b) / 2, by linarith, by linarith, empty_subset _⟩
  · exact ⟨sInf C, sSup C, (hsub (hC.sInf_mem hne)).1, (hsub (hC.sSup_mem hne)).2,
      fun x hx => ⟨csInf_le hC.bddBelow hx, le_csSup hC.bddAbove hx⟩⟩

namespace Shape

variable (C : Shape 0)

/-- The middle height of a cell with one gap. -/
def middle : ℝ := (C.bottom (ExtSimplex.vertex 0) + C.top (ExtSimplex.vertex 0)) / 2

/-- The gap of the square stretched onto that of a cell with one gap. -/
def stretch (x : Fin 2 → ℝ) : Fin 2 → ℝ := fun i =>
  C.gapLo i (ExtSimplex.vertex 0) +
    (x i + 1) / 2 * (C.gapHi i (ExtSimplex.vertex 0) - C.gapLo i (ExtSimplex.vertex 0))

/-- The derivative of the stretching. -/
def stretchMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i => (C.gapHi i (ExtSimplex.vertex 0) - C.gapLo i (ExtSimplex.vertex 0)) / 2

/-- The derivative of the stretching is the diagonal matrix of half widths. -/
theorem hasFDerivAt_stretch (x : Fin 2 → ℝ) :
    HasFDerivAt C.stretch (Matrix.toLin' C.stretchMatrix).toContinuousLinearMap x := by
  have e : C.stretch = fun y =>
      (Matrix.toLin' C.stretchMatrix).toContinuousLinearMap y + C.stretch 0 :=
    funext fun y => funext fun i => by
      simp [stretch, stretchMatrix, Matrix.mulVec_diagonal]
      ring
  rw [e]
  exact (ContinuousLinearMap.hasFDerivAt _).add_const _

/-- The stretching is continuous. -/
theorem continuous_stretch : Continuous C.stretch :=
  continuous_pi fun i => continuous_const.add
    ((((continuous_apply i).add continuous_const).div_const _).mul continuous_const)

/-- The stretched square is the gap. -/
theorem stretch_mem_iff {x : Fin 2 → ℝ} :
    x ∈ squareGap ↔ ∀ i, C.stretch x i ∈
      Ioo (C.gapLo i (ExtSimplex.vertex 0)) (C.gapHi i (ExtSimplex.vertex 0)) := by
  refine forall_congr' fun i => ?_
  have := C.gapLo_lt_gapHi i (ExtSimplex.vertex 0)
  simp only [stretch, mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

/-- The middle height is inside. -/
theorem middle_mem :
    C.middle ∈ Ioo (C.bottom (ExtSimplex.vertex 0)) (C.top (ExtSimplex.vertex 0)) := by
  have := C.bottom_lt_top (ExtSimplex.vertex 0)
  simp only [middle, mem_Ioo]
  constructor <;> linarith

/-- The point at the middle height over a stretched point. -/
def middlePoint (x : Fin 2 → ℝ) : SpacePoint 0 :=
  slicePoint (C.stretch x, C.middle, (ExtSimplex.vertex (0 : Fin 1)).1)

/-- The coordinates of the point at the middle height. -/
theorem middlePoint_eq (x : Fin 2 → ℝ) :
    C.middlePoint x = (Fin.snoc (C.stretch x) C.middle, ExtSimplex.vertex 0) :=
  slicePoint_val ..

/-- The stretched points of the closed square at the middle height are in the box. -/
theorem middlePoint_image_subset :
    C.middlePoint '' Icc (fun _ => -1) (fun _ => 1) ⊆ boxFamily C.cell.I := by
  rintro _ ⟨y, hy, rfl⟩ d
  rw [C.middlePoint_eq]
  induction d using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    exact C.middle_mem
  | cast i =>
    simp only [Fin.snoc_castSucc, stretch]
    have := C.gapLo_lt_gapHi i (ExtSimplex.vertex 0)
    have h1 : -1 ≤ y i := hy.1 i
    have h2 : y i ≤ 1 := hy.2 i
    exact ⟨((C.1 _).lt 0 _).trans_le (show C.gapLo i (ExtSimplex.vertex 0) ≤ _ by nlinarith),
      (show _ ≤ C.gapHi i (ExtSimplex.vertex 0) by nlinarith : _).trans_lt ((C.1 _).lt _ _)⟩

/-- The stretched points of the square at the middle height that are over the strand region. -/
theorem mem_squareGap_of_middlePoint {x : Fin 2 → ℝ} (hx : C.middlePoint x ∈ C.cell.tubeSpace) :
    x ∈ squareGap :=
  C.stretch_mem_iff.2 fun i => by
    have := ((Shape.mem_tubeSpace C).1 hx).1 i
    simpa [middlePoint_eq] using this

/-- The middle height lies over the interval. -/
theorem inSlab_middlePoint (x : Fin 2 → ℝ) : C.cell.InSlab 2 (C.middlePoint x) := by
  rw [middlePoint_eq]
  refine C.inSlab ?_
  dsimp only
  rw [show (Fin.snoc (C.stretch x) C.middle : Fin 3 → ℝ) 2 = C.middle from
    Fin.snoc_last (α := fun _ : Fin 3 => ℝ) _ _]
  exact Ioo_subset_Icc_self C.middle_mem

end Shape

/-- The move of the square onto the middle height of a cell with one gap. -/
def Move.toMiddle (C : Shape 0) : Move Shape.standard C where
  lo := Shape.standard.gapLo
  hi := Shape.standard.gapHi
  low _ := C.middle
  high _ := C.middle
  smooth_lo i := (Shape.standard.1 i.castSucc).smooth_b 0
  smooth_hi i := (Shape.standard.1 i.castSucc).smooth_a _
  smooth_low := ExtSimplex.isSmooth_const _
  smooth_high := ExtSimplex.isSmooth_const _
  gapLo_le _ _ := le_rfl
  lo_lt_hi := Shape.standard.gapLo_lt_gapHi
  le_gapHi _ _ := le_rfl
  bottom_le _ := C.middle_mem.1.le
  low_le_high _ := le_rfl
  high_le _ := C.middle_mem.2.le
  bottom_lt_high _ := C.middle_mem.1
  low_lt_top _ := C.middle_mem.2

namespace FlatSheets

variable {K : Cell} {C : Shape 0} (f : FramedPictureCell.mk C.cell ⟶ FramedPictureCell.mk K)

/-- The stretched horizontal derivative at the middle height is invertible. -/
theorem det_middleJac_ne_zero {x : Fin 2 → ℝ} (hx : C.middlePoint x ∈ f.1.tube.U) :
    (TubeMap.horizontalJac f.1.tube (C.middlePoint x) * C.stretchMatrix).det ≠ 0 := by
  rw [Matrix.det_mul, Shape.stretchMatrix, Matrix.det_diagonal]
  refine mul_ne_zero (TubeMap.det_horizontalJac_ne_zero _ hx (C.inSlab_middlePoint x))
    (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
  have := C.gapLo_lt_gapHi i (ExtSimplex.vertex 0)
  exact (div_pos (by linarith) two_pos).ne'

/-- The slice at the middle height of a picture, as flat data. -/
def straighten : FlatSheets K where
  vertex := f.1.tube.param 0
  U := C.middlePoint ⁻¹' f.1.tube.U
  φ x i := f.1.tube.ψ (C.middlePoint x) i.castSucc
  height x := f.1.tube.ψ (C.middlePoint x) 2
  frame x s := f.1.frame (C.middlePoint x) s *
    blockMatrix ((1 - (s : ℝ)) • C.stretchMatrix + (s : ℝ) • 1) s
  isOpen := f.1.tube.isOpen.preimage (continuous_slicePoint.comp
    (C.continuous_stretch.prodMk continuous_const))
  mem_gap x hx := C.mem_squareGap_of_middlePoint (f.1.tube.subset hx)
  mem_tubeSpace x hx := by
    convert f.1.tube.mapsTo _ hx using 1
    refine Prod.ext (funext fun d => ?_) ?_
    · induction d using Fin.lastCases with
      | last => simp only [targetPoint, Fin.snoc_last]; rfl
      | cast i => simp only [targetPoint, Fin.snoc_castSucc]
    · change ExtSimplex.vertex _ = ExtSimplex.map _ (C.middlePoint x).2
      rw [C.middlePoint_eq, ExtSimplex.map_vertex]
  inSlab x hx := by
    obtain ⟨j, hj⟩ := (f.1.tube.cut _ hx (C.inSlab_middlePoint x)).1
    refine ⟨j, ?_⟩
    rw [C.middlePoint_eq, ExtSimplex.map_vertex] at hj
    rw [C.middlePoint_eq]
    simpa [targetPoint, Fin.snoc] using hj
  exists_bounds := by
    obtain ⟨L', hL', hL'c, hmem⟩ := f.1.tube.bounded _ C.middlePoint_image_subset
      (isCompact_Icc.image (continuous_slicePoint.comp
        (C.continuous_stretch.prodMk continuous_const)))
    set p := ExtSimplex.vertex (f.1.tube.param 0)
    obtain ⟨lo, hi, hlo, hhi, hb⟩ := exists_Icc_superset
      (a := (K.I 2).a 0 p) (b := (K.I 2).b (Fin.last _) p)
      (((K.I 2).lt 0 p).trans_le ((K.I 2).b_mono _ _ (Fin.le_last _) p))
      ((hL'c.inter_right (isClosed_singleton.preimage continuous_snd :
        IsClosed ((fun q : SpacePoint K.dim => q.2) ⁻¹' {p}))).image
          ((continuous_apply (2 : Fin 3)).comp continuous_fst))
      (by
        rintro _ ⟨q, ⟨hq, hqp⟩, rfl⟩
        rw [← show q.2 = p from hqp]
        exact hL' hq 2)
    refine ⟨lo, hi, hlo, hhi, fun x hx => hb ⟨_, ⟨hmem _ hx ⟨x, ?_, rfl⟩, ?_⟩, rfl⟩⟩
    · have hg := C.mem_squareGap_of_middlePoint (f.1.tube.subset hx)
      exact ⟨fun i => (hg i).1.le, fun i => (hg i).2.le⟩
    · change ExtSimplex.map _ (C.middlePoint x).2 = p
      rw [C.middlePoint_eq, ExtSimplex.map_vertex]
  smooth := by
    refine contDiffOn_pi.2 fun i => (contDiff_apply ℝ ℝ i).comp_contDiffOn
      (f := fun x (i : Fin 2) => f.1.tube.ψ (C.middlePoint x) i.castSucc) ?_
    exact (contDiff_fst.comp_contDiffOn (f.1.tube.contDiffOn_sliceMap.comp
      ((contDiff_pi.2 fun i => contDiff_const.add ((((contDiff_apply ℝ ℝ i).add
        contDiff_const).div_const _).mul contDiff_const)).prodMk contDiff_const).contDiffOn
        fun x hx => hx))
  smooth_height x hx := ContDiffAt.contDiffWithinAt (by
    refine contDiffAt_const.congr_of_eventuallyEq
      (f := fun _ => f.1.tube.ψ (C.middlePoint x) 2) ?_
    exact C.continuous_stretch.continuousAt.eventually
      (TubeMap.eventually_height_eq f.1.tube (p := (C.middle, (ExtSimplex.vertex (0 : Fin 1)).1)) hx
        (C.inSlab_middlePoint x)))
  continuous_frame :=
    (f.1.continuousOn_frame.comp
      (((continuous_slicePoint.comp (C.continuous_stretch.prodMk continuous_const)).comp
        continuous_fst).prodMk continuous_snd).continuousOn fun p hp => ⟨hp.1, mem_univ _⟩).mul
      (continuous_blockMatrix (by fun_prop) (by fun_prop)).continuousOn
  deriv x hx := by
    set y := C.middlePoint x with hy
    refine ⟨TubeMap.horizontalJac f.1.tube y * C.stretchMatrix, det_middleJac_ne_zero f hx,
      ?_, ?_, ?_⟩
    · rw [f.1.frame_zero _ hx, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      have hrow : ∀ v : Fin 3 → ℝ, v 2 = 0 → (spaceJacobian f.1.tube.ψ y *ᵥ v) 2 = 0 :=
        (f.1.tube.cut _ hx (C.inSlab_middlePoint x)).2.1
      have h20 := hrow (Pi.single 0 1) (by simp)
      have h21 := hrow (Pi.single 1 1) (by simp)
      simp at h20 h21
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, blockMatrix,
          TubeMap.horizontalJac, Shape.stretchMatrix, h20, h21, ← hy]
    · have hs := (TubeMap.hasFDerivAt_slice f.1.tube
        (x := C.stretch x) (p := (C.middle, (ExtSimplex.vertex (0 : Fin 1)).1)) hx).comp x
          (C.hasFDerivAt_stretch x)
      refine (hasFDerivAt_pi.2 fun i : Fin 2 =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i.castSucc).hasFDerivAt.comp
          x hs).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun w => funext fun i => ?_
      exact (TubeMap.toLin'_horizontalIncl f.1.tube y _ i).trans
        (by simp [Matrix.mulVec_mulVec])
    · exact (hasFDerivAt_const (f.1.tube.ψ y 2) x).congr_of_eventuallyEq
        (C.continuous_stretch.continuousAt.eventually
          (TubeMap.eventually_height_eq f.1.tube
            (p := (C.middle, (ExtSimplex.vertex (0 : Fin 1)).1)) hx (C.inSlab_middlePoint x)))
  det_pos x hx s hs := by
    have hs0 : (0 : ℝ) < s := hs
    rw [Matrix.det_mul, det_blockMatrix]
    refine mul_pos (f.1.det_frame_pos _ hx s hs) (mul_pos ?_ hs0)
    have e : (1 - (s : ℝ)) • C.stretchMatrix + (s : ℝ) • 1 = Matrix.diagonal fun i =>
        (1 - (s : ℝ)) * ((C.gapHi i (ExtSimplex.vertex 0) - C.gapLo i (ExtSimplex.vertex 0)) / 2) +
          s := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Shape.stretchMatrix]
    rw [e, Matrix.det_diagonal]
    refine Finset.prod_pos fun i _ => ?_
    nlinarith [C.gapLo_lt_gapHi i (ExtSimplex.vertex 0), s.2.2]
  frame_one x hx := by
    rw [f.1.frame_one _ hx]
    refine (congrArg₂ (· * ·) (congrArg (fun r : C(ExtSimplex 0, Matrix.rotationGroup 3) =>
      rotationMatrix (r (C.middlePoint x).2)) f.2) ?_).trans
        (mul_one (1 : Matrix (Fin 3) (Fin 3) ℝ))
    simp [blockMatrix_one]
  proper W hW hWc := by
    have hS := f.1.tube.proper _ C.middlePoint_image_subset
      (isCompact_Icc.image (continuous_slicePoint.comp
        (C.continuous_stretch.prodMk continuous_const))) W hW hWc
    let back : SpacePoint 0 → Fin 2 → ℝ := fun q i =>
      2 * (q.1 i.castSucc - C.gapLo i (ExtSimplex.vertex 0)) /
        (C.gapHi i (ExtSimplex.vertex 0) - C.gapLo i (ExtSimplex.vertex 0)) - 1
    have hback : ∀ y, back (C.middlePoint y) = y := fun y => funext fun i => by
      have := C.gapLo_lt_gapHi i (ExtSimplex.vertex 0)
      simp only [back, C.middlePoint_eq, Fin.snoc_castSucc, Shape.stretch]
      rw [show ∀ g w : ℝ, 2 * (g + (y i + 1) / 2 * w - g) = (y i + 1) * w from fun g w => by ring,
        mul_div_cancel_right₀ _ (sub_pos.2 this).ne']
      ring
    have htarget : ∀ y, C.middlePoint y ∈ f.1.tube.U →
        targetPoint (f.1.tube.param 0) (fun i => f.1.tube.ψ (C.middlePoint y) i.castSucc)
          (f.1.tube.ψ (C.middlePoint y) 2) =
        (f.1.tube.ψ (C.middlePoint y), ExtSimplex.map f.1.tube.param (C.middlePoint y).2) :=
      fun y _ => Prod.ext (Fin.snoc_init_self (α := fun _ : Fin 3 => ℝ) _) (by
        change ExtSimplex.vertex _ = _
        rw [C.middlePoint_eq, ExtSimplex.map_vertex])
    convert hS.image (f := back) (continuous_pi fun i => by fun_prop) using 1
    ext x
    constructor
    · rintro ⟨hx, hxW⟩
      have hg := C.mem_squareGap_of_middlePoint (f.1.tube.subset hx)
      exact ⟨_, ⟨hx, ⟨x, ⟨fun i => (hg i).1.le, fun i => (hg i).2.le⟩, rfl⟩,
        htarget x hx ▸ hxW⟩, hback x⟩
    · rintro ⟨q, ⟨hq, ⟨y, -, rfl⟩, hqW⟩, rfl⟩
      rw [hback]
      exact ⟨hq, (htarget y hq).symm ▸ hqW⟩

end FlatSheets

namespace GroupExample

variable {A : Type} [AddCommGroup A] {K : Cell}

/-- A picture out of a cell with one gap has the element of its slice at the middle height. -/
theorem IsNatural.squareValue_straighten {δ : Family A K} (h : IsNatural δ) {C : Shape 0}
    (f : FramedPictureCell.mk C.cell ⟶ FramedPictureCell.mk K) :
    squareValue δ (FlatSheets.straighten f) =
      (δ C.cell f).1 (fun _ => 0) (fun _ => Fin.last _) := by
  refine h.value_move_standard (Move.toMiddle C) f ?_
  set M := Move.toMiddle C
  set D := FlatSheets.straighten f
  have hs : ∀ i s, M.scale i s =
      (C.gapHi i (ExtSimplex.vertex 0) - C.gapLo i (ExtSimplex.vertex 0)) / 2 := fun i s => by
    simp only [Move.scale, M, Move.toMiddle, (Shape.gap_standard i s).1, (Shape.gap_standard i s).2]
    norm_num
  have hσ : ∀ s, M.heightScale s = 0 := fun s => by simp [Move.heightScale, M, Move.toMiddle]
  have hT : ∀ x : SpacePoint 0, x ∈ M.window →
      M.picture.1.tube.toTarget x = C.middlePoint (Fin.init x.1) := fun x hx => by
    rw [C.middlePoint_eq]
    refine Prod.ext ((M.picture_ψ hx).trans (funext fun d => ?_)) (Subsingleton.elim _ _)
    induction d using Fin.lastCases with
    | last =>
      simp only [Move.affine, Fin.snoc_last, hσ, mul_zero, add_zero]
      rfl
    | cast i =>
      simp only [Move.affine, Fin.snoc_castSucc, hs, Shape.stretch]
      change _ + (x.1 i.castSucc - Shape.standard.gapLo i x.2) * _ = _
      rw [(Shape.gap_standard i x.2).1]
      simp only [Fin.init]
      ring
  have hwin : ∀ x : SpacePoint 0, x ∈ M.window ↔
      Fin.init x.1 ∈ squareGap ∧ x.1 2 ∈ Ioo (-3 : ℝ) (-1) := fun x => by
    change (∀ i : Fin 2, _ ∈ Ioo (Shape.standard.gapLo i x.2) (Shape.standard.gapHi i x.2)) ∧
      _ ∈ Ioo (Shape.standard.bottom x.2) (Shape.standard.top x.2) ↔ _
    simp only [fun i => (Shape.gap_standard i x.2).1, fun i => (Shape.gap_standard i x.2).2,
      (Shape.heights_standard x.2).1, (Shape.heights_standard x.2).2]
    rfl
  have hU : (M.picture ≫ f).1.tube.U = D.picture.1.tube.U := by
    ext x
    change x ∈ M.window ∧ M.picture.1.tube.toTarget x ∈ f.1.tube.U ↔ _
    constructor
    · rintro ⟨hx, hy⟩
      rw [hT x hx] at hy
      exact ⟨⟨hy, trivial⟩, ((hwin x).1 hx).2⟩
    · rintro ⟨⟨hy, -⟩, hz⟩
      have hxw : x ∈ M.window := (hwin x).2 ⟨D.mem_gap _ hy, hz⟩
      exact ⟨hxw, by rw [hT x hxw]; exact hy⟩
  refine FramedPictureCell.hom_ext_of_eqOn
    (OrderHom.ext _ _ (funext fun i => ?_)) hU (fun x hx => ?_) fun x hx t => ?_
  · exact congrArg f.1.tube.param (Subsingleton.elim (α := Fin 1) _ _)
  · obtain ⟨h1, h2⟩ := (show x ∈ TubeMap.compSet _ _ from hU.ge hx)
    refine (TubeMap.compMap_of_mem _ _ ⟨h1, h2⟩).trans ?_
    rw [hT x h1]
    refine Eq.trans ?_ (D.constFamily.picture_ψ _ _ hx).symm
    exact (Fin.snoc_init_self (α := fun _ : Fin 3 => ℝ) _).symm
  · obtain ⟨h1, h2⟩ := (show x ∈ TubeMap.compSet _ _ from hU.ge hx)
    refine (Picture.compFrame_of_mem _ _ ⟨h1, h2⟩ t).trans ?_
    rw [hT x h1, M.picture_frame h1 t]
    refine Eq.trans ?_ (D.constFamily.picture_frame _ _ hx t).symm
    change _ = f.1.frame _ t * _
    congr 1
    simp only [Move.frameAt, hs, hσ, mul_zero, zero_add]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Shape.stretchMatrix]

end GroupExample

end HigherFusion
