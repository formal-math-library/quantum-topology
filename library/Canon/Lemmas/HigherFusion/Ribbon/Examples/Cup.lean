import Canon.Lemmas.HigherFusion.Ribbon.Examples.Bisection
import Canon.Lemmas.HigherFusion.Ribbon.Examples.SingleSheet
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Straightening

/-!
# The cup

The cup is a framed picture of a cell with two intervals of heights in the square.  At the lower
height it has two sheets of opposite orientations and at the upper height none, so the elements of
the two orientations cancel, and a natural family that vanishes at the identity vanishes on all
linear data.

## Main definitions and results

* `HigherFusion.cupPicture`: the cup.
* `HigherFusion.GroupExample.IsNatural.linearValue_zero`: linear data have the element zero.
-/

open Set Filter Topology CategoryTheory HigherBord
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

/-- The cell with one gap in the first two directions and two intervals of heights. -/
abbrev cupCell : Cell := Cell.standard fun _ => 1

/-- The coordinates of the cup. -/
def cupMap (x : SpacePoint cupCell.dim) : Fin 3 → ℝ :=
  ![100 * (x.1 0 ^ 2 + x.1 2 / 4), 100 * x.1 1, -2]

/-- The set of the cup. -/
def cupSet : Set (SpacePoint cupCell.dim) :=
  {x | x.1 2 ∈ Ioo (-3 : ℝ) 3 ∧ |100 * (x.1 0 ^ 2 + x.1 2 / 4)| < 1 ∧ |100 * x.1 1| < 1}

/-- The derivative of the cup and its paths of frames. -/
def cupFrame (x : SpacePoint cupCell.dim) (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(1 - s) * (200 * x.1 0) + s, 0, (1 - s) * 25; 0, (1 - s) * 100 + s, 0;
    -(s * ((1 - s) * 25)), 0, s * ((1 - s) * (200 * x.1 0) + s)]

/-- The intervals of the cell of the cup. -/
theorem inSlab_cupCell {i : Fin 3} {x : SpacePoint cupCell.dim} :
    cupCell.InSlab i x ↔ x.1 i ∈ Icc (-3 : ℝ) (-1) ∨ x.1 i ∈ Icc (1 : ℝ) 3 := by
  change (∃ j : Fin 2, 4 * ((j : ℕ) : ℝ) - 3 ≤ x.1 i ∧ x.1 i ≤ 4 * ((j : ℕ) : ℝ) - 1) ↔ _
  rw [Fin.exists_fin_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
  simp only [mem_Icc]
  constructor <;> rintro (⟨h, h'⟩ | ⟨h, h'⟩)
  exacts [Or.inl ⟨by linarith, by linarith⟩, Or.inr ⟨by linarith, by linarith⟩,
    Or.inl ⟨by linarith, by linarith⟩, Or.inr ⟨by linarith, by linarith⟩]

/-- The box of the cell of the cup. -/
theorem mem_boxFamily_cupCell {x : SpacePoint cupCell.dim} :
    x ∈ boxFamily cupCell.I ↔ ∀ i, x.1 i ∈ Ioo (-3 : ℝ) 3 := by
  refine forall_congr' fun i => ?_
  change 4 * (((0 : Fin 2) : ℕ) : ℝ) - 3 < x.1 i ∧
    x.1 i < 4 * (((Fin.last 1 : Fin 2) : ℕ) : ℝ) - 1 ↔ _
  norm_num

/-- The cup lies in the strand region. -/
theorem cupSet_subset : cupSet ⊆ cupCell.tubeSpace := by
  rintro x ⟨hz, hu, h1⟩
  rw [abs_lt] at hu h1
  have h0 : x.1 0 ∈ Ioo (-1 : ℝ) 1 := by
    constructor <;> nlinarith [hz.1]
  refine ⟨mem_boxFamily_cupCell.2 fun i => ?_, ?_, ?_⟩
  · fin_cases i
    · exact ⟨by dsimp; linarith [h0.1], by dsimp; linarith [h0.2]⟩
    · exact ⟨by dsimp; linarith, by dsimp; linarith⟩
    · exact hz
  · rw [inSlab_cupCell]
    rintro (h | h) <;> linarith [h.1, h.2, h0.1, h0.2]
  · rw [inSlab_cupCell]
    rintro (h | h) <;> linarith [h.1, h.2]

/-- The set of the cup is open. -/
theorem isOpen_cupSet : IsOpen cupSet :=
  (isOpen_Ioo.preimage ((continuous_apply 2).comp continuous_fst)).inter
    ((isOpen_lt (show Continuous fun x : SpacePoint cupCell.dim =>
      |100 * (x.1 0 ^ 2 + x.1 2 / 4)| by fun_prop) continuous_const).inter
        (isOpen_lt (show Continuous fun x : SpacePoint cupCell.dim => |100 * x.1 1| by fun_prop)
          continuous_const))

/-- The derivative of the cup. -/
theorem spaceJacobian_cup {x : SpacePoint cupCell.dim} (hx : x ∈ cupSet) :
    spaceJacobian (cupSet.indicator cupMap) x = cupFrame x 0 := by
  have he : (fun y => cupSet.indicator cupMap (y, x.2)) =ᶠ[𝓝 x.1] fun y => cupMap (y, x.2) :=
    eventually_of_mem ((isOpen_cupSet.preimage (continuous_id.prodMk continuous_const)).mem_nhds hx)
      fun y hy => indicator_of_mem (s := cupSet) hy _
  have hp := fun i => hasFDerivAt_apply (𝕜 := ℝ) (i : Fin 3) x.1
  have hd : HasFDerivAt (fun y => cupMap (y, x.2))
      (Matrix.toLin' (cupFrame x 0)).toContinuousLinearMap x.1 := by
    refine hasFDerivAt_pi'.2 fun i => ?_
    fin_cases i
    · refine ((((hp 0).pow 2).add ((hp 2).mul_const (4 : ℝ)⁻¹)).const_mul
        (100 : ℝ)).congr_fderiv ?_
      ext v
      simp [cupFrame, dotProduct, Fin.sum_univ_three]
      ring
    · refine ((hp 1).const_mul (100 : ℝ)).congr_fderiv ?_
      ext v
      simp [cupFrame, dotProduct, Fin.sum_univ_three]
    · refine (hasFDerivAt_const (-2 : ℝ) x.1).congr_fderiv ?_
      ext v
      simp [cupFrame, dotProduct, Fin.sum_univ_three]
  rw [spaceJacobian, (hd.congr_of_eventuallyEq he).fderiv]
  simp

/-- The cup satisfies the conditions on tubes. -/
theorem isTubeMap_cup :
    IsTubeMap cupCell (square 0) (OrderHom.const _ 0) cupSet (cupSet.indicator cupMap) := by
  have hev : ∀ x ∈ cupSet, cupSet.indicator cupMap x = cupMap x := fun x hx =>
    indicator_of_mem hx _
  have hslab : ∀ x ∈ cupSet, (square 0).InSlab 2 (cupSet.indicator cupMap x,
      ExtSimplex.map (OrderHom.const (Fin (0 + 1)) (0 : Fin (0 + 1))) x.2) := fun x hx =>
    inSlab_square (by rw [hev x hx]; simp [cupMap]; norm_num)
  have hrow : ∀ x ∈ cupSet, ∀ v, spaceJacobian (cupSet.indicator cupMap) x *ᵥ v =
      ![200 * x.1 0 * v 0 + 25 * v 2, 100 * v 1, 0] := fun x hx v => by
    rw [spaceJacobian_cup hx]
    ext i
    fin_cases i <;> simp [cupFrame, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  dsimp only [IsTubeMap]
  refine ⟨isOpen_cupSet, cupSet_subset, fun x hx => indicator_of_notMem hx _, fun x hx => ?_,
    ?_, fun x hx w => ?_, fun x hx => ?_, fun x hx _ => ⟨hslab x hx, fun v => ?_⟩,
    fun x hx hJ => ⟨hslab x hx, fun v _ => ?_, fun w => ?_⟩, fun L hL hLc => ?_,
    fun L hL hLc W hW hWc => ?_⟩
  · rw [hev x hx]
    refine mem_tubeSpace_square.2 ⟨fun i => ?_, by simp [cupMap]; norm_num⟩
    fin_cases i
    · exact abs_lt.1 hx.2.1
    · exact abs_lt.1 hx.2.2
  · refine (contDiffOn_pi.2 fun i => ?_ : ContDiffOn ℝ ∞
      (fun v => cupMap (spaceRetract v)) (spaceRetract ⁻¹' cupSet)).congr fun v hv => hev _ hv
    fin_cases i <;> simp [cupMap, spaceRetract] <;> exact ContDiff.contDiffOn (by fun_prop)
  · refine ⟨![0, w 1 / 100, w 0 / 25], ?_⟩
    rw [hrow x hx]
    simp [mul_div_cancel₀]
  · rw [spaceJacobian_cup hx]
    simp [cupFrame, Matrix.det_fin_three]
  · rw [hrow x hx]
    simp
  · rw [hrow x hx]
    simp
  · have h0 : x.1 0 ≠ 0 := fun h => by
      have hu := abs_lt.1 hx.2.1
      rw [h] at hu
      rcases inSlab_cupCell.1 hJ with h' | h' <;> linarith [h'.1, h'.2]
    refine ⟨![w 0 / (200 * x.1 0), w 1 / 100, 0], rfl, ?_⟩
    rw [hrow x hx]
    simp [mul_div_cancel₀, h0]
  · refine ⟨(fun c => ((c, ExtSimplex.vertex 0) : SpacePoint 0)) ''
      Icc (![-1, -1, -2] : Fin 3 → ℝ) ![1, 1, -2], ?_,
      isCompact_Icc.image (continuous_id.prodMk continuous_const), fun x hx _ => ?_⟩
    · rintro _ ⟨c, ⟨hc, hc'⟩, rfl⟩
      have a := fun i => hc i
      have b := fun i => hc' i
      refine mem_boxFamily_square.2 ⟨fun i => ?_, ?_⟩
      · fin_cases i
        · exact ⟨by dsimp; linarith [show -1 ≤ c 0 from a 0],
            by dsimp; linarith [show c 0 ≤ 1 from b 0]⟩
        · exact ⟨by dsimp; linarith [show -1 ≤ c 1 from a 1],
            by dsimp; linarith [show c 1 ≤ 1 from b 1]⟩
      · exact ⟨by linarith [show -2 ≤ c 2 from a 2], by linarith [show c 2 ≤ -2 from b 2]⟩
    · refine ⟨cupMap x, ?_, Prod.ext (hev x hx).symm (Subsingleton.elim _ _)⟩
      have hu := abs_lt.1 hx.2.1
      have h1 := abs_lt.1 hx.2.2
      constructor <;> intro i <;> fin_cases i
      exacts [hu.1.le, h1.1.le, le_rfl, hu.2.le, h1.2.le, le_rfl]
  · let G : SpacePoint cupCell.dim → SpacePoint (square 0).dim := fun x =>
      (cupMap x, ExtSimplex.map (OrderHom.const (Fin (0 + 1)) (0 : Fin (0 + 1))) x.2)
    have hG : Continuous G := by
      refine (continuous_pi fun i => ?_).prodMk
        ((ExtSimplex.continuous_map _).comp continuous_snd)
      fin_cases i <;> simp [cupMap] <;> fun_prop
    convert hLc.inter_right (hWc.isClosed.preimage hG) using 1
    ext x
    constructor
    · rintro ⟨hx, hxL, hxW⟩
      rw [hev x hx] at hxW
      exact ⟨hxL, hxW⟩
    · rintro ⟨hxL, hxW⟩
      have hg := (mem_tubeSpace_square.1 (hW hxW)).1
      have hx : x ∈ cupSet :=
        ⟨(mem_boxFamily_cupCell.1 (hL hxL)) 2, abs_lt.2 (hg 0), abs_lt.2 (hg 1)⟩
      exact ⟨hx, hxL, by rw [hev x hx]; exact hxW⟩

/-- The cup as a tube. -/
def cupTube : TubeMap cupCell (square 0) :=
  ⟨(OrderHom.const _ 0, cupSet, cupSet.indicator cupMap), isTubeMap_cup⟩

/-- The cup. -/
def cupPicture : FramedPictureCell.mk cupCell ⟶ FramedPictureCell.mk (square 0) :=
  ⟨⟨(cupTube, 1, cupSet.indicator fun x (s : unitInterval) => cupFrame x s), by
    dsimp only [IsFraming]
    refine ⟨fun x hx t => congrFun (indicator_of_notMem (s := cupSet) hx _) t, ?_, fun x hx => ?_,
      fun x hx t ht => ?_, fun x hx => ?_⟩
    · refine ContinuousOn.congr
        (f := fun z : SpacePoint cupCell.dim × unitInterval => cupFrame z.1 z.2)
        (Continuous.continuousOn ?_) fun z hz =>
          congrFun (indicator_of_mem (s := cupSet) hz.1 _) z.2
      refine continuous_matrix fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [cupFrame] <;> fun_prop
    · rw [indicator_of_mem (s := cupSet) hx, Set.Icc.coe_zero]
      exact (spaceJacobian_cup hx).symm
    · rw [indicator_of_mem (s := cupSet) hx]
      have ht0 : (0 : ℝ) < t := ht
      have ht1 := t.2.2
      simp only [cupFrame, Matrix.det_fin_three]
      simp
      set P := (1 - (t : ℝ)) * (200 * x.1 0) + t
      set Q := (1 - (t : ℝ)) * 25
      have hR : 0 < (1 - (t : ℝ)) * 100 + t := by linarith
      have hPQ : 0 < P ^ 2 + Q ^ 2 := by
        rcases ht1.lt_or_eq with h | h
        · have : 0 < Q := by positivity
          positivity
        · have : P = 1 := by simp [P, h]
          rw [this]
          positivity
      nlinarith [mul_pos (mul_pos hR ht0) hPQ]
    · rw [indicator_of_mem (s := cupSet) hx]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [cupFrame, rotationMatrix]⟩, rfl⟩

/-- The gap of the cell of the cup at one of its intervals of heights. -/
abbrev cupShape (j : Fin 2) : Shape 0 :=
  Shape.ofCorners cupCell 0 (fun _ => 0) (fun _ => Fin.last _) (fun _ => Nat.zero_lt_one) j

/-- The cup at one of its intervals of heights. -/
abbrev cupSlice (j : Fin 2) :
    FramedPictureCell.mk (cupShape j).cell ⟶ FramedPictureCell.mk (square 0) :=
  BoxCell.toFramed.map (Shape.cornerOperator cupCell 0 (fun _ => 0) (fun _ => Fin.last _)
    (fun _ => Nat.zero_lt_one) j) ≫ cupPicture

/-- The gap at an interval of heights is that of the square. -/
theorem gap_cupShape (j : Fin 2) (i : Fin 2) (s : ExtSimplex 0) :
    (cupShape j).gapLo i s = -1 ∧ (cupShape j).gapHi i s = 1 := by
  have hPQ : ∀ i : Fin 2, (0 : Fin (cupCell.len i.castSucc + 1)) < Fin.last _ :=
    fun _ => Nat.zero_lt_one
  have e0 : ((Shape.cornerIndex cupCell (fun _ => 0) (fun _ => Fin.last _) hPQ j i.castSucc 0 :
      Fin 2) : ℕ) = 0 := by
    fin_cases i <;> rfl
  have e1 : ((Shape.cornerIndex cupCell (fun _ => 0) (fun _ => Fin.last _) hPQ j i.castSucc
      (Fin.last (squareLen i.castSucc)) : Fin 2) : ℕ) = 1 := by
    fin_cases i <;> rfl
  change 4 * (((Shape.cornerIndex cupCell _ _ hPQ j i.castSucc 0 : Fin 2) : ℕ) : ℝ) - 1 = -1 ∧
    4 * (((Shape.cornerIndex cupCell _ _ hPQ j i.castSucc
      (Fin.last (squareLen i.castSucc)) : Fin 2) : ℕ) : ℝ) - 3 = 1
  rw [e0, e1]
  norm_num

/-- The point over a horizontal point at the middle of an interval of heights. -/
theorem middlePoint_cupShape (j : Fin 2) (y : Fin 2 → ℝ) :
    (cupShape j).middlePoint y =
      (Fin.snoc y (4 * ((j : ℕ) : ℝ) - 2), ExtSimplex.vertex 0) := by
  have hmid : (cupShape j).middle = 4 * ((j : ℕ) : ℝ) - 2 := by
    change (4 * ((j : ℕ) : ℝ) - 3 + (4 * ((j : ℕ) : ℝ) - 1)) / 2 = _
    ring
  rw [(cupShape j).middlePoint_eq, hmid, show (cupShape j).stretch y = y from funext fun i => by
    simp only [Shape.stretch, (gap_cupShape j i _).1, (gap_cupShape j i _).2]
    ring]

/-- The inclusion of an interval of heights fixes the points. -/
theorem cornerOperator_cup_target (j : Fin 2) (x : SpacePoint 0) :
    ((x.1, ExtSimplex.map (Shape.cornerOperator cupCell 0 (fun _ => 0) (fun _ => Fin.last _)
      (fun _ => Nat.zero_lt_one) j).1.1 x.2) : SpacePoint 0) = x :=
  Prod.ext rfl (Subsingleton.elim _ _)

/-- The horizontal points of the sheets of the cup at an interval of heights. -/
theorem mem_cupSlice_iff (j : Fin 2) {y : Fin 2 → ℝ} :
    y ∈ (FlatSheets.straighten (cupSlice j)).U ↔
      |100 * (y 0 ^ 2 + (4 * ((j : ℕ) : ℝ) - 2) / 4)| < 1 ∧ |100 * y 1| < 1 := by
  have hx0 := cornerOperator_cup_target j
  have hset : (cupShape j).middlePoint y ∈ cupSet ↔
      |100 * (y 0 ^ 2 + (4 * ((j : ℕ) : ℝ) - 2) / 4)| < 1 ∧ |100 * y 1| < 1 := by
    refine (iff_of_eq (congrArg (· ∈ cupSet) (middlePoint_cupShape j y))).trans
      ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    change (4 * ((j : ℕ) : ℝ) - 2) ∈ Ioo (-3 : ℝ) 3
    fin_cases j <;> norm_num
  refine (mem_operator_comp _ cupPicture).trans ⟨fun h => hset.1
    ((congrArg (· ∈ cupSet) (hx0 _)).mp h.2.2), fun h => ?_⟩
  have hy : (cupShape j).middlePoint y ∈ cupSet := hset.2 h
  refine ⟨(cupShape j).middlePoint_image_subset ⟨y, ?_, rfl⟩,
    (congrArg (· ∈ cupCell.tubeSpace) (hx0 _)).mpr (cupSet_subset hy),
    (congrArg (· ∈ cupSet) (hx0 _)).mpr hy⟩
  obtain ⟨h0, h1⟩ := h
  rw [abs_lt] at h0 h1
  have hj : (-2 : ℝ) ≤ 4 * ((j : ℕ) : ℝ) - 2 := by fin_cases j <;> norm_num
  constructor <;> intro i <;> fin_cases i
  · change -1 ≤ y 0
    nlinarith
  · change -1 ≤ y 1
    linarith
  · change y 0 ≤ 1
    nlinarith
  · change y 1 ≤ 1
    linarith

/-- The map of the lower sheets of the cup. -/
theorem cupSlice_φ {y : Fin 2 → ℝ} (hy : y ∈ (FlatSheets.straighten (cupSlice 0)).U) :
    (FlatSheets.straighten (cupSlice 0)).φ y = ![100 * (y 0 ^ 2 - 1 / 2), 100 * y 1] := by
  have hz := ((mem_operator_comp _ cupPicture).1 hy).2.2
  funext i
  refine (congrFun (operator_comp_apply _ cupPicture hy).1 i.castSucc).trans ?_
  refine (congrFun (indicator_of_mem (s := cupSet) hz cupMap) _).trans ?_
  refine (congrArg (fun z => cupMap z i.castSucc)
    ((cornerOperator_cup_target 0 _).trans (middlePoint_cupShape 0 y))).trans ?_
  fin_cases i <;> simp [cupMap, Fin.snoc]
  ring

/-- The orientations of the lower sheets of the cup. -/
theorem det_jacobian_cupSlice {y : Fin 2 → ℝ}
    (hy : y ∈ (FlatSheets.straighten (cupSlice 0)).U) :
    ((FlatSheets.straighten (cupSlice 0)).jacobian y).det = 20000 * y 0 := by
  have hz := ((mem_operator_comp _ cupPicture).1 hy).2.2
  have hF : (cupSlice 0).1.frame ((cupShape 0).middlePoint y) 0 =
      !![200 * y 0, 0, 25; 0, 100, 0; 0, 0, 0] := by
    refine ((operator_comp_apply _ cupPicture hy).2 0).trans
      (((congrFun (indicator_of_mem (s := cupSet) hz fun x (s : unitInterval) => cupFrame x s)
        0).trans (congrArg (cupFrame · ((0 : unitInterval) : ℝ))
          ((cornerOperator_cup_target 0 _).trans (middlePoint_cupShape 0 y)))).trans ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cupFrame]
  have hM : (cupShape 0).stretchMatrix = 1 := by
    ext i j
    simp [Shape.stretchMatrix, Matrix.diagonal_apply, Matrix.one_apply, (gap_cupShape 0 i _).1,
      (gap_cupShape 0 i _).2]
  change (((cupSlice 0).1.frame ((cupShape 0).middlePoint y) 0 *
    blockMatrix ((1 - ((0 : unitInterval) : ℝ)) • (cupShape 0).stretchMatrix +
      ((0 : unitInterval) : ℝ) • 1) ((0 : unitInterval) : ℝ)).submatrix
        Fin.castSucc Fin.castSucc).det = _
  rw [hF, hM, Matrix.det_fin_two]
  simp [blockMatrix]
  ring

namespace GroupExample

variable {A : Type} [AddCommGroup A]

/-- Linear data have the element zero under a natural family that vanishes at the identity. -/
theorem IsNatural.linearValue_zero {δ : Family A (square 0)} (h : IsNatural δ)
    (h1 : ∀ P Q, (δ (square 0) (𝟙 _)).1 P Q = 0) (a : LinearFrame) :
    squareValue δ a.sheets = 0 := by
  let D := fun j => FlatSheets.straighten (cupSlice j)
  have hval : ∀ j, squareValue δ (D j) =
      (δ cupCell cupPicture).1 (fun _ => 0) (fun _ => Fin.last _) := fun j =>
    (h.squareValue_straighten (C := cupShape j) (cupSlice j)).trans
      (h.value_ofCorners (J := cupCell) 0 (fun _ => 0) (fun _ => Fin.last _)
        (fun _ => Nat.zero_lt_one) j cupPicture)
  have htop : squareValue δ (D 1) = 0 := by
    refine h.squareValue_eq_zero_of_U_eq_empty _ (eq_empty_iff_forall_notMem.2 fun y hy => ?_)
    have hu := abs_lt.1 ((mem_cupSlice_iff 1).1 hy).1
    norm_num at hu
    nlinarith [hu.2, sq_nonneg (y 0)]
  have hne : ∀ y ∈ (D 0).U, 1 / 2 < |y 0 - 0| := fun y hy => by
    have hu := abs_lt.1 ((mem_cupSlice_iff 0).1 hy).1
    norm_num at hu
    rw [sub_zero]
    by_contra hh
    nlinarith [abs_le.1 (le_of_not_gt hh)]
  have hsub : ∀ y ∈ (D 0).U, y 0 ≠ 0 := fun y hy h0 => by
    have := hne y hy
    rw [h0] at this
    norm_num at this
  have hl : IsOpen ((D 0).U \ {x | x 0 < (0 : ℝ)}) := by
    convert (D 0).isOpen.inter (isOpen_lt continuous_const (continuous_apply (0 : Fin 2)) :
      IsOpen {x : Fin 2 → ℝ | (0 : ℝ) < x 0}) using 1
    ext y
    exact and_congr_right fun hy =>
      not_lt.trans ⟨fun h => lt_of_le_of_ne h (hsub y hy).symm, le_of_lt⟩
  have hr : IsOpen ((D 0).U \ {x | (0 : ℝ) < x 0}) := by
    convert (D 0).isOpen.inter (isOpen_lt (continuous_apply (0 : Fin 2)) continuous_const :
      IsOpen {x : Fin 2 → ℝ | x 0 < (0 : ℝ)}) using 1
    ext y
    exact and_congr_right fun hy =>
      not_lt.trans ⟨fun h => lt_of_le_of_ne h (hsub y hy), le_of_lt⟩
  let Dl := (D 0).restrict _ (isOpen_lt (continuous_apply _) continuous_const) hl
  let Dr := (D 0).restrict _ (isOpen_lt continuous_const (continuous_apply _)) hr
  have hsum : squareValue δ Dl + squareValue δ Dr = 0 :=
    (h.squareValue_eq_add (D 0) ⟨0, 0, 1 / 2, by norm_num, by norm_num, by norm_num⟩ hne hl
      hr).symm.trans ((hval 0).trans ((hval 1).symm.trans htop))
  have hmem : ∀ c : ℝ, c ^ 2 = 1 / 2 → (![c, 0] : Fin 2 → ℝ) ∈ (D 0).U ∧ (D 0).φ ![c, 0] = 0 :=
    fun c hc => by
    have hy : (![c, 0] : Fin 2 → ℝ) ∈ (D 0).U :=
      (mem_cupSlice_iff 0).2 (by norm_num [hc])
    refine ⟨hy, (cupSlice_φ hy).trans (funext fun i => ?_)⟩
    fin_cases i <;> simp [hc]
  have huniq : ∀ y ∈ (D 0).U, (D 0).φ y = 0 → y 0 ^ 2 = 1 / 2 ∧ y 1 = 0 := fun y hy h0 => by
    have e0 := congrFun ((cupSlice_φ hy).symm.trans h0) 0
    have e1 := congrFun ((cupSlice_φ hy).symm.trans h0) 1
    simp at e0 e1
    exact ⟨by linarith, e1⟩
  set c := Real.sqrt (1 / 2)
  have hc : c ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hc' : (-c) ^ 2 = 1 / 2 := by rw [neg_sq, hc]
  have hc0 : 0 < c := Real.sqrt_pos.2 (by norm_num)
  obtain ⟨b, hb, hbd⟩ := h.exists_linearValue Dl (p := ![-c, 0])
    ⟨(hmem _ hc').1, show -c < 0 by linarith⟩ (hmem _ hc').2 fun y hy h0 => by
      obtain ⟨e0, e1⟩ := huniq y hy.1 h0
      have hyn : y 0 < 0 := hy.2
      funext i
      fin_cases i
      · change y 0 = -c
        nlinarith
      · exact e1
  obtain ⟨b', hb', hbd'⟩ := h.exists_linearValue Dr (p := ![c, 0])
    ⟨(hmem _ hc).1, show 0 < c from hc0⟩ (hmem _ hc).2 fun y hy h0 => by
      obtain ⟨e0, e1⟩ := huniq y hy.1 h0
      have hyp : 0 < y 0 := hy.2
      funext i
      fin_cases i
      · change y 0 = c
        nlinarith
      · exact e1
  replace hbd : 0 < b.map.det * (20000 * -c) :=
    (congrArg (0 < b.map.det * ·) (det_jacobian_cupSlice (hmem _ hc').1)).mp hbd
  replace hbd' : 0 < b'.map.det * (20000 * c) :=
    (congrArg (0 < b'.map.det * ·) (det_jacobian_cupSlice (hmem _ hc).1)).mp hbd'
  have hb0 : b.map.det < 0 := by nlinarith
  have hb0' : 0 < b'.map.det := by nlinarith
  rw [hb, hb', h.linearValue_eq_zero h1 hb0', add_zero] at hsum
  rcases a.small.det_ne_zero.lt_or_gt with ha | ha
  · rw [h.linearValue_congr (b := b) (mul_pos_of_neg_of_neg ha hb0), hsum]
  · exact h.linearValue_eq_zero h1 ha

end GroupExample

end HigherFusion

end
