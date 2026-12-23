import Canon.Lemmas.HigherFusion.Ribbon.Examples.Corners

/-!
# Cutting flat pictures

Flat data without strands over a strip across the gap form a picture out of a cell with a third
interval in that direction.  The label of the whole box is the sum of those of its two parts, so
the value of a natural family is the sum of the values of the data on either side, and it is zero
on the empty picture.

## Main definitions and results

* `HigherFusion.FlatSheets.restrict`: the data over a part of the set that splits off.
* `HigherFusion.Strip`: the strips.
* `HigherFusion.GroupExample.IsNatural.squareValue_eq_add`: additivity.
* `HigherFusion.GroupExample.IsNatural.squareValue_eq_zero_of_U_eq_empty`: the empty picture.
-/

open Set Filter Topology CategoryTheory HigherBord
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

variable {K : Cell}

/-- Flat data over a part of their set that splits off. -/
def FlatSheets.restrict (D : FlatSheets K) (V : Set (Fin 2 → ℝ)) (hV : IsOpen V)
    (hV' : IsOpen (D.U \ V)) : FlatSheets K where
  vertex := D.vertex
  U := D.U ∩ V
  φ := D.φ
  height := D.height
  frame := D.frame
  isOpen := D.isOpen.inter hV
  mem_gap x hx := D.mem_gap x hx.1
  mem_tubeSpace x hx := D.mem_tubeSpace x hx.1
  inSlab x hx := D.inSlab x hx.1
  exists_bounds := by
    obtain ⟨lo, hi, hlo, hhi, h⟩ := D.exists_bounds
    exact ⟨lo, hi, hlo, hhi, fun x hx => h x hx.1⟩
  smooth := D.smooth.mono inter_subset_left
  smooth_height := D.smooth_height.mono inter_subset_left
  continuous_frame := D.continuous_frame.mono (prod_mono inter_subset_left le_rfl)
  deriv x hx := D.deriv x hx.1
  det_pos x hx := D.det_pos x hx.1
  frame_one x hx := D.frame_one x hx.1
  proper W hW hWc := by
    convert (D.proper W hW hWc).inter_right hV'.isClosed_compl using 1
    ext x
    simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff, mem_ofPred_eq]
    tauto

/-- A strip across the gap of the square, with the direction, the middle and half the width. -/
structure Strip where
  /-- The direction across the strip. -/
  dir : Fin 2
  /-- The middle. -/
  middle : ℝ
  /-- Half the width. -/
  width : ℝ
  width_pos : 0 < width
  lt_sub : -1 < middle - width
  add_lt : middle + width < 1

namespace Strip

variable (S : Strip)

/-- The numbers of intervals of the cell of a strip. -/
def len (d : Fin 3) : ℕ := if d = S.dir.castSucc then 2 else squareLen d

/-- The intervals of the cell of a strip: those of the square and the strip. -/
def intervals (d : Fin 3) : IntSimplex (S.len d) 0 where
  a n _ := if d = S.dir.castSucc ∧ (n : ℕ) = 1 then S.middle - S.width
    else if (n : ℕ) = 0 then -3 else 1
  b n _ := if d = S.dir.castSucc ∧ (n : ℕ) = 1 then S.middle + S.width
    else if (n : ℕ) = 0 then -1 else 3
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt n _ := by
    have := S.width_pos
    split_ifs <;> linarith
  a_mono n n' h _ := by
    have := S.width_pos
    have := S.lt_sub
    have := S.add_lt
    have h' : (n : ℕ) ≤ (n' : ℕ) := h
    by_cases hd : d = S.dir.castSucc <;> simp only [hd, true_and, false_and, if_false] <;>
      split_ifs <;> first | linarith | omega
  b_mono n n' h _ := by
    have := S.width_pos
    have := S.lt_sub
    have := S.add_lt
    have h' : (n : ℕ) ≤ (n' : ℕ) := h
    by_cases hd : d = S.dir.castSucc <;> simp only [hd, true_and, false_and, if_false] <;>
      split_ifs <;> first | linarith | omega

/-- There is one interval in the last direction. -/
theorem len_two : S.len 2 = 0 :=
  if_neg (Fin.castSucc_lt_last S.dir).ne'

/-- In the first two directions there are two intervals or three. -/
theorem len_castSucc (i : Fin 2) : S.len i.castSucc = if i = S.dir then 2 else 1 := by
  by_cases hi : i = S.dir
  · simp [len, hi]
  · rw [len, if_neg fun e => hi (Fin.castSucc_injective _ e), if_neg hi]
    fin_cases i <;> rfl

/-- The intervals follow one another. -/
theorem separated (d : Fin 3) (n n' : Fin (S.len d + 1)) (h : n < n') (s : ExtSimplex 0) :
    (S.intervals d).b n s < (S.intervals d).a n' s := by
  have h' : (n : ℕ) < (n' : ℕ) := h
  have hn' : (n' : ℕ) < S.len d + 1 := n'.2
  have := S.width_pos
  have := S.lt_sub
  have := S.add_lt
  induction d using Fin.lastCases with
  | last =>
    have : S.len (Fin.last 2) = 0 := S.len_two
    omega
  | cast i =>
    have hl := S.len_castSucc i
    simp only [intervals, Fin.castSucc_inj]
    rcases eq_or_ne i S.dir with rfl | hi
    · simp only [if_true, true_and] at hl ⊢
      split_ifs <;> first | linarith | omega
    · simp only [hi, if_false, false_and] at hl ⊢
      split_ifs <;> first | linarith | omega

/-- The first interval. -/
theorem first (d : Fin 3) (s : ExtSimplex 0) :
    (S.intervals d).a 0 s = -3 ∧ (S.intervals d).b 0 s = -1 := by
  simp [intervals]

/-- The last interval across the gap. -/
theorem last (i : Fin 2) (s : ExtSimplex 0) :
    (S.intervals i.castSucc).a (Fin.last _) s = 1 ∧
      (S.intervals i.castSucc).b (Fin.last _) s = 3 := by
  simp only [intervals, Fin.val_last, len_castSucc, Fin.castSucc_inj]
  by_cases hi : i = S.dir <;> simp [hi]

/-- The interval of the strip. -/
theorem strip (n : Fin (S.len S.dir.castSucc + 1)) (hn : (n : ℕ) = 1) (s : ExtSimplex 0) :
    (S.intervals S.dir.castSucc).a n s = S.middle - S.width ∧
      (S.intervals S.dir.castSucc).b n s = S.middle + S.width := by
  simp [intervals, hn]

/-- The cell of a strip. -/
abbrev cell : Cell := ⟨0, S.len, S.intervals, S.separated⟩

/-- The box is that of the square. -/
theorem boxFamily_eq : boxFamily S.cell.I = boxFamily (square 0).I := by
  have h : ∀ (d : Fin 3) (s : ExtSimplex 0), (S.intervals d).a 0 s = ((square 0).I d).a 0 s ∧
      (S.intervals d).b (Fin.last _) s = ((square 0).I d).b (Fin.last _) s := fun d s => by
    refine ⟨(S.first d s).1.trans ?_, ?_⟩
    · change _ = 4 * (((0 : Fin (squareLen d + 1)) : ℕ) : ℝ) - 3
      norm_num
    · induction d using Fin.lastCases with
      | last =>
        change _ = 4 * (((Fin.last (squareLen 2) : Fin (squareLen 2 + 1)) : ℕ) : ℝ) - 1
        have : (Fin.last (S.len (Fin.last 2)) : Fin (S.len (Fin.last 2) + 1)) = 0 :=
          Fin.ext S.len_two
        rw [this, (S.first _ s).2]
        simp [squareLen]
      | cast i =>
        rw [(S.last i s).2]
        change _ = 4 * (((Fin.last (squareLen i.castSucc) : Fin (squareLen i.castSucc + 1)) : ℕ) :
          ℝ) - 1
        fin_cases i <;> norm_num [squareLen]
  ext x
  exact forall_congr' fun d => and_congr (by rw [(h d x.2).1]) (by rw [(h d x.2).2])

/-- The last intervals are those of the square. -/
theorem inSlab_two {x : SpacePoint 0} (h : S.cell.InSlab 2 x) : (square 0).InSlab 2 x := by
  obtain ⟨n, h1, h2⟩ := h
  have hn : n = 0 := Fin.ext (by
    have := n.2
    have : S.cell.len 2 = 0 := S.len_two
    simp only [Fin.val_zero]
    omega)
  subst hn
  change (S.intervals 2).a 0 x.2 ≤ _ at h1
  change _ ≤ (S.intervals 2).b 0 x.2 at h2
  rw [(S.first 2 x.2).1] at h1
  rw [(S.first 2 x.2).2] at h2
  exact inSlab_square ⟨h1, h2⟩

/-- Points of the gap outside the strip are over the strand region. -/
theorem mem_tubeSpace {x : SpacePoint 0} (hx : x ∈ (square 0).tubeSpace)
    (hS : S.width < |x.1 S.dir.castSucc - S.middle|) : x ∈ S.cell.tubeSpace := by
  have hg := mem_tubeSpace_square.1 hx
  have hns : ∀ i : Fin 2, ¬ S.cell.InSlab i.castSucc x := fun i ⟨n, h1, h2⟩ => by
    have hi := hg.1 i
    simp only [Fin.init, mem_Ioo] at hi
    change (S.intervals i.castSucc).a n x.2 ≤ _ at h1
    change _ ≤ (S.intervals i.castSucc).b n x.2 at h2
    simp only [intervals] at h1 h2
    split_ifs at h1 h2 with hd h0
    · obtain rfl : i = S.dir := Fin.castSucc_injective _ hd.1
      exact absurd (abs_le.2 ⟨by linarith, by linarith⟩) (not_le.2 hS)
    · linarith
    · linarith
  exact ⟨S.boxFamily_eq.ge hx.1, hns 0, hns 1⟩

/-- The indices of the outer intervals. -/
def outer : CellOperator (square 0) S.cell :=
  ⟨(OrderHom.id, fun d =>
    ⟨fun n => if n = 0 then 0 else Fin.last _, fun a b hab => by
      by_cases ha : a = 0
      · simp [ha]
      · have hb : b ≠ 0 := fun e => ha (le_antisymm (e ▸ hab) (Fin.zero_le a))
        simp [ha, hb]⟩), fun d n s => by
    simp only [DFunLike.coe]
    induction d using Fin.lastCases with
    | last =>
      obtain rfl : n = 0 := Fin.ext (by
        have : (n : ℕ) < 0 + 1 := n.2
        simp only [Fin.val_zero]
        omega)
      rw [if_pos rfl]
      change (S.intervals (Fin.last 2)).a 0 _ ≤ _ ∧ _ ≤ (S.intervals (Fin.last 2)).b 0 _
      rw [(S.first _ _).1, (S.first _ _).2]
      change (-3 : ℝ) ≤ 4 * ((0 : ℕ) : ℝ) - 3 ∧ 4 * ((0 : ℕ) : ℝ) - 1 ≤ -1
      norm_num
    | cast i =>
      have hv : (n : ℕ) = 0 ∨ (n : ℕ) = 1 := by
        have := n.2
        have : (square 0).len i.castSucc = 1 := by fin_cases i <;> rfl
        omega
      change _ ≤ 4 * ((n : ℕ) : ℝ) - 3 ∧ 4 * ((n : ℕ) : ℝ) - 1 ≤ _
      rcases hv with hv | hv
      · rw [if_pos (Fin.ext hv)]
        change (S.intervals i.castSucc).a 0 _ ≤ _ ∧ _ ≤ (S.intervals i.castSucc).b 0 _
        rw [(S.first _ _).1, (S.first _ _).2, hv]
        norm_num
      · rw [if_neg fun e => by simp [e] at hv]
        change (S.intervals i.castSucc).a (Fin.last _) _ ≤ _ ∧
          _ ≤ (S.intervals i.castSucc).b (Fin.last _) _
        rw [(S.last _ _).1, (S.last _ _).2, hv]
        norm_num⟩

end Strip

namespace GroupExample

variable {A : Type} [AddCommGroup A]

/-- The data over a side of a strip have the label of the box of that side. -/
theorem IsNatural.squareValue_restrict_eq {δ : Family A K} (h : IsNatural δ) (D : FlatSheets K)
    (S : Strip) (g : FramedPictureCell.mk S.cell ⟶ FramedPictureCell.mk K)
    (hg : g.1.tube.U = D.picture.1.tube.U) (hgψ : g.1.tube.ψ = D.picture.1.tube.ψ)
    (hgF : g.1.frame = D.picture.1.frame) (hgp : g.1.tube.param = D.picture.1.tube.param)
    (V : Set (Fin 2 → ℝ)) (hV : IsOpen V) (hV' : IsOpen (D.U \ V))
    (P Q : ∀ i : Fin 2, Fin (S.len i.castSucc + 1)) (hPQ : ∀ i, P i < Q i)
    (hlo : ∀ i s, -1 ≤ (S.intervals i.castSucc).b (P i) s)
    (hhi : ∀ i s, (S.intervals i.castSucc).a (Q i) s ≤ 1)
    (hgap : ∀ x ∈ D.U, x ∈ V ↔ ∀ i, x i ∈ Ioo
      ((S.intervals i.castSucc).b (P i) (ExtSimplex.vertex 0))
      ((S.intervals i.castSucc).a (Q i) (ExtSimplex.vertex 0))) :
    squareValue δ (D.restrict V hV hV') = (δ S.cell g).1 P Q := by
  let C := Shape.ofCorners S.cell 0 P Q hPQ 0
  have hlast : ∀ i : Fin 2,
      (Fin.last (squareLen i.castSucc) : Fin (squareLen i.castSucc + 1)) ≠ 0 := by
    intro i
    fin_cases i <;> decide
  have hC : ∀ i s, C.gapLo i s = (S.intervals i.castSucc).b (P i) (ExtSimplex.vertex 0) ∧
      C.gapHi i s = (S.intervals i.castSucc).a (Q i) (ExtSimplex.vertex 0) := fun i s => by
    constructor
    · change (S.intervals i.castSucc).b (Shape.cornerIndex S.cell P Q hPQ 0 i.castSucc 0)
        (ExtSimplex.vertex 0) = _
      simp only [Shape.cornerIndex, Fin.lastCases_castSucc, DFunLike.coe, ↓reduceIte]
    · change (S.intervals i.castSucc).a
        (Shape.cornerIndex S.cell P Q hPQ 0 i.castSucc (Fin.last _)) (ExtSimplex.vertex 0) = _
      simp only [Shape.cornerIndex, Fin.lastCases_castSucc, DFunLike.coe, if_neg (hlast i)]
  have hh : ∀ s, Shape.standard.bottom s = C.bottom s ∧ Shape.standard.top s = C.top s := fun s =>
    ⟨(Shape.heights_standard s).1.trans (S.first 2 (ExtSimplex.vertex 0)).1.symm,
      (Shape.heights_standard s).2.trans (S.first 2 (ExtSimplex.vertex 0)).2.symm⟩
  have hsub : ∀ i s, Shape.standard.gapLo i s ≤ C.gapLo i s ∧
      C.gapHi i s ≤ Shape.standard.gapHi i s := fun i s => by
    rw [(Shape.gap_standard i s).1, (Shape.gap_standard i s).2, (hC i s).1, (hC i s).2]
    exact ⟨hlo i _, hhi i _⟩
  let M := Move.inclusion Shape.standard C hsub
  let e := Shape.cornerOperator S.cell 0 P Q hPQ 0
  have hM := Move.inclusion_apply hsub (fun s => (hh s).1) (fun s => (hh s).2)
  have hwin : ∀ x : SpacePoint 0, x ∈ M.window ↔
      (∀ i : Fin 2, x.1 i.castSucc ∈ Ioo
        ((S.intervals i.castSucc).b (P i) (ExtSimplex.vertex 0))
        ((S.intervals i.castSucc).a (Q i) (ExtSimplex.vertex 0))) ∧
        x.1 2 ∈ Ioo (-3 : ℝ) (-1) := fun x => by
    change (∀ i : Fin 2, _ ∈ Ioo (C.gapLo i x.2) (C.gapHi i x.2)) ∧
      _ ∈ Ioo (Shape.standard.bottom x.2) (Shape.standard.top x.2) ↔ _
    simp only [fun i s => (hC i s).1, fun i s => (hC i s).2, (Shape.heights_standard _).1,
      (Shape.heights_standard _).2]
  have hx0 : ∀ x : SpacePoint 0, ((x.1, ExtSimplex.map e.1.1 x.2) : SpacePoint 0) = x := fun x =>
    Prod.ext rfl (Subsingleton.elim _ _)
  have hT : ∀ x ∈ M.window, M.picture.1.tube.toTarget x = x := fun x hx =>
    Prod.ext ((M.picture_ψ hx).trans (hM x).1) (Subsingleton.elim _ _)
  have hU : (M.picture ≫ BoxCell.toFramed.map e ≫ g).1.tube.U =
      (D.restrict V hV hV').picture.1.tube.U := by
    ext x
    change x ∈ M.window ∧ M.picture.1.tube.toTarget x ∈
      (BoxCell.toFramed.map e ≫ g).1.tube.U ↔ _
    constructor
    · rintro ⟨hx, hy⟩
      rw [hT x hx] at hy
      have hy' := ((mem_operator_comp e g).1 hy).2.2
      rw [hx0, hg] at hy'
      exact ⟨⟨⟨hy'.1.1, (hgap _ hy'.1.1).2 ((hwin x).1 hx).1⟩, trivial⟩, hy'.2⟩
    · rintro ⟨⟨⟨hx, hxV⟩, -⟩, hz⟩
      have hxw : x ∈ M.window := (hwin x).2 ⟨(hgap _ hx).1 hxV, hz⟩
      have hxg : x ∈ g.1.tube.U := hg ▸ (⟨⟨hx, trivial⟩, hz⟩ : x ∈ D.picture.1.tube.U)
      refine ⟨hxw, ?_⟩
      rw [hT x hxw]
      refine (mem_operator_comp e g).2 ⟨?_, ?_, ?_⟩
      · have := M.affine_mem hxw
        rw [(hM x).1, show ExtSimplex.vertex 0 = x.2 from Subsingleton.elim _ _] at this
        exact this.1
      · rw [hx0]
        exact g.1.tube.subset hxg
      · rw [hx0]
        exact hxg
  have hcomp : M.picture ≫ BoxCell.toFramed.map e ≫ g = (D.restrict V hV hV').picture := by
    have hD : ∀ x ∈ (D.restrict V hV hV').picture.1.tube.U, x ∈ D.picture.1.tube.U := fun x hx =>
      ⟨⟨hx.1.1.1, trivial⟩, hx.2⟩
    refine FramedPictureCell.hom_ext_of_eqOn
      (OrderHom.ext _ _ (funext fun i => ?_)) hU (fun x hx => ?_) fun x hx t => ?_
    · exact DFunLike.congr_fun hgp 0
    · obtain ⟨h1, h2⟩ := (show x ∈ TubeMap.compSet _ _ from hU.ge hx)
      refine (TubeMap.compMap_of_mem _ _ ⟨h1, h2⟩).trans ?_
      refine ((operator_comp_apply e g h2).1).trans ?_
      rw [hx0, hT x h1, hgψ]
      exact (D.constFamily.picture_ψ _ _ (hD x hx)).trans
        ((D.restrict V hV hV').constFamily.picture_ψ _ _ hx).symm
    · obtain ⟨h1, h2⟩ := (show x ∈ TubeMap.compSet _ _ from hU.ge hx)
      refine (Picture.compFrame_of_mem _ _ ⟨h1, h2⟩ t).trans ?_
      refine (congrArg₂ (· * ·) ((operator_comp_apply e g h2).2 t)
        ((M.picture_frame h1 t).trans ((hM x).2 t))).trans ((mul_one _).trans ?_)
      rw [hx0, hT x h1, hgF]
      exact (D.constFamily.picture_frame _ _ (hD x hx) t).trans
        ((D.restrict V hV hV').constFamily.picture_frame _ _ hx t).symm
  rw [h.value_move_standard M _ hcomp]
  exact h.value_ofCorners 0 P Q hPQ 0 g

/-- Strands on either side of a strip: the element is the sum of those of the two sides. -/
theorem IsNatural.squareValue_eq_add {δ : Family A K} (h : IsNatural δ) (D : FlatSheets K)
    (S : Strip) (hS : ∀ x ∈ D.U, S.width < |x S.dir - S.middle|)
    (hl : IsOpen (D.U \ {x | x S.dir < S.middle})) (hr : IsOpen (D.U \ {x | S.middle < x S.dir})) :
    squareValue δ D =
      squareValue δ (D.restrict _ (isOpen_lt (continuous_apply _) continuous_const) hl) +
        squareValue δ (D.restrict _ (isOpen_lt continuous_const (continuous_apply _)) hr) := by
  have hsub : D.picture.1.tube.U ⊆ S.cell.tubeSpace := fun x hx =>
    S.mem_tubeSpace (D.picture.1.tube.subset hx) (hS _ hx.1.1)
  let g : FramedPictureCell.mk S.cell ⟶ FramedPictureCell.mk K :=
    transferPicture (I' := ⟨S.intervals, S.separated⟩) D.picture S.boxFamily_eq hsub
      fun x _ hx => S.inSlab_two hx
  have hx0 : ∀ x : SpacePoint 0,
      ((x.1, ExtSimplex.map S.outer.1.1 x.2) : SpacePoint 0) = x := fun x =>
    Prod.ext rfl (Subsingleton.elim _ _)
  have hU : (BoxCell.toFramed.map S.outer ≫ g).1.tube.U = D.picture.1.tube.U := by
    ext x
    refine (mem_operator_comp S.outer g).trans ⟨fun hx => ?_, fun hx => ?_⟩
    · exact (congrArg (· ∈ g.1.tube.U) (hx0 x)).mp hx.2.2
    · exact ⟨(D.picture.1.tube.subset hx).1,
        (congrArg (· ∈ S.cell.tubeSpace) (hx0 x)).mpr (hsub hx),
        (congrArg (· ∈ g.1.tube.U) (hx0 x)).mpr hx⟩
  have houter : BoxCell.toFramed.map S.outer ≫ g = D.picture := by
    refine FramedPictureCell.hom_ext_of_eqOn
      (OrderHom.ext _ _ (funext fun _ => rfl)) hU (fun x hx => ?_) fun x hx t => ?_
    · exact (operator_comp_apply S.outer g (hU.ge hx)).1.trans
        (congrArg D.picture.1.tube.ψ (hx0 x))
    · exact ((operator_comp_apply S.outer g (hU.ge hx)).2 t).trans
        (congrArg (fun y => D.picture.1.frame y t) (hx0 x))
  let P₀ : ∀ i : Fin 2, Fin (S.len i.castSucc + 1) := fun _ => 0
  let Q₀ : ∀ i : Fin 2, Fin (S.len i.castSucc + 1) := fun _ => Fin.last _
  let one : Fin (S.len S.dir.castSucc + 1) := ⟨1, by simp [Strip.len]⟩
  have hone : (one : ℕ) = 1 := rfl
  have hlen : ∀ i : Fin 2, (0 : Fin (S.len i.castSucc + 1)) < Fin.last _ := fun i => by
    change (0 : ℕ) < S.len i.castSucc
    rw [S.len_castSucc]
    split_ifs <;> omega
  have hwhole : squareValue δ D = (δ S.cell g).1 P₀ Q₀ := by
    rw [squareValue, ← houter]
    refine (h _ _ S.outer g _ _).trans (congrArg₂ (δ S.cell g).1 (funext fun i => ?_)
      (funext fun i => ?_))
    · change (if (0 : Fin (squareLen i.castSucc + 1)) = 0 then
        (0 : Fin (S.len i.castSucc + 1)) else Fin.last _) = 0
      exact if_pos rfl
    · change (if (Fin.last (squareLen i.castSucc) : Fin (squareLen i.castSucc + 1)) = 0 then
        (0 : Fin (S.len i.castSucc + 1)) else Fin.last _) = Fin.last _
      exact if_neg (by fin_cases i <;> decide)
  have hsplit := (δ S.cell g).2.2 S.dir P₀ Q₀ one (Fin.zero_le _) (Fin.le_last _)
  rw [hwhole, hsplit]
  have hP : ∀ i s, (S.intervals i.castSucc).b (P₀ i) s = -1 := fun i s => (S.first _ s).2
  have hQ : ∀ i s, (S.intervals i.castSucc).a (Q₀ i) s = 1 := fun i s => (S.last i s).1
  have hw := S.width_pos
  have h1 := S.lt_sub
  have h2 := S.add_lt
  congr 1
  · refine (h.squareValue_restrict_eq D S g rfl rfl rfl rfl _ _ hl P₀
      (Function.update Q₀ S.dir one) (fun i => ?_) (fun i s => (hP i s).ge) (fun i s => ?_)
      fun x hx => ?_).symm
    · rcases eq_or_ne i S.dir with rfl | hi
      · rw [Function.update_self]
        exact Nat.zero_lt_one
      · rw [Function.update_of_ne hi]
        exact hlen i
    · rcases eq_or_ne i S.dir with rfl | hi
      · rw [Function.update_self, (S.strip one hone s).1]
        linarith
      · rw [Function.update_of_ne hi, hQ]
    · constructor
      · intro hlt i
        have hg := D.mem_gap x hx i
        rcases eq_or_ne i S.dir with rfl | hi
        · rw [Function.update_self, hP, (S.strip one hone _).1]
          have := hS x hx
          rw [abs_of_neg (sub_neg.2 hlt)] at this
          exact ⟨hg.1, by linarith⟩
        · rw [Function.update_of_ne hi, hP, hQ]
          exact hg
      · intro hg
        have := (hg S.dir).2
        rw [Function.update_self, (S.strip one hone _).1] at this
        change x S.dir < S.middle
        linarith
  · refine (h.squareValue_restrict_eq D S g rfl rfl rfl rfl _ _ hr
      (Function.update P₀ S.dir one) Q₀ (fun i => ?_) (fun i s => ?_) (fun i s => (hQ i s).le)
      fun x hx => ?_).symm
    · rcases eq_or_ne i S.dir with rfl | hi
      · rw [Function.update_self]
        change 1 < S.len S.dir.castSucc
        rw [S.len_castSucc, if_pos rfl]
        norm_num
      · rw [Function.update_of_ne hi]
        exact hlen i
    · rcases eq_or_ne i S.dir with rfl | hi
      · rw [Function.update_self, (S.strip one hone s).2]
        linarith
      · rw [Function.update_of_ne hi, hP]
    · constructor
      · intro hlt i
        have hg := D.mem_gap x hx i
        rcases eq_or_ne i S.dir with rfl | hi
        · rw [Function.update_self, hQ, (S.strip one hone _).2]
          have := hS x hx
          rw [abs_of_pos (sub_pos.2 hlt)] at this
          exact ⟨by linarith, hg.2⟩
        · rw [Function.update_of_ne hi, hP, hQ]
          exact hg
      · intro hg
        have := (hg S.dir).1
        rw [Function.update_self, (S.strip one hone _).2] at this
        change S.middle < x S.dir
        linarith

/-- The empty picture has the element zero. -/
theorem IsNatural.squareValue_eq_zero_of_U_eq_empty {δ : Family A K} (h : IsNatural δ)
    (D : FlatSheets K) (hD : D.U = ∅) : squareValue δ D = 0 := by
  have ho : ∀ V : Set (Fin 2 → ℝ), IsOpen (D.U \ V) := fun V => by simp [hD]
  have key : ∀ (V : Set (Fin 2 → ℝ)) (hV : IsOpen V),
      squareValue δ (D.restrict V hV (ho V)) = squareValue δ D := fun V hV =>
    squareValue_congr δ rfl (by simp [FlatSheets.restrict, hD]) (fun _ _ => rfl) (fun _ _ => rfl)
      fun _ _ => rfl
  have := h.squareValue_eq_add D ⟨0, 0, 1 / 2, by norm_num, by norm_num, by norm_num⟩
    (fun x hx => by simp [hD] at hx) (ho _) (ho _)
  rw [key, key] at this
  exact add_eq_left.1 this.symm

end GroupExample

end HigherFusion
