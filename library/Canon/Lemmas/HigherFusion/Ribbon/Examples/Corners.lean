import Canon.Lemmas.HigherFusion.Ribbon.Examples.Moves

/-!
# Cells at the corners of boxes of intervals

At a vertex of the parameters of a cell, two intervals in each of the first two directions and one
in the last form a cell with one gap that includes by an operator.  A natural family of labellings
takes on it the label of the box.  A picture out of a cell is also one out of every cell with the
same dimension and box whose strand region contains its set and whose last intervals lie over its
own.

## Main definitions and results

* `HigherFusion.Shape.standard`: the intervals of the square.
* `HigherFusion.Shape.ofCorners`: the cell at the corners of a box.
* `HigherFusion.GroupExample.IsNatural.value_ofCorners`: its value.
* `HigherFusion.transferPicture`: a picture out of another cell with the same box.
-/

open Set Filter Topology CategoryTheory HigherBord
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

namespace Shape

/-- The intervals of the square. -/
def standard : Shape 0 := ⟨(square 0).2.2.1, (square 0).2.2.2⟩

/-- The gaps of the square. -/
theorem gap_standard (i : Fin 2) (s : ExtSimplex 0) :
    standard.gapLo i s = -1 ∧ standard.gapHi i s = 1 := by
  fin_cases i <;>
    simp [gapLo, gapHi, standard, HigherTangle.standardIntervals, squareLen] <;>
    norm_num

/-- The heights of the square. -/
theorem heights_standard (s : ExtSimplex 0) :
    standard.bottom s = -3 ∧ standard.top s = -1 := by
  simp [bottom, top, standard, HigherTangle.standardIntervals, squareLen]

variable (K : Cell) (k : Fin (K.dim + 1)) (P Q : ∀ i : Fin 2, Fin (K.len i.castSucc + 1))
  (hPQ : ∀ i, P i < Q i) (j : Fin (K.len 2 + 1))

/-- The indices of the intervals at the corners of a box. -/
def cornerIndex : ∀ i : Fin 3, Fin (squareLen i + 1) →o Fin (K.len i + 1) :=
  Fin.lastCases (OrderHom.const _ j) fun i =>
    ⟨fun n => if n = 0 then P i else Q i, fun a b hab => by
      by_cases hb : b = 0
      · obtain rfl : a = 0 := le_antisymm (hb ▸ hab) (Fin.zero_le a)
        simp [hb]
      · by_cases ha : a = 0 <;> simp [ha, hb, (hPQ i).le]⟩

/-- The indices at the corners increase. -/
theorem cornerIndex_lt {i : Fin 3} {n n' : Fin (squareLen i + 1)} (h : n < n') :
    cornerIndex K P Q hPQ j i n < cornerIndex K P Q hPQ j i n' := by
  induction i using Fin.lastCases with
  | last =>
    have : (n' : ℕ) < 0 + 1 := n'.2
    have : (n : ℕ) < (n' : ℕ) := h
    omega
  | cast i =>
    have hn : n = 0 := Fin.ext (by
      have h1 : (n' : ℕ) < 1 + 1 := by
        have := n'.2
        fin_cases i <;> exact this
      have : (n : ℕ) < (n' : ℕ) := h
      simp only [Fin.val_zero]
      omega)
    have hn' : n' ≠ 0 := fun e => Fin.not_lt_zero n (e ▸ h)
    simp only [cornerIndex, Fin.lastCases_castSucc, DFunLike.coe]
    rw [if_pos hn, if_neg hn']
    exact hPQ i

/-- The cell at the corners of a box at a vertex of the parameters. -/
def ofCorners : Shape 0 :=
  ⟨fun i =>
    { a := fun n _ => (K.I i).a (cornerIndex K P Q hPQ j i n) (ExtSimplex.vertex k)
      b := fun n _ => (K.I i).b (cornerIndex K P Q hPQ j i n) (ExtSimplex.vertex k)
      smooth_a := fun _ => ExtSimplex.isSmooth_const _
      smooth_b := fun _ => ExtSimplex.isSmooth_const _
      lt := fun _ _ => (K.I i).lt _ _
      a_mono := fun _ _ h _ => (K.I i).a_mono _ _ ((cornerIndex K P Q hPQ j i).monotone h) _
      b_mono := fun _ _ h _ => (K.I i).b_mono _ _ ((cornerIndex K P Q hPQ j i).monotone h) _ },
    fun i _ _ h _ => K.separated i (cornerIndex_lt K P Q hPQ j h) _⟩

/-- The operator of the corners of a box. -/
def cornerOperator : CellOperator (ofCorners K k P Q hPQ j).cell K :=
  ⟨(OrderHom.const _ k, cornerIndex K P Q hPQ j), fun i n s => by
    rw [map_const_eq_vertex]
    exact ⟨le_rfl, le_rfl⟩⟩

end Shape

/-- A picture out of another cell with the same dimension and box, whose strand region contains
its set and whose last intervals lie over its own. -/
def transferPicture {K : Cell} {l : ℕ} {len len' : Fin 3 → ℕ}
    {I : {I : ∀ i, IntSimplex (len i) l // ∀ i, ∀ j j', j < j' → ∀ s, (I i).b j s < (I i).a j' s}}
    {I' : {I : ∀ i, IntSimplex (len' i) l // ∀ i, ∀ j j', j < j' → ∀ s, (I i).b j s < (I i).a j' s}}
    (f : FramedPictureCell.mk (⟨l, len, I⟩ : Cell) ⟶ FramedPictureCell.mk K)
    (hbox : boxFamily I'.1 = boxFamily I.1)
    (hsub : f.1.tube.U ⊆ Cell.tubeSpace ⟨l, len', I'⟩)
    (hslab : ∀ x ∈ f.1.tube.U, Cell.InSlab ⟨l, len', I'⟩ 2 x → Cell.InSlab ⟨l, len, I⟩ 2 x) :
    FramedPictureCell.mk (⟨l, len', I'⟩ : Cell) ⟶ FramedPictureCell.mk K :=
  ⟨⟨(⟨(f.1.tube.param, f.1.tube.U, f.1.tube.ψ), f.1.tube.isOpen, hsub, f.1.tube.eq_zero,
      f.1.tube.mapsTo, f.1.tube.smooth, f.1.tube.submersion, f.1.tube.det_nonneg,
      f.1.tube.singular, fun x hx h => f.1.tube.cut x hx (hslab x hx h),
      fun L hL => f.1.tube.bounded L (hL.trans hbox.le),
      fun L hL => f.1.tube.proper L (hL.trans hbox.le)⟩, f.1.rot, f.1.frame), f.1.2⟩, f.2⟩

/-- A point of the set of an operator followed by a picture. -/
theorem mem_operator_comp {J J' K : Cell} (e : CellOperator J J')
    (g : FramedPictureCell.mk J' ⟶ FramedPictureCell.mk K) {x : SpacePoint J.dim} :
    x ∈ (BoxCell.toFramed.map e ≫ g).1.tube.U ↔ x ∈ boxFamily J.I ∧
      ((x.1, ExtSimplex.map e.1.1 x.2) : SpacePoint J'.dim) ∈ J'.tubeSpace ∧
      ((x.1, ExtSimplex.map e.1.1 x.2) : SpacePoint J'.dim) ∈ g.1.tube.U := by
  constructor
  · rintro ⟨hx, hg⟩
    change (CellOperator.tube e).toTarget x ∈ g.1.tube.U at hg
    refine ⟨hx.1, hx.2, ?_⟩
    rwa [show (CellOperator.tube e).toTarget x = (x.1, ExtSimplex.map e.1.1 x.2) from
      Prod.ext (indicator_of_mem (f := Prod.fst) hx) rfl] at hg
  · rintro ⟨hb, hJ, hg⟩
    have hx : x ∈ (CellOperator.tube e).U := ⟨hb, hJ⟩
    refine ⟨hx, ?_⟩
    change (CellOperator.tube e).toTarget x ∈ g.1.tube.U
    rwa [show (CellOperator.tube e).toTarget x = (x.1, ExtSimplex.map e.1.1 x.2) from
      Prod.ext (indicator_of_mem (f := Prod.fst) hx) rfl]

/-- An operator followed by a picture has the map and the frames of the picture. -/
theorem operator_comp_apply {J J' K : Cell} (e : CellOperator J J')
    (g : FramedPictureCell.mk J' ⟶ FramedPictureCell.mk K) {x : SpacePoint J.dim}
    (hx : x ∈ (BoxCell.toFramed.map e ≫ g).1.tube.U) :
    (BoxCell.toFramed.map e ≫ g).1.tube.ψ x =
        g.1.tube.ψ (x.1, ExtSimplex.map e.1.1 x.2) ∧
      ∀ t, (BoxCell.toFramed.map e ≫ g).1.frame x t =
        g.1.frame (x.1, ExtSimplex.map e.1.1 x.2) t := by
  have h1 : (CellOperator.tube e).toTarget x = (x.1, ExtSimplex.map e.1.1 x.2) :=
    Prod.ext (indicator_of_mem (f := Prod.fst) hx.1) rfl
  refine ⟨(TubeMap.compMap_of_mem _ _ hx).trans (congrArg g.1.tube.ψ h1), fun t => ?_⟩
  refine (Picture.compFrame_of_mem _ _ hx t).trans ?_
  refine (congrArg₂ (· * ·) (congrArg (fun y => g.1.frame y t) h1)
    (congrFun (indicator_of_mem (s := (CellOperator.tube e).U) hx.1
      (1 : SpacePoint J.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ)) t)).trans (mul_one _)

namespace GroupExample

variable {A : Type} [AddCommGroup A]

/-- A natural family takes at the corners of a box the label of the box. -/
theorem IsNatural.value_ofCorners {K : Cell} {δ : Family A K} (h : IsNatural δ) {J : Cell}
    (k : Fin (J.dim + 1)) (P Q : ∀ i : Fin 2, Fin (J.len i.castSucc + 1)) (hPQ : ∀ i, P i < Q i)
    (j : Fin (J.len 2 + 1)) (f : FramedPictureCell.mk J ⟶ FramedPictureCell.mk K) :
    (δ (Shape.ofCorners J k P Q hPQ j).cell
      (BoxCell.toFramed.map (Shape.cornerOperator J k P Q hPQ j) ≫ f)).1 (fun _ => 0)
        (fun _ => Fin.last _) = (δ J f).1 P Q := by
  refine (h _ _ (Shape.cornerOperator J k P Q hPQ j) f _ _).trans
    (congrArg₂ (δ J f).1 (funext fun i => ?_) (funext fun i => ?_))
  · change Shape.cornerIndex J P Q hPQ j i.castSucc _ = _
    simp only [Shape.cornerIndex, Fin.lastCases_castSucc, DFunLike.coe, ↓reduceIte]
  · change Shape.cornerIndex J P Q hPQ j i.castSucc _ = _
    have : (Fin.last (squareLen i.castSucc) : Fin (squareLen i.castSucc + 1)) ≠ 0 := by
      fin_cases i <;> decide
    simp only [Shape.cornerIndex, Fin.lastCases_castSucc, DFunLike.coe]
    exact if_neg this

/-- The value at a move from the square is the value. -/
theorem IsNatural.value_move_standard {K : Cell} {δ : Family A K} (h : IsNatural δ) {C : Shape 0}
    (M : Move Shape.standard C) (f : FramedPictureCell.mk C.cell ⟶ FramedPictureCell.mk K)
    {D : FlatSheets K} (hD : M.picture ≫ f = D.picture) :
    squareValue δ D = (δ C.cell f).1 (fun _ => 0) (fun _ => Fin.last _) := by
  rw [squareValue, ← hD]
  exact h.moveValue_eq M f

end GroupExample

end HigherFusion
