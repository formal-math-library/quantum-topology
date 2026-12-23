/-
The column of the half slide as operators, with its differentials.
-/
import Canon.Lemmas.FoamCategories.Invariance.SlideSpans

/-!
# The column of the half slide as operators

Beside the idempotent of `F_i ^ (s)`, the column of the window of `p + 1` strands of colour `i`
and one of colour `j` gives operators between the four products of divided powers
`E_j E_i E_i^(p) F_i^(s)`, `E_i E_j E_i^(p) F_i^(s)`, `E_j E_i^(p+1) F_i^(s)` and
`E_i^(p+1) E_j F_i^(s)` (`FoamCat.SlideData.idem`).  Their differentials are cups between the
idempotents (`FoamCat.SlideData.diff`); the crossing and the two projections commute with them
(`FoamCat.SlideData.cross_comm`, `FoamCat.SlideData.projA_comm`,
`FoamCat.SlideData.projB_comm`).
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra MulOpposite

namespace FoamCat

/-- The four products of divided powers of a column. -/
inductive SlideTerm
  /-- `E_j E_i E_i^(p) F_i^(s)` -/
  | srcA
  /-- `E_i E_j E_i^(p) F_i^(s)` -/
  | srcB
  /-- `E_j E_i^(p+1) F_i^(s)` -/
  | lowL
  /-- `E_i^(p+1) E_j F_i^(s)` -/
  | lowW

namespace SlideTerm

/-- The place of the marked strand. -/
def place : SlideTerm → ℕ → ℕ
  | srcA, _ => 0
  | srcB, _ => 1
  | lowL, _ => 0
  | lowW, p => p + 1

/-- The first place of the block. -/
def start : SlideTerm → ℕ
  | srcA => 2
  | srcB => 2
  | lowL => 1
  | lowW => 0

/-- The size of the block. -/
def size : SlideTerm → ℕ → ℕ
  | srcA, p => p
  | srcB, p => p
  | lowL, p => p + 1
  | lowW, p => p + 1

/-- The marked strand is one of `p + 2`. -/
theorem place_le (t : SlideTerm) (p : ℕ) : t.place p ≤ p + 1 := by
  cases t <;> simp [place]

/-- The block lies among `p + 2` strands. -/
theorem start_add_size_le (t : SlideTerm) (p : ℕ) : t.start + t.size p ≤ p + 2 := by
  cases t <;> simp [start, size] <;> omega

/-- The block does not contain the marked strand. -/
theorem place_outside (t : SlideTerm) (p : ℕ) :
    t.place p < t.start ∨ t.start + t.size p ≤ t.place p := by
  cases t <;> simp [start, size, place]

end SlideTerm

namespace IsLinearMarked

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] {b : k} {u : kˣ}
  {P X T : ℕ → A} {n p : ℕ} (h : IsLinearMarked (-(u : k)) b P X T n)

include h

/-- The crossing commutes with the merges of one more strand. -/
theorem merge_cross_corner (hn : p + 3 ≤ n) :
    kIdem P X T 0 2 p * kIdem P X T 0 2 (p + 1) * (cornerColumn b P X T u (p + 1)).cross =
      (cornerColumn b P X T u p).cross * (kIdem P X T 1 2 p * kIdem P X T 1 2 (p + 1)) := by
  have hD : Commute (T 0) (downRun T 2 p) :=
    h.commute_block (cross_mem_blockRing le_rfl (by omega : 0 + 1 < 2)) (downRun_mem X 2 p) le_rfl
      (by omega)
  simp only [cornerColumn]
  rw [h.kIdem_mul_kIdem_succ (by omega) (by omega) (by omega),
    h.kIdem_mul_kIdem_succ (j := 1) (by omega) (by omega) (by omega),
    h.cornerMap_mul (j := 0) (by omega) (by omega) (by omega),
    h.cornerMap_mul (j := 1) (by omega) (by omega) (by omega) (h.crossAB_mul_idB (by omega)),
    ← mul_assoc (MarkedColumn.crossAB P X T p),
    show P 1 * blockIdem X T 2 p = MarkedColumn.idB P X T p from rfl,
    h.crossAB_mul_idB (by omega)]
  · congr 1
    rw [MarkedColumn.crossAB, ← mul_assoc,
      show P 0 * blockIdem X T 2 p = MarkedColumn.idA P X T p from rfl,
      h.idA_mul_downRun_mul_idA hn, MarkedColumn.crossAB]
    simp only [mul_assoc, hD.eq]
  · exact h.idA_mul_downRun_mul_idA hn

end IsLinearMarked

noncomputable section

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {Q : I → I → MvPolynomial (Fin 2) k} [HasCoreRel α Q R]

/-- The data of a column: two colours with linear `Q`, the region on the right and the words
around the column. -/
structure SlideData (α : I → X)
    (R : X → List (Letter I) → List (Letter I) →
      Set (PreCell k (Letter I) (Gen I X (LeftGen I X))))
    (Q : I → I → MvPolynomial (Fin 2) k) where
  /-- the matrix has zero diagonal -/
  hQ0 : ∀ i, Q i i = 0
  /-- the matrix is symmetric -/
  hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t)
  /-- the colour of the blocks -/
  i : I
  /-- the colour of the marked strand -/
  j : I
  /-- the colours differ -/
  hij : i ≠ j
  /-- minus the coefficient of the dot of colour `i` -/
  unit : kˣ
  /-- the coefficient of the dot of colour `j` -/
  coeff : k
  /-- `Q i j` is linear -/
  hQ : Q i j = MvPolynomial.C (-(unit : k)) * MvPolynomial.X 0 +
    MvPolynomial.C coeff * MvPolynomial.X 1
  /-- the bubble parameters -/
  scalar : X → I → kˣ
  /-- the weight on the right -/
  base : X
  /-- the word on the left, reversed -/
  left : List (Letter I)
  /-- the word on the right -/
  right : List (Letter I)

namespace SlideData

variable (D : SlideData α R Q)

/-- The word on the right of a window. -/
def tail (s : ℕ) : List (Letter I) :=
  List.replicate s (-1, D.i) ++ D.right

/-- The action of `R(N i + j)` on the window before `F_i ^ s`. -/
def window (N s : ℕ) :
    (KLRAlgebra Q (markedLetters D.i D.j N))ᵐᵒᵖ →ₙₐ[k] Module.End k (UFam k α R D.base) :=
  markedWindow D.hQ0 D.hQs D.base D.left (D.tail s) D.i D.j N

/-- The idempotent of a block in the window. -/
def winIdem (N : ℕ) (v : List (Letter I)) (place start size : ℕ) :
    Module.End k (UFam k α R D.base) :=
  kIdem (windowP D.hQ0 D.hQs D.base D.left v D.i D.j N)
    (windowX D.hQ0 D.hQs D.base D.left v D.i D.j N)
    (windowT D.hQ0 D.hQs D.base D.left v D.i D.j N) place start size

/-- The column in the window. -/
def winColumn (N : ℕ) (v : List (Letter I)) (p : ℕ) :
    MergedColumn (Module.End k (UFam k α R D.base)) :=
  cornerColumn D.coeff (windowP D.hQ0 D.hQs D.base D.left v D.i D.j N)
    (windowX D.hQ0 D.hQs D.base D.left v D.i D.j N)
    (windowT D.hQ0 D.hQs D.base D.left v D.i D.j N) D.unit p

/-- The idempotent of `F_i ^ (s)`. -/
def down (N s : ℕ) : Module.End k (UFam k α R D.base) :=
  slideDown α R D.base D.left D.right D.i D.j N s

/-- The idempotent of `F_i ^ (s)` behind one more `F_i`. -/
def downShift (N s : ℕ) : Module.End k (UFam k α R D.base) :=
  slideDownShift α R D.base D.left D.right D.i D.j N s

/-- The cup before `F_i ^ s`. -/
def cup (N s : ℕ) : Module.End k (UFam k α R D.base) :=
  slideCup α R D.scalar D.base D.left D.right D.i D.j N s

/-- The idempotent of a term of a column. -/
def idem (t : SlideTerm) (p s : ℕ) : Module.End k (UFam k α R D.base) :=
  D.winIdem (p + 1) (D.tail s) (t.place p) t.start (t.size p) * D.down (p + 1) s

/-- What stands between a cup and the idempotent after it. -/
def middle (t : SlideTerm) (p s : ℕ) : Module.End k (UFam k α R D.base) :=
  match t with
  | .lowW => windowT D.hQ0 D.hQs D.base D.left (D.tail (s + 1)) D.i D.j (p + 2) (p + 1)
  | _ => 1

/-- The differential out of a term of a column. -/
def diff (t : SlideTerm) (p s : ℕ) : Module.End k (UFam k α R D.base) :=
  D.idem t p s * D.cup (p + 1) s * D.middle t p s * D.idem t (p + 1) (s + 1)

/-- A map of a column beside the idempotent of `F_i ^ (s)`. -/
def mapOp (x : MergedColumn (Module.End k (UFam k α R D.base)) → Module.End k (UFam k α R D.base))
    (p s : ℕ) : Module.End k (UFam k α R D.base) :=
  x (D.winColumn (p + 1) (D.tail s) p) * D.down (p + 1) s

/-- The windows satisfy the linear marked relations. -/
theorem isLinearMarked (N : ℕ) (v : List (Letter I)) :
    IsLinearMarked (-(D.unit : k)) D.coeff
      (windowP (α := α) (R := R) D.hQ0 D.hQs D.base D.left v D.i D.j N)
      (windowX D.hQ0 D.hQs D.base D.left v D.i D.j N)
      (windowT D.hQ0 D.hQs D.base D.left v D.i D.j N) (N + 1) :=
  isLinearMarked_window D.hQ0 D.hQs D.base D.left v N D.hij D.hQ

/-- The idempotent of a block is the image of the one of `R(N i + j)`. -/
theorem winIdem_eq (N s place start size : ℕ) :
    D.winIdem N (D.tail s) place start size =
      D.window N s (kIdem (markedP Q D.i D.j N) (markedX Q D.i D.j N) (markedT Q D.i D.j N)
        place start size) :=
  (map_kIdem _ _ _ _ place start size).symm

/-- The column is the image of the one of `R(N i + j)`. -/
theorem winColumn_paired {p N : ℕ} (hp : p + 1 ≤ N) (s : ℕ) :
    (cornerColumn D.coeff (markedP Q D.i D.j N) (markedX Q D.i D.j N) (markedT Q D.i D.j N)
      D.unit p).Paired {q | D.window N s q.1 = q.2} (D.winColumn N (D.tail s) p) :=
  map_cornerColumn _ (isLinearMarked_markedLetters N D.hij D.hQ (D.hQs _ _))
    (D.isLinearMarked N (D.tail s)) (by omega)

/-- An element of the window commutes with the idempotent of `F_i ^ (s)`. -/
theorem commute_down (N s : ℕ) (z : (KLRAlgebra Q (markedLetters D.i D.j N))ᵐᵒᵖ) :
    Commute (D.window N s z) (D.down N s) :=
  markedWindow_mul_slideDown D.hQ0 D.hQs D.base D.left D.right D.i D.j N s z

/-- Two maps beside the idempotent of `F_i ^ (s)` compose. -/
theorem mul_down_mul {N s : ℕ} (x : Module.End k (UFam k α R D.base))
    {y : Module.End k (UFam k α R D.base)} {z : (KLRAlgebra Q (markedLetters D.i D.j N))ᵐᵒᵖ}
    (hy : D.window N s z = y) : x * D.down N s * (y * D.down N s) = x * y * D.down N s := by
  subst hy
  rw [mul_assoc, ← mul_assoc (D.down N s), ← (D.commute_down N s z).eq, mul_assoc (D.window N s z),
    down, slideDown_mul_self D.hQ0, ← mul_assoc]

/-- An element of the window passes through the cup. -/
theorem window_down_cup {N s : ℕ} (z : (KLRAlgebra Q (markedLetters D.i D.j N))ᵐᵒᵖ) :
    D.window N s z * D.down N s * D.cup N s =
      D.cup N s * markedWindow D.hQ0 D.hQs D.base D.left ((1, D.i) :: D.tail (s + 1)) D.i D.j N z *
        D.downShift (N + 1) s :=
  markedWindow_mul_slideDown_mul_slideCup D.hQ0 D.hQs D.scalar D.base D.left D.right D.i D.j N s z

/-- The idempotent of a block passes through the cup. -/
theorem winIdem_down_cup (p s : ℕ) (t : SlideTerm) :
    D.idem t p s * D.cup (p + 1) s =
      D.cup (p + 1) s * D.winIdem (p + 2) (D.tail (s + 1)) (t.place p) t.start (t.size p) *
        D.downShift (p + 2) s := by
  rw [idem, D.winIdem_eq, D.window_down_cup, map_kIdem]
  congr 2
  exact kIdem_window_succ D.hQ0 D.hQs D.hij D.hQ (t.place_le p)
    (t.start_add_size_le p)

/-- The shifted idempotent commutes with the window. -/
theorem commute_downShift (N s : ℕ) (z : (KLRAlgebra Q (markedLetters D.i D.j N))ᵐᵒᵖ) :
    Commute (D.window N (s + 1) z) (D.downShift N s) :=
  markedWindow_mul_slideDownShift D.hQ0 D.hQs D.base D.left D.right D.i D.j N s z

/-- The middle element comes from the window. -/
theorem exists_middle_eq (t : SlideTerm) (p s : ℕ) :
    Commute (D.middle t p s) (D.downShift (p + 2) s) := by
  cases t <;> first | exact Commute.one_left _ | exact D.commute_downShift (p + 2) s _

/-- **A differential is the cup followed by two idempotents.** -/
theorem diff_eq (t : SlideTerm) (p s : ℕ) :
    D.diff t p s =
      D.cup (p + 1) s *
        (D.winIdem (p + 2) (D.tail (s + 1)) (t.place p) t.start (t.size p) * D.middle t p s *
          D.winIdem (p + 2) (D.tail (s + 1)) (t.place (p + 1)) t.start (t.size (p + 1))) *
        (D.downShift (p + 2) s * D.down (p + 2) (s + 1)) := by
  have h1 : Commute (D.winIdem (p + 2) (D.tail (s + 1)) (t.place (p + 1)) t.start (t.size (p + 1)))
      (D.downShift (p + 2) s) := by
    rw [D.winIdem_eq]
    exact D.commute_downShift (p + 2) s _
  rw [diff, D.winIdem_down_cup, idem]
  simp only [mul_assoc, (D.exists_middle_eq t p s).symm.left_comm, h1.symm.left_comm]

/-- A map of the column passes through a differential. -/
theorem map_mul_diff {p s : ℕ}
    {x : MergedColumn (Module.End k (UFam k α R D.base)) → Module.End k (UFam k α R D.base)}
    {z : (KLRAlgebra Q (markedLetters D.i D.j (p + 1)))ᵐᵒᵖ} (t : SlideTerm)
    (hz : D.window (p + 1) s z = x (D.winColumn (p + 1) (D.tail s) p))
    (hxt : x (D.winColumn (p + 1) (D.tail s) p) *
      D.winIdem (p + 1) (D.tail s) (t.place p) t.start (t.size p) =
        x (D.winColumn (p + 1) (D.tail s) p))
    (hz' : markedWindow D.hQ0 D.hQs D.base D.left ((1, D.i) :: D.tail (s + 1)) D.i D.j (p + 1) z =
      x (D.winColumn (p + 2) (D.tail (s + 1)) p)) :
    D.mapOp x p s * D.diff t p s =
      D.cup (p + 1) s *
        (x (D.winColumn (p + 2) (D.tail (s + 1)) p) * (D.middle t p s *
          D.winIdem (p + 2) (D.tail (s + 1)) (t.place (p + 1)) t.start (t.size (p + 1)))) *
        (D.downShift (p + 2) s * D.down (p + 2) (s + 1)) := by
  have h1 : Commute (D.winIdem (p + 2) (D.tail (s + 1)) (t.place (p + 1)) t.start (t.size (p + 1)))
      (D.downShift (p + 2) s) := by
    rw [D.winIdem_eq]
    exact D.commute_downShift (p + 2) s _
  have h2 : D.mapOp x p s * D.idem t p s =
      x (D.winColumn (p + 1) (D.tail s) p) * D.down (p + 1) s := by
    rw [mapOp, idem, D.mul_down_mul _ (D.winIdem_eq _ _ _ _ _).symm, hxt]
  rw [diff]
  simp only [← mul_assoc]
  rw [h2, ← hz, D.window_down_cup, hz', idem]
  simp only [mul_assoc, (D.exists_middle_eq t p s).symm.left_comm, h1.symm.left_comm]

/-- A differential passes through a map of the column. -/
theorem diff_mul_map {p s : ℕ}
    {x : MergedColumn (Module.End k (UFam k α R D.base)) → Module.End k (UFam k α R D.base)}
    {z : (KLRAlgebra Q (markedLetters D.i D.j (p + 2)))ᵐᵒᵖ} (t : SlideTerm)
    (hz : D.window (p + 2) (s + 1) z = x (D.winColumn (p + 2) (D.tail (s + 1)) (p + 1))) :
    D.diff t p s * D.mapOp x (p + 1) (s + 1) =
      D.cup (p + 1) s *
        (D.winIdem (p + 2) (D.tail (s + 1)) (t.place p) t.start (t.size p) * D.middle t p s *
          D.winIdem (p + 2) (D.tail (s + 1)) (t.place (p + 1)) t.start (t.size (p + 1)) *
          x (D.winColumn (p + 2) (D.tail (s + 1)) (p + 1))) *
        (D.downShift (p + 2) s * D.down (p + 2) (s + 1)) := by
  have hidem : D.down (p + 2) (s + 1) * D.down (p + 2) (s + 1) = D.down (p + 2) (s + 1) :=
    slideDown_mul_self D.hQ0 _ _ _ _ _ _ _
  rw [D.diff_eq, mapOp, ← hz]
  simp only [mul_assoc, (D.commute_down (p + 2) (s + 1) z).symm.left_comm,
    (D.commute_downShift (p + 2) s z).symm.left_comm, hidem]

/-- A column in a window before one more strand `E_i` is that of the bigger window. -/
theorem column_succ (p s : ℕ) :
    (cornerColumn D.coeff (markedP Q D.i D.j (p + 1)) (markedX Q D.i D.j (p + 1))
      (markedT Q D.i D.j (p + 1)) D.unit p).Paired
      {q | markedWindow D.hQ0 D.hQs D.base D.left ((1, D.i) :: D.tail (s + 1)) D.i D.j (p + 1)
        q.1 = q.2} (D.winColumn (p + 2) (D.tail (s + 1)) p) := by
  have h := map_cornerColumn (p := p)
    (markedWindow (α := α) (R := R) D.hQ0 D.hQs D.base D.left ((1, D.i) :: D.tail (s + 1)) D.i D.j
      (p + 1))
    (isLinearMarked_markedLetters (p + 1) D.hij D.hQ (D.hQs _ _))
    (D.isLinearMarked (p + 1) _) le_rfl
  rw [winColumn, ← cornerColumn_window_succ D.hQ0 D.hQs D.hij D.hQ (by omega)]
  exact h

/-- The ends of the column of a window. -/
theorem columnEnds (p s : ℕ) :
    ColumnEnds (windowP D.hQ0 D.hQs D.base D.left (D.tail s) D.i D.j (p + 1))
      (windowX D.hQ0 D.hQs D.base D.left (D.tail s) D.i D.j (p + 1))
      (windowT D.hQ0 D.hQs D.base D.left (D.tail s) D.i D.j (p + 1)) p
      (D.winColumn (p + 1) (D.tail s) p) :=
  (D.isLinearMarked (p + 1) (D.tail s)).columnEnds_corner le_rfl

/-- The crossing commutes with the differentials. -/
theorem cross_comm (p s : ℕ) :
    D.mapOp MergedColumn.cross p s * D.diff .srcB p s =
      D.diff .srcA p s * D.mapOp MergedColumn.cross (p + 1) (s + 1) := by
  rw [D.map_mul_diff (p := p) (s := s) (x := MergedColumn.cross) .srcB
      (D.winColumn_paired le_rfl s).cross (D.columnEnds p s).cross.2
      (D.column_succ p s).cross,
    D.diff_mul_map (p := p) (s := s) (x := MergedColumn.cross) .srcA (D.winColumn_paired le_rfl
        (s + 1)).cross]
  simp only [middle, mul_one, one_mul]
  simp only [winColumn, winIdem, SlideTerm.place, SlideTerm.start, SlideTerm.size]
  rw [(D.isLinearMarked (p + 2) (D.tail (s + 1))).merge_cross_corner (by omega)]
  refine congrArg (fun z => D.cup (p + 1) s * z * _) ?_
  rw [← mul_assoc,
    (((D.isLinearMarked (p + 2) (D.tail (s + 1))).columnEnds_corner (p := p)
      (by omega)).cross).2]

/-- The projection to `E_j E_i^(p+1)` commutes with the differentials. -/
theorem projA_comm (p s : ℕ) :
    D.mapOp MergedColumn.projA p s * D.diff .lowL p s =
      D.diff .srcA p s * D.mapOp MergedColumn.projA (p + 1) (s + 1) := by
  rw [D.map_mul_diff (p := p) (s := s) (x := MergedColumn.projA) .lowL
      (D.winColumn_paired le_rfl s).projA (D.columnEnds p s).projA.2
      (D.column_succ p s).projA,
    D.diff_mul_map (p := p) (s := s) (x := MergedColumn.projA) .srcA (D.winColumn_paired le_rfl
        (s + 1)).projA]
  simp only [middle, mul_one, one_mul]
  simp only [winColumn, winIdem, SlideTerm.place, SlideTerm.start, SlideTerm.size]
  rw [(D.isLinearMarked (p + 2) (D.tail (s + 1))).merge_projA_corner (by omega)]
  refine congrArg (fun z => D.cup (p + 1) s * z * _) ?_
  rw [← mul_assoc,
    (((D.isLinearMarked (p + 2) (D.tail (s + 1))).columnEnds_corner (p := p)
      (by omega)).projA).2]

/-- The projection to `E_i^(p+1) E_j` commutes with the differentials. -/
theorem projB_comm (p s : ℕ) :
    D.mapOp MergedColumn.projB p s * D.diff .lowW p s =
      D.diff .srcB p s * D.mapOp MergedColumn.projB (p + 1) (s + 1) := by
  rw [D.map_mul_diff (p := p) (s := s) (x := MergedColumn.projB) .lowW
      (D.winColumn_paired le_rfl s).projB (D.columnEnds p s).projB.2
      (D.column_succ p s).projB,
    D.diff_mul_map (p := p) (s := s) (x := MergedColumn.projB) .srcB (D.winColumn_paired le_rfl
        (s + 1)).projB]
  simp only [middle, mul_one]
  simp only [winColumn, winIdem, SlideTerm.place, SlideTerm.start, SlideTerm.size]
  rw [(D.isLinearMarked (p + 2) (D.tail (s + 1))).merge_projB_corner (by omega)]
  refine congrArg (fun z => D.cup (p + 1) s * z * _) ?_
  simp only [← mul_assoc]
  rw [(((D.isLinearMarked (p + 2) (D.tail (s + 1))).columnEnds_corner (p := p)
      (by omega)).projB).2]

/-- The crossing after the inclusion is the inclusion after the thick crossing. -/
theorem inclA_cross (p s : ℕ) :
    D.mapOp MergedColumn.inclA p s * D.mapOp MergedColumn.cross p s =
      D.mapOp MergedColumn.low p s * D.mapOp MergedColumn.inclB p s := by
  rw [mapOp, mapOp, mapOp, mapOp, D.mul_down_mul _ (D.winColumn_paired le_rfl s).cross,
    D.mul_down_mul _ (D.winColumn_paired le_rfl s).inclB]
  exact congrArg (· * D.down (p + 1) s)
    ((D.isLinearMarked (p + 1) (D.tail s)).inclA_cross_corner le_rfl)

/-- The crossing followed by the projection is the projection followed by the thick crossing. -/
theorem cross_projB (p s : ℕ) :
    D.mapOp MergedColumn.cross p s * D.mapOp MergedColumn.projB p s =
      D.mapOp MergedColumn.projA p s * D.mapOp MergedColumn.low p s := by
  rw [mapOp, mapOp, mapOp, mapOp, D.mul_down_mul _ (D.winColumn_paired le_rfl s).projB,
    D.mul_down_mul _ (D.winColumn_paired le_rfl s).low]
  exact congrArg (· * D.down (p + 1) s)
    ((D.isLinearMarked (p + 1) (D.tail s)).cross_projB_corner le_rfl)

/-- The inclusion of `E_j E_i^(p+1)` splits its projection. -/
theorem inclA_projA (p s : ℕ) :
    D.mapOp MergedColumn.inclA p s * D.mapOp MergedColumn.projA p s = D.idem .lowL p s := by
  rw [mapOp, mapOp, D.mul_down_mul _ (D.winColumn_paired le_rfl s).projA]
  exact congrArg (· * D.down (p + 1) s)
    ((D.isLinearMarked (p + 1) (D.tail s)).inclA_projA_corner le_rfl)

/-- The inclusion of `E_i^(p+1) E_j` splits its projection. -/
theorem inclB_projB (p s : ℕ) :
    D.mapOp MergedColumn.inclB p s * D.mapOp MergedColumn.projB p s = D.idem .lowW p s := by
  rw [mapOp, mapOp, D.mul_down_mul _ (D.winColumn_paired le_rfl s).projB]
  exact congrArg (· * D.down (p + 1) s)
    ((D.isLinearMarked (p + 1) (D.tail s)).inclB_projB_corner le_rfl)

/-- The contraction followed by the projection vanishes. -/
theorem back_projA (p s : ℕ) :
    D.mapOp MergedColumn.back p s * D.mapOp MergedColumn.projA p s = 0 := by
  rw [mapOp, mapOp, D.mul_down_mul _ (D.winColumn_paired le_rfl s).projA]
  refine (congrArg (· * D.down (p + 1) s)
    ((D.isLinearMarked (p + 1) (D.tail s)).back_projA_corner le_rfl)).trans ?_
  exact zero_mul _

/-- The identity of `E_j E_i E_i^(p)` is decomposed. -/
theorem totalA (p s : ℕ) :
    D.mapOp MergedColumn.projA p s * D.mapOp MergedColumn.inclA p s +
      D.mapOp MergedColumn.cross p s * D.mapOp MergedColumn.back p s = D.idem .srcA p s := by
  rw [mapOp, mapOp, mapOp, mapOp, D.mul_down_mul _ (D.winColumn_paired le_rfl s).inclA,
    D.mul_down_mul _ (D.winColumn_paired le_rfl s).back, ← add_mul]
  exact congrArg (· * D.down (p + 1) s)
    ((D.isLinearMarked (p + 1) (D.tail s)).totalA_corner le_rfl)

/-- The identity of `E_i E_j E_i^(p)` is decomposed. -/
theorem totalB (p s : ℕ) :
    D.mapOp MergedColumn.projB p s * D.mapOp MergedColumn.inclB p s +
      D.mapOp MergedColumn.back p s * D.mapOp MergedColumn.cross p s = D.idem .srcB p s := by
  rw [mapOp, mapOp, mapOp, mapOp, D.mul_down_mul _ (D.winColumn_paired le_rfl s).inclB,
    D.mul_down_mul _ (D.winColumn_paired le_rfl s).cross, ← add_mul]
  exact congrArg (· * D.down (p + 1) s)
    ((D.isLinearMarked (p + 1) (D.tail s)).totalB_corner le_rfl)

end SlideData

end

end FoamCat
