/-
Frames of flags that differ in one member, and their effect on the vertex and edge functions.
-/
import Canon.Lemmas.FockGoncharov.Transition.PositiveMinors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Changing one member of a flag

A flag with the same members as the flag of a frame `A`, except the one of dimension `j + 1`,
which is different, has for some `t` the frame whose columns `j, j + 1` are `t A_j + A_(j+1)` and
`A_j`.  Against two further frames `B, C` its minor of level `j + 1` is a multiple of the one of
`A`.  Along the level the gaps of these multiples are proportional by the vertex functions, and
across a side by the edge function; the functions of the new flag are the old ones times
quotients of two multiples.  A transformation that fixes both flags changes all multiples by one
factor.

This is the linear algebra behind the simple reflections at a puncture of the space of framed
local systems.

## Main definitions

* `reflectFrame A j t`: the new frame.
* `reflectRatio g j t b c`: the multiple of `Δ_{j+1,b,c}`.

## Main statements

* `reflectRatio_gap_vertex`, `reflectRatio_gap_edge`: the gaps.
* `frameVertexRatio_reflect_self` and the lemmas after it: the new functions.
* `reflectRatio_translate`: transformations fixing the two flags.
-/

open Matrix FockGoncharov

namespace GarsideBaxter.DonaldsonThomas

variable {K : Type*} [Field K] {m : ℕ}

/-- The frame with the columns `t A_j + A_(j+1)` and `A_j` in the places `j` and `j + 1`. -/
def reflectFrame (A : Matrix (Fin m) (Fin m) K) (j : ℕ) (t : K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun r k =>
    if (k : ℕ) = j then t * colVec A j r + colVec A (j + 1) r
    else if (k : ℕ) = j + 1 then colVec A j r else A r k

/-- Three frames with the first one reflected. -/
def reflectTriple (g : Fin 3 → Matrix (Fin m) (Fin m) K) (j : ℕ) (t : K) :
    Fin 3 → Matrix (Fin m) (Fin m) K :=
  Function.update g 0 (reflectFrame (g 0) j t)

/-- The multiple that the reflection of the first frame puts on the minor `Δ_{j+1,b,c}`. -/
def reflectRatio (g : Fin 3 → Matrix (Fin m) (Fin m) K) (j : ℕ) (t : K) (b c : ℕ) : K :=
  frameMinor (reflectTriple g j t) (j + 1) b c / frameMinor g (j + 1) b c

variable {A : Matrix (Fin m) (Fin m) K} {j : ℕ} {t : K}

/-- The columns of a reflected frame. -/
theorem colVec_reflectFrame (hj : j + 1 < m) (r : ℕ) :
    colVec (reflectFrame A j t) r = if r = j then t • colVec A j + colVec A (j + 1)
      else if r = j + 1 then colVec A j else colVec A r := by
  by_cases hr : r < m
  · funext s
    simp only [colVec, dif_pos hr, Matrix.transpose_apply, reflectFrame, Matrix.of_apply]
    split_ifs <;> simp
  · rw [if_neg (by omega), if_neg (by omega), colVec, dif_neg hr, colVec, dif_neg hr]

/-- The reflection keeps the first columns up to its place. -/
theorem prefixCols_reflectFrame_of_le (hj : j + 1 < m) {a : ℕ} (ha : a ≤ j) :
    prefixCols (reflectFrame A j t) a = prefixCols A a :=
  List.map_congr_left fun r hr => by
    have := List.mem_range.1 hr
    rw [colVec_reflectFrame hj, if_neg (by omega), if_neg (by omega)]

/-- The first columns of a reflected frame at its place. -/
theorem prefixCols_reflectFrame_succ (hj : j + 1 < m) :
    prefixCols (reflectFrame A j t) (j + 1) =
      prefixCols A j ++ [t • colVec A j + colVec A (j + 1)] := by
  rw [prefixCols_succ, prefixCols_reflectFrame_of_le hj le_rfl, colVec_reflectFrame hj, if_pos rfl]

/-- Above the changed member a determinant changes its sign. -/
theorem rowsDet_prefixCols_reflectFrame (hj : j + 1 < m) (r : List (Fin m → K)) :
    ∀ {a : ℕ}, j + 2 ≤ a → a ≤ m → rowsDet (prefixCols (reflectFrame A j t) a ++ r) =
      -rowsDet (prefixCols A a ++ r) := by
  intro a ha ham
  induction a, ha using Nat.le_induction generalizing r with
  | base =>
    set l := prefixCols A j
    have hl : l.length < m := by simp [l]; omega
    have h2 : (l ++ [colVec A j]).length < m := by simp [l]; omega
    have hrep : rowsDet (l ++ colVec A j :: colVec A j :: r) = 0 := by
      simpa using rowsDet_eq_zero_of_mem (l ++ [colVec A j]) r (u := colVec A j) (by simp) h2
    have hlin : rowsDet (l ++ (t • colVec A j + colVec A (j + 1)) :: colVec A j :: r) =
        t * rowsDet (l ++ colVec A j :: colVec A j :: r) +
          rowsDet (l ++ colVec A (j + 1) :: colVec A j :: r) := by
      simp only [← rowsDetLinear_apply l _ hl, map_add, map_smul, smul_eq_mul]
    rw [hrep, mul_zero, zero_add,
      rowsDet_swap l r (colVec A (j + 1)) (colVec A j) (by simp [l]; omega)] at hlin
    rw [prefixCols_succ, prefixCols_reflectFrame_succ hj, colVec_reflectFrame hj,
      if_neg (by omega), if_pos rfl, prefixCols_succ, prefixCols_succ]
    simpa [l] using hlin
  | succ a ha ih =>
    rw [prefixCols_succ, prefixCols_succ, colVec_reflectFrame hj, if_neg (by omega),
      if_neg (by omega), List.append_assoc, List.append_assoc, ih _ (by omega)]

variable {g : Fin 3 → Matrix (Fin m) (Fin m) K} {a b c : ℕ}

/-- The minors of a triple with first frame reflected, as determinants of columns. -/
theorem frameMinor_reflectTriple_eq (g : Fin 3 → Matrix (Fin m) (Fin m) K) (j : ℕ) (t : K)
    (a b c : ℕ) : frameMinor (reflectTriple g j t) a b c =
      rowsDet (prefixCols (reflectFrame (g 0) j t) a ++
        (prefixCols (g 1) b ++ prefixCols (g 2) c)) := by
  simp [frameMinor, reflectTriple]

/-- Below the changed member a minor stays. -/
theorem frameMinor_reflect_of_le (hj : j + 1 < m) (ha : a ≤ j) (b c : ℕ) :
    frameMinor (reflectTriple g j t) a b c = frameMinor g a b c := by
  rw [frameMinor_reflectTriple_eq, prefixCols_reflectFrame_of_le hj ha, frameMinor]

/-- Above the changed member a minor changes its sign. -/
theorem frameMinor_reflect_of_gt (hj : j + 1 < m) (ha : j + 2 ≤ a) (ham : a ≤ m) (b c : ℕ) :
    frameMinor (reflectTriple g j t) a b c = -frameMinor g a b c := by
  rw [frameMinor_reflectTriple_eq, rowsDet_prefixCols_reflectFrame hj _ ha ham, frameMinor]

/-- The level of the changed member. -/
theorem frameMinor_reflect_self (hg : IsGenericFrames g) (h : j + 1 + b + c = m) :
    frameMinor (reflectTriple g j t) (j + 1) b c =
      reflectRatio g j t b c * frameMinor g (j + 1) b c :=
  (div_mul_cancel₀ _ (hg _ _ _ h)).symm

/-- The multiple is affine in `t`. -/
theorem reflectRatio_eq (hg : IsGenericFrames g) (hj : j + 1 < m) (h : j + 1 + b + c = m) :
    reflectRatio g j t b c = t + rowsDet (prefixCols (g 0) j ++
      (colVec (g 0) (j + 1) :: (prefixCols (g 1) b ++ prefixCols (g 2) c))) /
        frameMinor g (j + 1) b c := by
  set r := prefixCols (g 1) b ++ prefixCols (g 2) c
  have hl : (prefixCols (g 0) j).length < m := by simp; omega
  have hlin : frameMinor (reflectTriple g j t) (j + 1) b c = t * frameMinor g (j + 1) b c +
      rowsDet (prefixCols (g 0) j ++ (colVec (g 0) (j + 1) :: r)) := by
    rw [frameMinor_reflectTriple_eq, prefixCols_reflectFrame_succ hj, frameMinor, prefixCols_succ]
    simp only [List.append_assoc, List.singleton_append, ← rowsDetLinear_apply _ _ hl, map_add,
      map_smul, smul_eq_mul, r]
  rw [reflectRatio, hlin, add_div, mul_div_assoc, div_self (hg _ _ _ h), mul_one]

/-- **The gap between neighbours on the level**, independent of `t`. -/
theorem reflectRatio_gap (hg : IsGenericFrames g) (h : j + b + c + 2 = m) :
    reflectRatio g j t (b + 1) c - reflectRatio g j t b (c + 1) =
      -(frameMinor g (j + 2) b c * frameMinor g j (b + 1) (c + 1)) /
        (frameMinor g (j + 1) (b + 1) c * frameMinor g (j + 1) b (c + 1)) := by
  have hj : j + 1 < m := by omega
  rw [reflectRatio_eq hg hj (by omega), reflectRatio_eq hg hj (by omega)]
  set L := prefixCols (g 0) j
  set B := prefixCols (g 1) b
  set C := prefixCols (g 2) c
  set p := colVec (g 0) j
  set q := colVec (g 0) (j + 1)
  set r := colVec (g 1) b
  set w := colVec (g 2) c
  set l := L ++ (B ++ C)
  have hl : l.length + 2 = m := by simp [l, L, B, C]; omega
  have sq : ((-1 : K) ^ c) * (-1) ^ c = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  -- the first vector moves behind the blocks
  have front : ∀ x y, rowsDet (L ++ x :: (B ++ (C ++ [y]))) =
      (-1) ^ (b + c) * rowsDet (l ++ [x, y]) := fun x y => by
    have h1 := rowsDet_move L (B ++ C) [y] x (by simp [L, B, C]; omega)
    simpa [l, L, B, C] using h1
  -- the second vector moves behind the last block
  have back : ∀ x y, rowsDet (L ++ x :: (B ++ (y :: C))) =
      (-1) ^ (b + c) * (-1) ^ c * rowsDet (l ++ [x, y]) := fun x y => by
    have h1 := rowsDet_move (L ++ x :: B) C [] y (by simp [L, B, C]; omega)
    simp only [List.append_assoc, List.cons_append, List.append_nil] at h1
    rw [h1, front, show C.length = c by simp [C]]
    ring
  have e2 : frameMinor g (j + 2) b c = rowsDet (l ++ [p, q]) := by
    have h1 := rowsDet_append_comm L [p, q] (B ++ C) [] (by simp [L, B, C]; omega)
    simp only [List.append_nil, List.length_cons, List.length_nil, List.length_append, L, B, C,
      length_prefixCols, zero_add, show ((-1 : K)) ^ (2 * (b + c)) = 1 by rw [pow_mul]; simp,
      one_mul] at h1
    simpa [frameMinor, prefixCols_succ, l, L, B, C, p, q] using h1
  have e0 : frameMinor g j (b + 1) (c + 1) = (-1) ^ c * rowsDet (l ++ [r, w]) := by
    have h1 := rowsDet_move (L ++ B) C [w] r (by simp [L, B, C]; omega)
    simpa [frameMinor, prefixCols_succ, l, L, B, C, r, w] using h1
  have er : frameMinor g (j + 1) (b + 1) c = (-1) ^ (b + c) * (-1) ^ c * rowsDet (l ++ [p, r]) := by
    rw [← back]
    simp [frameMinor, prefixCols_succ, L, B, C, p, r]
  have ew : frameMinor g (j + 1) b (c + 1) = (-1) ^ (b + c) * rowsDet (l ++ [p, w]) := by
    rw [← front]
    simp [frameMinor, prefixCols_succ, L, B, C, p, w]
  have hpq : rowsDet (l ++ [p, q]) ≠ 0 := e2 ▸ hg _ _ _ (by omega)
  have nr := hg (j + 1) (b + 1) c (by omega)
  have nw := hg (j + 1) b (c + 1) (by omega)
  have hpl := rowsDet_plucker l hl p q r w hpq
  rw [rowsDet_swap l [] r p (by omega)] at hpl
  simp only [prefixCols_succ, List.append_assoc, List.singleton_append] at *
  rw [front, back, e2, e0, er, ew] at *
  simp only [ne_eq, mul_eq_zero, not_or] at nr nw
  field_simp [nr.1, nr.2, nw.1, nw.2]
  ring_nf
  simp only [pow_mul', neg_one_sq, one_pow, mul_one, p, q, r, w] at hpl ⊢
  linear_combination hpl

/-- **Along the level inside a triangle** the gaps are proportional by the vertex function. -/
theorem reflectRatio_gap_vertex (hg : IsGenericFrames g) (h : j + b + c + 3 = m) :
    reflectRatio g j t (b + 2) c - reflectRatio g j t (b + 1) (c + 1) =
      frameVertexRatio g (j + 1) (b + 1) (c + 1) *
        (reflectRatio g j t (b + 1) (c + 1) - reflectRatio g j t b (c + 2)) := by
  rw [reflectRatio_gap hg (b := b + 1) (by omega),
    reflectRatio_gap hg (c := c + 1) (by omega)]
  simp only [frameVertexRatio, Nat.add_sub_cancel, Nat.add_assoc, Nat.reduceAdd]
  have h1 := hg (j + 1) (b + 2) c (by omega)
  have h2 := hg (j + 1) (b + 1) (c + 1) (by omega)
  have h3 := hg (j + 1) b (c + 2) (by omega)
  have h4 := hg (j + 2) b (c + 1) (by omega)
  have h5 := hg j (b + 1) (c + 2) (by omega)
  field_simp

/-- Reflecting the first of three listed frames. -/
theorem reflectTriple_vec (A B C : Matrix (Fin m) (Fin m) K) (j : ℕ) (t : K) :
    reflectTriple ![A, B, C] j t = ![reflectFrame A j t, B, C] := by
  funext i
  fin_cases i <;> simp [reflectTriple]

/-- A vertex that two triangles share has one multiple. -/
theorem reflectRatio_side (A B C D : Matrix (Fin m) (Fin m) K) (j : ℕ) (t : K) (k : ℕ) :
    reflectRatio ![A, B, C] j t 0 k = reflectRatio ![A, C, D] j t k 0 := by
  simp only [reflectRatio, reflectTriple_vec]
  simp [frameMinor]

/-- **Across a side at the changed flag** the gaps are proportional by the edge function. -/
theorem reflectRatio_gap_edge {A B C D : Matrix (Fin m) (Fin m) K}
    (h₁ : IsGenericFrames ![A, B, C]) (h₂ : IsGenericFrames ![A, C, D]) {k : ℕ}
    (h : j + k + 2 = m) :
    reflectRatio ![A, B, C] j t 1 k - reflectRatio ![A, B, C] j t 0 (k + 1) =
      frameEdgeFraction A B C D (j + 1) (k + 1) *
        (reflectRatio ![A, C, D] j t (k + 1) 0 - reflectRatio ![A, C, D] j t k 1) := by
  rw [reflectRatio_gap h₁ (b := 0) (by omega), reflectRatio_gap h₂ (c := 0) (by omega)]
  have e1 : frameMinor ![A, B, C] (j + 2) 0 k = frameMinor ![A, C, D] (j + 2) k 0 := by
    simp [frameMinor]
  have e2 : frameMinor ![A, B, C] (j + 1) 0 (k + 1) = frameMinor ![A, C, D] (j + 1) (k + 1) 0 := by
    simp [frameMinor]
  simp only [frameEdgeFraction, Nat.add_sub_cancel, zero_add, e1, e2]
  have n1 := h₁ (j + 1) 1 k (by omega)
  have n2 := h₁ j 1 (k + 1) (by omega)
  have n3 := h₂ (j + 1) (k + 1) 0 (by omega)
  have n4 := h₂ (j + 1) k 1 (by omega)
  have n5 := h₂ j (k + 1) 1 (by omega)
  have n6 := h₂ (j + 2) k 0 (by omega)
  field_simp

/-! ### The functions of the changed flag -/

/-- The vertex function on the level of the changed member. -/
theorem frameVertexRatio_reflect_self (hg : IsGenericFrames g) (h : j + b + c + 3 = m) :
    frameVertexRatio (reflectTriple g j t) (j + 1) (b + 1) (c + 1) =
      frameVertexRatio g (j + 1) (b + 1) (c + 1) *
        (reflectRatio g j t b (c + 2) / reflectRatio g j t (b + 2) c) := by
  simp only [frameVertexRatio, Nat.add_sub_cancel, Nat.add_assoc, Nat.reduceAdd,
    frameMinor_reflect_of_le (show j + 1 < m by omega) le_rfl,
    frameMinor_reflect_of_gt (show j + 1 < m by omega) le_rfl (show j + 2 ≤ m by omega),
    frameMinor_reflect_self hg (show j + 1 + b + (c + 2) = m by omega),
    frameMinor_reflect_self hg (show j + 1 + (b + 2) + c = m by omega)]
  field_simp

/-- The vertex function one level above. -/
theorem frameVertexRatio_reflect_above (hg : IsGenericFrames g) (h : j + b + c + 4 = m) :
    frameVertexRatio (reflectTriple g j t) (j + 2) (b + 1) (c + 1) =
      frameVertexRatio g (j + 2) (b + 1) (c + 1) *
        (reflectRatio g j t (b + 2) (c + 1) / reflectRatio g j t (b + 1) (c + 2)) := by
  have hj : j + 1 < m := by omega
  simp only [frameVertexRatio, Nat.add_sub_cancel, Nat.add_assoc, Nat.reduceAdd,
    show j + 2 - 1 = j + 1 from rfl,
    frameMinor_reflect_of_gt hj le_rfl (show j + 2 ≤ m by omega),
    frameMinor_reflect_of_gt hj (show j + 2 ≤ j + 3 by omega) (show j + 3 ≤ m by omega),
    frameMinor_reflect_self hg (show j + 1 + (b + 2) + (c + 1) = m by omega),
    frameMinor_reflect_self hg (show j + 1 + (b + 1) + (c + 2) = m by omega)]
  field_simp

/-- The vertex function one level below. -/
theorem frameVertexRatio_reflect_below (hg : IsGenericFrames g) (h : j + b + c + 3 = m + 1)
    (hj : j + 1 < m) :
    frameVertexRatio (reflectTriple g j t) j (b + 1) (c + 1) =
      frameVertexRatio g j (b + 1) (c + 1) *
        (reflectRatio g j t (b + 1) c / reflectRatio g j t b (c + 1)) := by
  simp only [frameVertexRatio, Nat.add_sub_cancel,
    frameMinor_reflect_of_le hj le_rfl, frameMinor_reflect_of_le hj (Nat.sub_le j 1),
    frameMinor_reflect_self hg (show j + 1 + (b + 1) + c = m by omega),
    frameMinor_reflect_self hg (show j + 1 + b + (c + 1) = m by omega)]
  field_simp

/-- The vertex functions of the other levels stay. -/
theorem frameVertexRatio_reflect_of_far (hj : j + 1 < m) (ha : a < j ∨ j + 2 < a) (ham : a < m) :
    frameVertexRatio (reflectTriple g j t) a b c = frameVertexRatio g a b c := by
  rcases ha with ha | ha
  · simp only [frameVertexRatio, frameMinor_reflect_of_le hj (show a - 1 ≤ j by omega),
      frameMinor_reflect_of_le hj ha.le, frameMinor_reflect_of_le hj (show a + 1 ≤ j from ha)]
  · simp only [frameVertexRatio,
      frameMinor_reflect_of_gt hj (show j + 2 ≤ a - 1 by omega) (show a - 1 ≤ m by omega),
      frameMinor_reflect_of_gt hj ha.le ham.le,
      frameMinor_reflect_of_gt hj (show j + 2 ≤ a + 1 by omega) (show a + 1 ≤ m from ham)]
    field_simp

variable {B C D : Matrix (Fin m) (Fin m) K}

/-- The edge function on the level of the changed member. -/
theorem frameEdgeFraction_reflect_self (h₁ : IsGenericFrames ![A, B, C])
    (h₂ : IsGenericFrames ![A, C, D]) {k : ℕ} (h : j + k + 2 = m) :
    frameEdgeFraction (reflectFrame A j t) B C D (j + 1) (k + 1) =
      frameEdgeFraction A B C D (j + 1) (k + 1) *
        (reflectRatio ![A, C, D] j t k 1 / reflectRatio ![A, B, C] j t 1 k) := by
  have hj : j + 1 < m := by omega
  simp only [frameEdgeFraction, Nat.add_sub_cancel, ← reflectTriple_vec,
    frameMinor_reflect_of_le hj le_rfl,
    frameMinor_reflect_self h₂ (show j + 1 + k + 1 = m by omega),
    frameMinor_reflect_self h₁ (show j + 1 + 1 + k = m by omega)]
  field_simp

/-- The edge function one level above. -/
theorem frameEdgeFraction_reflect_above (h₁ : IsGenericFrames ![A, B, C])
    (h₂ : IsGenericFrames ![A, C, D]) {k : ℕ} (h : j + k + 3 = m) :
    frameEdgeFraction (reflectFrame A j t) B C D (j + 2) (k + 1) =
      frameEdgeFraction A B C D (j + 2) (k + 1) *
        (reflectRatio ![A, B, C] j t 1 (k + 1) / reflectRatio ![A, C, D] j t (k + 1) 1) := by
  have hj : j + 1 < m := by omega
  simp only [frameEdgeFraction, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 from rfl,
    ← reflectTriple_vec, frameMinor_reflect_of_gt hj le_rfl (show j + 2 ≤ m by omega),
    frameMinor_reflect_self h₂ (show j + 1 + (k + 1) + 1 = m by omega),
    frameMinor_reflect_self h₁ (show j + 1 + 1 + (k + 1) = m by omega)]
  field_simp

/-- The edge functions of the other levels stay. -/
theorem frameEdgeFraction_reflect_of_far (hj : j + 1 < m) (ha : a ≤ j ∨ j + 2 < a) (ham : a ≤ m) :
    frameEdgeFraction (reflectFrame A j t) B C D a b = frameEdgeFraction A B C D a b := by
  rcases ha with ha | ha
  · simp only [frameEdgeFraction, ← reflectTriple_vec,
      frameMinor_reflect_of_le hj (show a - 1 ≤ j by omega), frameMinor_reflect_of_le hj ha]
  · simp only [frameEdgeFraction, ← reflectTriple_vec,
      frameMinor_reflect_of_gt hj (show j + 2 ≤ a - 1 by omega) (show a - 1 ≤ m by omega),
      frameMinor_reflect_of_gt hj ha.le ham]
    field_simp

/-- The signs of a turn of the three frames cancel in the quotient of a minor by the old one. -/
theorem frameMinor_turn (A B C : Matrix (Fin m) (Fin m) K) (h : a + b + c = m) :
    frameMinor ![B, C, A] b c a = (-1) ^ (a * (b + c)) * frameMinor ![A, B, C] a b c := by
  rw [← frameMinor_rotateFrames ![A, B, C] h]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- An edge opposite to the changed flag. -/
theorem frameEdgeFraction_reflect_fourth {X Y W : Matrix (Fin m) (Fin m) K}
    (h₂ : IsGenericFrames ![A, X, W]) {u w : ℕ} (h : u + w + 2 = m) :
    frameEdgeFraction X Y W (reflectFrame A 0 t) (u + 1) (w + 1) =
      frameEdgeFraction X Y W A (u + 1) (w + 1) *
        (reflectRatio ![A, X, W] 0 t (u + 1) w / reflectRatio ![A, X, W] 0 t u (w + 1)) := by
  simp only [frameEdgeFraction, Nat.add_sub_cancel]
  rw [frameMinor_turn (reflectFrame A 0 t) X W (by omega : 1 + (u + 1) + w = m),
    frameMinor_turn (reflectFrame A 0 t) X W (by omega : 1 + u + (w + 1) = m),
    frameMinor_turn A X W (by omega : 1 + (u + 1) + w = m),
    frameMinor_turn A X W (by omega : 1 + u + (w + 1) = m), ← reflectTriple_vec A X W 0 t,
    frameMinor_reflect_self h₂ (show 0 + 1 + (u + 1) + w = m by omega),
    frameMinor_reflect_self h₂ (show 0 + 1 + u + (w + 1) = m by omega)]
  field_simp

/-! ### Transformations that fix both flags -/

/-- Reflecting a frame is multiplication by the reflected identity frame. -/
theorem reflectFrame_eq_mul (hj : j + 1 < m) (A : Matrix (Fin m) (Fin m) K) (t : K) :
    reflectFrame A j t = A * reflectFrame 1 j t := by
  ext r s
  simp only [reflectFrame, Matrix.of_apply, Matrix.mul_apply, colVec, dif_pos hj,
    dif_pos (show j < m by omega), Matrix.transpose_apply]
  split_ifs <;> simp [Matrix.one_apply, mul_add, Finset.sum_add_distrib, mul_comm t]

/-- The diagonal of an upper triangular transformation in the reflected frame. -/
theorem diag_reflect {U U' : Matrix (Fin m) (Fin m) K} (hU : U.IsUpperTriangular)
    (hj : j + 1 < m) (h : reflectFrame U j t = reflectFrame 1 j t * U') :
    U' ⟨j, by omega⟩ ⟨j, by omega⟩ = U ⟨j + 1, hj⟩ ⟨j + 1, hj⟩ ∧
      ∀ r : Fin m, (r : ℕ) < j → U' r r = U r r := by
  refine ⟨?_, fun r hr => ?_⟩
  · have e := congrFun (congrFun h ⟨j + 1, hj⟩) ⟨j, by omega⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single (⟨j, by omega⟩ : Fin m) (fun k _ hk => ?_)
      (by simp)] at e
    · simpa [reflectFrame, colVec, hj, show j < m by omega, Matrix.one_apply, Fin.ext_iff,
        hU (show (⟨j, by omega⟩ : Fin m) < ⟨j + 1, hj⟩ by simp)] using e.symm
    · have hk' : (k : ℕ) ≠ j := fun h => hk (Fin.ext h)
      rcases eq_or_ne (k : ℕ) (j + 1) with hk1 | hk1
      · simp [reflectFrame, colVec, show j < m by omega, hk1, Matrix.one_apply, Fin.ext_iff]
      · simp [reflectFrame, hk', hk1, Matrix.one_apply, Fin.ext_iff, Ne.symm hk1]
  · have e := congrFun (congrFun h r) r
    rw [Matrix.mul_apply, Finset.sum_eq_single r (fun k _ hk => ?_) (by simp)] at e
    · simpa [reflectFrame, show (r : ℕ) ≠ j by omega, show (r : ℕ) ≠ j + 1 by omega] using e.symm
    · have hk' : (k : ℕ) ≠ r := fun h => hk (Fin.ext h)
      simp only [reflectFrame, Matrix.of_apply, colVec, dif_pos hj, dif_pos (show j < m by omega),
        Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff]
      split_ifs <;> first | omega | simp

/-- A transformation that is triangular in the frame of the first flag multiplies the minors. -/
theorem frameMinor_translate {F B C M V : Matrix (Fin m) (Fin m) K} (hV : V.IsUpperTriangular)
    (hMF : M * F = F * V) {a b c : ℕ} (h : a + b + c = m) :
    M.det * frameMinor ![F, B, C] a b c =
      HigherTeichmuller.diagProd V a * frameMinor ![F, M * B, M * C] a b c := by
  have h1 := rowsDet_prefixCols_mul F V hV a []
    (prefixCols (M * B) b ++ prefixCols (M * C) c) (by simp; omega)
  simp only [List.nil_append, ← hMF] at h1
  simp only [frameMinor, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 ⊢
  rw [← h1, ← rowsDet_map_mulVec]
  simp [prefixCols_mul]

/-- **A transformation that fixes both flags** changes all the multiples by the ratio of its two
eigenvalues on the changed member. -/
theorem reflectRatio_translate {A B C M U U' : Matrix (Fin m) (Fin m) K} (hU : U.IsUpperTriangular)
    (hU' : U'.IsUpperTriangular) (hA : A.det ≠ 0) (hM : M.det ≠ 0) (hj : j + 1 < m)
    (hMA : M * A = A * U)
    (hMA' : M * reflectFrame A j t = reflectFrame A j t * U') (h : j + 1 + b + c = m) :
    U ⟨j + 1, hj⟩ ⟨j + 1, hj⟩ * reflectRatio ![A, M * B, M * C] j t b c =
      U ⟨j, by omega⟩ ⟨j, by omega⟩ * reflectRatio ![A, B, C] j t b c := by
  obtain ⟨hjj, hbelow⟩ := diag_reflect hU hj (t := t) (U' := U') (by
    rw [reflectFrame_eq_mul hj U]
    have e := hMA'
    rw [reflectFrame_eq_mul hj, ← Matrix.mul_assoc, hMA, Matrix.mul_assoc, Matrix.mul_assoc] at e
    have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hu, Matrix.one_mul] using
      congrArg (A⁻¹ * ·) e)
  have hprod : U ⟨j, by omega⟩ ⟨j, by omega⟩ * HigherTeichmuller.diagProd U' (j + 1) =
      U ⟨j + 1, hj⟩ ⟨j + 1, hj⟩ * HigherTeichmuller.diagProd U (j + 1) := by
    rw [HigherTeichmuller.diagProd_eq_prod _ hj.le, HigherTeichmuller.diagProd_eq_prod _ hj.le,
      Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have e : ∀ r : Fin j, U' (Fin.castLE hj.le r.castSucc) (Fin.castLE hj.le r.castSucc) =
        U (Fin.castLE hj.le r.castSucc) (Fin.castLE hj.le r.castSucc) := fun r =>
      hbelow _ (by simp)
    simp only [e, show Fin.castLE hj.le (Fin.last j) = (⟨j, by omega⟩ : Fin m) from rfl, hjj]
    ring
  have e1 := frameMinor_translate (B := B) (C := C) hU hMA (show j + 1 + b + c = m from h)
  have e2 := frameMinor_translate (B := B) (C := C) hU' hMA' (show j + 1 + b + c = m from h)
  simp only [reflectRatio, reflectTriple_vec]
  generalize frameMinor ![A, M * B, M * C] (j + 1) b c = x at e1
  generalize frameMinor ![reflectFrame A j t, M * B, M * C] (j + 1) b c = x' at e2
  generalize frameMinor ![A, B, C] (j + 1) b c = y at e1
  generalize frameMinor ![reflectFrame A j t, B, C] (j + 1) b c = y' at e2
  have hdet : U.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det hMA
    rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero] at this
    exact mul_ne_zero hM hA this
  rw [det_of_isUpperTriangular hU, Finset.prod_ne_zero_iff] at hdet
  have hd : HigherTeichmuller.diagProd U (j + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun r _ => by
      split_ifs
      exacts [hdet r (Finset.mem_univ r), one_ne_zero]
  have hd' : HigherTeichmuller.diagProd U' (j + 1) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hprod
    exact mul_ne_zero (hdet _ (Finset.mem_univ _)) hd hprod.symm
  rcases eq_or_ne x 0 with rfl | hx
  · have : y = 0 := by simpa [hM] using e1
    simp [this]
  · have hy : y ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at e1
      exact mul_ne_zero hd hx e1.symm
    field_simp
    refine mul_left_cancel₀ (mul_ne_zero hd' hM) ?_
    linear_combination (HigherTeichmuller.diagProd U' (j + 1) * U ⟨j + 1, hj⟩ ⟨j + 1, hj⟩ * x') * e1
      - (HigherTeichmuller.diagProd U' (j + 1) * x * U ⟨j, by omega⟩ ⟨j, by omega⟩) * e2
      - (HigherTeichmuller.diagProd U' (j + 1) * x * x') * hprod

end GarsideBaxter.DonaldsonThomas
