import Canon.Lemmas.Greene.ContinuedFraction

/-!
# Complementary strings

Two strings are complementary when they arise from `[2], [2]` by putting a two before one of them
while raising the first entry of the other by one.  These are the two strings of an expansion of
the empty standard basis.  Their continued fractions are `p / q` and `p / (p - q)`, and the
continuants of the concatenations that occur in the large families are quadratic in those of one
of them.

## Main definitions

* `Greene.IsComplementary a b`.

## Main statements

* `Greene.IsComplementary.reverse`: the reversed strings are complementary.
* `Greene.IsComplementary.contMat_eq`: the matrix of `b` from that of `a`.
* `Greene.IsComplementary.num_join`, `num_glue`, `num_bridge`, `num_square`, `num_square_glue`:
  numerators of the concatenations.
-/

namespace Greene

open Matrix

/-- Pairs of strings grown from `[2], [2]` by the two dual steps. -/
inductive IsComplementary : List ℤ → List ℤ → Prop
  | base : IsComplementary [2] [2]
  | left {a bs : List ℤ} {b : ℤ} :
      IsComplementary a (b :: bs) → IsComplementary (2 :: a) ((b + 1) :: bs)
  | right {as bb : List ℤ} {a : ℤ} :
      IsComplementary (a :: as) bb → IsComplementary ((a + 1) :: as) (2 :: bb)

namespace IsComplementary

variable {a b bs : List ℤ} {b₁ : ℤ}

/-- Complementarity is symmetric. -/
theorem symm (h : IsComplementary a b) : IsComplementary b a := by
  induction h with
  | base => exact base
  | left _ ih => exact ih.right
  | right _ ih => exact ih.left

/-- Both strings have entries at least two and are not empty. -/
theorem two_le_and_ne_nil (h : IsComplementary a b) :
    ((∀ x ∈ a, (2 : ℤ) ≤ x) ∧ a ≠ []) ∧ ((∀ x ∈ b, (2 : ℤ) ≤ x) ∧ b ≠ []) := by
  induction h with
  | base => simp
  | left _ ih =>
    obtain ⟨⟨ha, -⟩, hb, -⟩ := ih
    simp only [List.forall_mem_cons] at hb
    simp only [List.forall_mem_cons, ne_eq, reduceCtorEq, not_false_iff, and_true]
    exact ⟨⟨le_rfl, ha⟩, by linarith [hb.1], hb.2⟩
  | right _ ih =>
    obtain ⟨⟨ha, -⟩, hb, -⟩ := ih
    simp only [List.forall_mem_cons] at ha
    simp only [List.forall_mem_cons, ne_eq, reduceCtorEq, not_false_iff, and_true]
    exact ⟨⟨by linarith [ha.1], ha.2⟩, le_rfl, hb⟩

/-- Every non-empty string with entries at least two has a complementary string. -/
theorem exists_of_two_le : ∀ a : List ℤ, (∀ x ∈ a, (2 : ℤ) ≤ x) → a ≠ [] →
    ∃ b, IsComplementary a b
  | [], _, h => absurd rfl h
  | x :: as, h, _ => by
    obtain ⟨hx, has⟩ := List.forall_mem_cons.1 h
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, x = 2 + k := ⟨(x - 2).toNat, by omega⟩
    suffices ∃ b, IsComplementary (2 :: as) b by
      obtain ⟨b, hb⟩ := this
      revert h hx
      intro _ _
      clear * - hb
      induction k with
      | zero => exact ⟨b, by simpa using hb⟩
      | succ k ih =>
        obtain ⟨b', hb'⟩ := ih
        refine ⟨2 :: b', ?_⟩
        convert hb'.right using 2
        push_cast; ring
    cases as with
    | nil => exact ⟨[2], base⟩
    | cons y ys =>
      obtain ⟨b, hb⟩ := exists_of_two_le (y :: ys) has (List.cons_ne_nil y ys)
      obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hb.two_le_and_ne_nil.2.2
      exact ⟨(c + 1) :: cs, hb.left⟩

/-- Raising the first entry adds the second row of the matrix to the first. -/
theorem contMat_succ_cons (x : ℤ) (l : List ℤ) :
    contMat ((x + 1) :: l) = !![1, 1; 0, 1] * contMat (x :: l) := by
  rw [contMat_cons, contMat_cons, ← Matrix.mul_assoc]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix of the complementary string. -/
theorem contMat_eq (h : IsComplementary a b) :
    contMat b = !![1, 0; 1, -1] * contMat a * !![1, -1; 0, -1] := by
  induction h with
  | base =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [contMat_cons, Matrix.mul_apply, Fin.sum_univ_two]
  | left _ ih =>
    rw [contMat_succ_cons, ih, contMat_cons]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> ring
  | right _ ih =>
    rw [contMat_succ_cons, contMat_cons, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> ring

/-- Complementary strings have the same numerator. -/
theorem num_eq (h : IsComplementary a b) : num b = num a := by
  simp [num, h.contMat_eq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

/-- A step at the other end: a two after one string and the last entry of the other raised. -/
theorem left_concat (h : IsComplementary a b) :
    ∀ {init : List ℤ} {y : ℤ}, b = init ++ [y] →
      IsComplementary (a ++ [2]) (init ++ [y + 1]) := by
  induction h with
  | base =>
    intro init y e
    obtain ⟨rfl, rfl⟩ : init = [] ∧ y = 2 := by
      rcases init with _ | ⟨z, _ | ⟨w, l⟩⟩ <;> simp_all
    exact base.left
  | left _ ih =>
    intro init y e
    rcases init with _ | ⟨z, init⟩
    · obtain ⟨rfl, rfl⟩ : _ + 1 = y ∧ _ = [] := List.cons_eq_cons.1 e
      exact (ih (init := []) rfl).left
    · obtain ⟨rfl, rfl⟩ : _ + 1 = z ∧ _ = init ++ [y] := List.cons_eq_cons.1 e
      exact (ih (init := _ :: init) rfl).left
  | right h ih =>
    intro init y e
    rcases init with _ | ⟨z, init⟩
    · exact absurd (List.cons_eq_cons.1 e).2 h.two_le_and_ne_nil.2.2
    · obtain ⟨rfl, rfl⟩ : 2 = z ∧ _ = init ++ [y] := List.cons_eq_cons.1 e
      exact (ih rfl).right

/-- Reversing both strings keeps them complementary. -/
theorem reverse (h : IsComplementary a b) : IsComplementary a.reverse b.reverse := by
  induction h with
  | base => exact base
  | left _ ih => simpa using ih.left_concat (List.reverse_cons ..)
  | right _ ih => simpa using (ih.symm.left_concat (List.reverse_cons ..)).symm

/-- The denominators of complementary strings add to the numerator. -/
theorem den_eq (h : IsComplementary a b) : den b = num a - den a := by
  simp [num, den, h.contMat_eq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  ring

/-- The denominator of the reversed complementary string. -/
theorem den_reverse_eq (h : IsComplementary a b) : den b.reverse = num a + contMat a 0 1 := by
  simp [den_reverse, num, h.contMat_eq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  ring

/-- The complementary string without its first entry has numerator `num a - den a`. -/
theorem num_tail_reverse (h : IsComplementary a (b₁ :: bs)) :
    num bs.reverse = num a - den a := by
  rw [num_reverse, ← den_cons b₁ bs, h.den_eq]

/-- The denominator of that string reversed. -/
theorem den_tail_reverse (h : IsComplementary a (b₁ :: bs)) :
    den bs.reverse = num a - den a + contMat a 0 1 - contMat a 1 1 := by
  have h11 : contMat (b₁ :: bs) 1 1 = contMat bs 0 1 := by
    simp [contMat_cons, Matrix.mul_apply, Fin.sum_univ_two]
  rw [den_reverse, ← h11, h.contMat_eq]
  simp [num, den, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  ring

/-- Numerator and denominator of a complementary pair joined by the entry `t + 1`. -/
theorem num_join (h : IsComplementary a (b₁ :: bs)) (t : ℤ) :
    num (a ++ (t + 1) :: bs.reverse) = num a * (num a - den a) * t + 1 ∧
      den (a ++ (t + 1) :: bs.reverse) = den a * (num a - den a) * t + 1 := by
  rw [num_append, den_append, num_cons, den_cons, h.num_tail_reverse, h.den_tail_reverse]
  have := contMat_det a
  simp only [num, den] at *
  constructor <;> linear_combination this

/-- Adding one to the last entry adds to the first column the negative of the second. -/
theorem contMat_raise_last (l : List ℤ) (x : ℤ) :
    contMat (l ++ [x + 1]) = contMat (l ++ [x]) * !![1, 0; -1, 1] := by
  simp only [contMat_append, Matrix.mul_assoc]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [contMat_cons, Matrix.mul_apply, Fin.sum_univ_two]

/-- Numerator and denominator of the pair glued at the ends by adding them. -/
theorem num_glue {init bs₀ : List ℤ} {x y : ℤ}
    (h : IsComplementary (init ++ [x]) (b₁ :: (bs₀ ++ [y]))) :
    num (init ++ (x + y) :: bs₀.reverse) =
        num (init ++ [x]) * (num (init ++ [x]) - den (init ++ [x])) - 1 ∧
      den (init ++ (x + y) :: bs₀.reverse) =
        den (init ++ [x]) * (num (init ++ [x]) - den (init ++ [x])) - 1 := by
  have hz : contMat (init ++ [x] ++ 0 :: y :: bs₀.reverse) =
      -contMat (init ++ (x + y) :: bs₀.reverse) := by
    simp only [List.append_assoc, List.singleton_append, contMat_append, contMat_cons,
      ← Matrix.mul_assoc, ← Matrix.mul_neg]
    simp only [Matrix.mul_assoc]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> ring
  obtain ⟨h0, h1⟩ := h.num_join (-1)
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at h0 h1
  simp only [num, den, show (-1 : ℤ) + 1 = 0 from rfl, hz, Matrix.neg_apply] at h0 h1 ⊢
  constructor <;> linarith

/-- Numerator and denominator of the pair joined by twos after raising the two inner ends. -/
theorem num_bridge {init bs₀ : List ℤ} {x y : ℤ}
    (h : IsComplementary (init ++ [x]) (b₁ :: (bs₀ ++ [y]))) (t : ℕ) :
    num (init ++ (x + 1) :: (List.replicate t 2 ++ (y + 1) :: bs₀.reverse)) =
        num (init ++ [x]) * (num (init ++ [x]) - den (init ++ [x])) * (t + 2) - 1 ∧
      den (init ++ (x + 1) :: (List.replicate t 2 ++ (y + 1) :: bs₀.reverse)) =
        den (init ++ [x]) * (num (init ++ [x]) - den (init ++ [x])) * (t + 2) - 1 := by
  have hn := h.num_tail_reverse
  have hd := h.den_tail_reverse
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hn hd
  rw [num_cons] at hn
  rw [den_cons] at hd
  have e : init ++ (x + 1) :: (List.replicate t 2 ++ (y + 1) :: bs₀.reverse) =
      (init ++ [x + 1]) ++ (List.replicate t 2 ++ (y + 1) :: bs₀.reverse) := by simp
  set A := contMat (init ++ [x]) with hA
  have hm : contMat (init ++ [x + 1]) = !![A 0 0 - A 0 1, A 0 1; A 1 0 - A 1 1, A 1 1] := by
    rw [contMat_raise_last, ← hA]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
  have hT : contMat (List.replicate t 2) = !![(t : ℤ) + 1, -t; t, 1 - t] :=
    contMat_replicate_two t
  have d := contMat_det (init ++ [x])
  rw [← hA] at d
  have n0 : num (init ++ [x + 1]) = A 0 0 - A 0 1 := by simp [num, hm]
  have d0 : den (init ++ [x + 1]) = A 1 0 - A 1 1 := by simp [den, hm]
  have n1 : num (List.replicate t 2) = (t : ℤ) + 1 := by simp [num, hT]
  have d1 : den (List.replicate t 2) = t := by simp [den, hT]
  have hn' : num (init ++ [x]) = A 0 0 := rfl
  have hd' : den (init ++ [x]) = A 1 0 := rfl
  rw [hn', hd'] at hn hd ⊢
  rw [e, num_append (init ++ [x + 1]), den_append (init ++ [x + 1]), num_append (List.replicate t 2),
    den_append (List.replicate t 2), num_cons (y + 1), den_cons (y + 1), n0, d0, n1, d1, hm, hT]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one]
  constructor
  · linear_combination
      ((A 0 0 - A 0 1) * (t + 1) + A 0 1 * t) * (hn + hd) +
        (-(A 0 0 - A 0 1) * t + A 0 1 * (1 - t)) * hd - d
  · linear_combination
      ((A 1 0 - A 1 1) * (t + 1) + A 1 1 * t) * (hn + hd) +
        (-(A 1 0 - A 1 1) * t + A 1 1 * (1 - t)) * hd - d

/-- The pair set end to end: the numerator is a norm form in the two last numerators. -/
theorem num_square (h : IsComplementary a b) :
    num (a ++ b.reverse) = num a ^ 2 + num a * contMat a 0 1 + contMat a 0 1 ^ 2 := by
  rw [num_append, num_reverse, h.num_eq, h.den_reverse_eq]
  ring

/-- The pair glued at the ends by adding them and one. -/
theorem num_square_glue {init b₀ : List ℤ} {x y : ℤ}
    (h : IsComplementary (init ++ [x]) (b₀ ++ [y])) :
    num (init ++ (x + y + 1) :: b₀.reverse) =
      num (init ++ [x]) ^ 2 - num (init ++ [x]) * contMat (init ++ [x]) 0 1 -
        contMat (init ++ [x]) 0 1 ^ 2 := by
  have hn : num (b₀ ++ [y]).reverse = num (init ++ [x]) := by rw [num_reverse, h.num_eq]
  have hd := h.den_reverse_eq
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hn hd
  rw [num_cons] at hn
  rw [den_cons] at hd
  have hA : contMat (init ++ [x]) 0 1 = -num init := contMat_concat_zero_one init x
  have hA0 := num_concat init x
  rw [num_append, num_cons, den_cons]
  linear_combination num init * hn - num b₀.reverse * hA0 +
    (num init + num (init ++ [x])) * hd +
    (2 * num (init ++ [x]) + contMat (init ++ [x]) 0 1) * hA

end IsComplementary

end Greene
