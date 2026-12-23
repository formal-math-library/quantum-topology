import Canon.Lemmas.Greene.BergeList
import Canon.Lemmas.Greene.Complementary

/-!
# The large families on the Berge list

In the seven large families the norm string of a vertex basis is made of a complementary pair of
strings `a`, `b₁ :: bs`; the numerators `num a` and `num a - den a` are then the two factors of the
types I and II, and the norm forms in the continuants give the types VII and VIII.

## Main statements

* `Greene.IsComplementary.isBergeI_join`, `isBergeI_glue`: types I.
* `Greene.IsComplementary.isBergeII_join`, `isBergeI_join_five`, `isBergeII_bridge`: type II and
  the sliver of type I beside it.
* `Greene.IsComplementary.isBergeVII_square`, `isBergeVIII_square_glue`: types VII and VIII.
-/

namespace Greene

namespace IsComplementary

variable {a bs bs₀ init : List ℤ} {b₁ x y : ℤ}

/-- The number `num a - den a` is positive. -/
theorem num_sub_den_pos (h : IsComplementary a (b₁ :: bs)) : 0 < num a - den a :=
  sub_pos.2 (den_nonneg_and_lt_num a h.two_le_and_ne_nil.1.1).2

/-- The numerators of the two branches are coprime. -/
theorem isCoprime_num_sub_den (a : List ℤ) : IsCoprime (num a - den a) (num a) := by
  have h := (isCoprime_num_den a).neg_right.add_mul_left_right 1
  rw [show -den a + num a * 1 = num a - den a by ring] at h
  exact h.symm

/-- The greatest common divisor of the doubles of the two numerators is two. -/
theorem gcd_two_mul (a : List ℤ) : Int.gcd (2 * (num a - den a)) (2 * num a) = 2 := by
  rw [Int.gcd_mul_left, Int.isCoprime_iff_gcd_eq_one.1 (isCoprime_num_sub_den a)]
  rfl

/-- The branch without its first entry has numerator at least two if it is not empty. -/
theorem two_le_num_sub_den (h : IsComplementary a (b₁ :: bs)) (hbs : bs ≠ []) :
    2 ≤ num a - den a := by
  rw [← h.num_tail_reverse, num_reverse]
  exact two_le_num bs (fun z hz => h.two_le_and_ne_nil.2.1 z (List.mem_cons_of_mem b₁ hz)) hbs

/-- The last step of the recursion when the last entry is two. -/
theorem num_concat_two (init : List ℤ) (z : ℤ) :
    num (init ++ [z] ++ [2]) = 2 * num (init ++ [z]) - num init := by
  rw [num_concat, contMat_concat_zero_one]
  ring

/-- **Proposition 6.4(3): type I with `p = i k + 1`.** In either orientation `k` is the numerator
of the string in front of the joining two. -/
theorem isBergeI_join (h : IsComplementary a (b₁ :: bs)) :
    IsBergeI (num (a ++ 2 :: bs.reverse)) (num a) ∧
      IsBergeI (num (a ++ 2 :: bs.reverse)) (num bs) := by
  have hP := num_pos a h.two_le_and_ne_nil.1.1
  have hr := h.num_sub_den_pos
  have hk : num bs = num a - den a := by rw [← num_reverse, h.num_tail_reverse]
  have hp : num (a ++ 2 :: bs.reverse) = num a * (num a - den a) + 1 := by
    simpa using (h.num_join 1).1
  rw [hp, hk]
  exact ⟨⟨num a - den a, hr, hP, isCoprime_num_sub_den a, Or.inl (by ring)⟩,
    ⟨num a, hP, hr, (isCoprime_num_sub_den a).symm, Or.inl (by ring)⟩⟩

/-- **Proposition 8.4(1,3): type I with `p = i k - 1`.** -/
theorem isBergeI_glue (h : IsComplementary (init ++ [x]) (b₁ :: (bs₀ ++ [y]))) :
    IsBergeI (num (init ++ (x + y) :: bs₀.reverse)) (num (init ++ [x])) ∧
      IsBergeI (num (init ++ (x + y) :: bs₀.reverse)) (num (bs₀ ++ [y])) := by
  have hP := num_pos _ h.two_le_and_ne_nil.1.1
  have hr := h.num_sub_den_pos
  have hk : num (bs₀ ++ [y]) = num (init ++ [x]) - den (init ++ [x]) := by
    rw [← num_reverse, h.num_tail_reverse]
  rw [h.num_glue.1, hk]
  exact ⟨⟨_, hr, hP, isCoprime_num_sub_den _, Or.inr (by ring)⟩,
    ⟨_, hP, hr, (isCoprime_num_sub_den _).symm, Or.inr (by ring)⟩⟩

/-- **Proposition 8.4(2): type II with `p = i k + 1`,** when both branches are present. -/
theorem isBergeII_join (h : IsComplementary a (b₁ :: bs)) (hbs : bs ≠ []) :
    IsBergeII (num (a ++ 5 :: bs.reverse)) (2 * num a) ∧
      IsBergeII (num (a ++ 5 :: bs.reverse)) (2 * num bs) := by
  have hP := two_le_num a h.two_le_and_ne_nil.1.1 h.two_le_and_ne_nil.1.2
  have hr := h.two_le_num_sub_den hbs
  have hk : num bs = num a - den a := by rw [← num_reverse, h.num_tail_reverse]
  have hp : num (a ++ 5 :: bs.reverse) = num a * (num a - den a) * 4 + 1 := by
    simpa using (h.num_join 4).1
  rw [hp, hk]
  exact ⟨⟨2 * (num a - den a), by omega, by omega, gcd_two_mul a, Or.inl (by ring)⟩,
    ⟨2 * num a, by omega, by omega, by rw [Int.gcd_comm]; exact gcd_two_mul a,
      Or.inl (by ring)⟩⟩

/-- **Proposition 8.4(2) with one empty branch: type I with `k = 2`.** -/
theorem isBergeI_join_five (h : IsComplementary a [b₁]) :
    IsBergeI (num (a ++ [5])) 2 := by
  have hP := num_pos a h.two_le_and_ne_nil.1.1
  have hr : num a - den a = 1 := by rw [← h.num_tail_reverse]; simp
  have hp : num (a ++ [5]) = num a * (num a - den a) * 4 + 1 := by
    simpa using (h.num_join 4).1
  rw [hp, hr]
  exact ⟨2 * num a + 1, by omega, two_pos, ⟨1, -num a, by ring⟩, Or.inr (by ring)⟩

/-- **Proposition 6.2(3): type II with `p = i k - 1`.** -/
theorem isBergeII_bridge (h : IsComplementary (init ++ [x]) (b₁ :: (bs₀ ++ [y]))) :
    IsBergeII (num (init ++ (x + 1) :: 2 :: 2 :: (y + 1) :: bs₀.reverse))
        (num (init ++ [x + 1, 2]) - num init) ∧
      IsBergeII (num (init ++ (x + 1) :: 2 :: 2 :: (y + 1) :: bs₀.reverse))
        (num (bs₀ ++ [y + 1, 2, 2]) - num (bs₀ ++ [y + 1])) := by
  have hP := two_le_num _ h.two_le_and_ne_nil.1.1 h.two_le_and_ne_nil.1.2
  have hr := h.two_le_num_sub_den (by simp)
  have hk : num (bs₀ ++ [y]) = num (init ++ [x]) - den (init ++ [x]) := by
    rw [← num_reverse, h.num_tail_reverse]
  have k1 : num (init ++ [x + 1, 2]) - num init = 2 * num (init ++ [x]) := by
    simp only [num_append, num_cons, den_cons, num_nil, den_nil]
    ring
  have k2 : num (bs₀ ++ [y + 1, 2, 2]) - num (bs₀ ++ [y + 1]) = 2 * num (bs₀ ++ [y]) := by
    simp only [num_append, num_cons, den_cons, num_nil, den_nil]
    ring
  have hp := (h.num_bridge 2).1
  simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at hp
  rw [hp, k1, k2, hk]
  exact ⟨⟨2 * (num (init ++ [x]) - den (init ++ [x])), by omega, by omega, gcd_two_mul _,
      Or.inr (by push_cast; ring)⟩,
    ⟨2 * num (init ++ [x]), by omega, by omega, by rw [Int.gcd_comm]; exact gcd_two_mul _,
      Or.inr (by push_cast; ring)⟩⟩

/-- **Proposition 7.5(1): type VII.** The basis vectors at the two ends meet `e₀`. -/
theorem isBergeVII_square (h : IsComplementary a (b₁ :: bs)) :
    IsBergeVII (num (a ++ (b₁ :: bs).reverse)) (num (a ++ bs.reverse) - 1) := by
  refine ⟨(num a - den a) ^ 2 - (num a - den a) * (contMat a 1 1 - contMat a 0 1) +
      (contMat a 1 1 - contMat a 0 1) ^ 2, ?_⟩
  have d := contMat_det a
  rw [h.num_square, num_append, h.num_tail_reverse, h.den_tail_reverse]
  simp only [num, den] at *
  linear_combination (-(2 : ℤ) + contMat a 0 0 * (contMat a 0 0 - contMat a 1 0) +
      contMat a 0 1 *
        (contMat a 0 0 - contMat a 1 0 + contMat a 0 1 - contMat a 1 1) -
      (contMat a 0 0 * contMat a 1 1 - contMat a 0 1 * contMat a 1 0 - 1)) * d

/-- **Proposition 8.3: type VIII.** The basis vectors at the two ends meet `e₀`; the class `k`
is taken with the other sign. -/
theorem isBergeVIII_square_glue
    (h : IsComplementary (init ++ [x]) (b₁ :: (bs₀ ++ [y]))) :
    IsBergeVIII (num (init ++ (x + y + 1) :: (b₁ :: bs₀).reverse))
      (-(num (init ++ (x + y + 1) :: bs₀.reverse) + 1)) := by
  set A := contMat (init ++ [x]) with hA
  refine ⟨(A 0 0 - A 1 0) ^ 2 + (A 0 0 - A 1 0) * (A 1 1 - A 0 1) - (A 1 1 - A 0 1) ^ 2, ?_⟩
  have hn := h.num_tail_reverse
  have hd := h.den_tail_reverse
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hn hd
  rw [num_cons] at hn
  rw [den_cons] at hd
  have hni := contMat_concat_zero_one init x
  have hP := num_concat init x
  have d := contMat_det (init ++ [x])
  have hp := num_square_glue (b₀ := b₁ :: bs₀) h
  have hk : num (init ++ (x + y + 1) :: bs₀.reverse) + 1 =
      A 0 0 * (A 0 0 - A 1 0) - A 0 1 * (A 0 0 - A 1 0) + A 0 1 * (A 1 1 - A 0 1) := by
    rw [num_append, num_cons, den_cons]
    simp only [num, den, ← hA] at *
    linear_combination contMat init 0 0 * hn + (contMat init 0 0 + A 0 0) * hd -
      contMat bs₀.reverse 0 0 * hP +
        (2 * (A 0 0 - A 1 0) + A 0 1 - A 1 1) * hni - d
  rw [hp, hk]
  simp only [num, ← hA] at *
  linear_combination (A 0 0 * (A 0 0 - A 1 0) - A 0 1 * (A 0 0 - A 1 0) +
      A 0 1 * (A 1 1 - A 0 1) - (A 0 0 * A 1 1 - A 0 1 * A 1 0) - 1) * d * (-1)

end IsComplementary

end Greene
