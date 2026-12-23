import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.CycleRun
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.PositiveRun
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The coordinates after the run along an oriented cycle

For values `y` along a cycle with `N` vertices let `D` be the gaps with `y i = D (i - 1) / D i`,
continued over a period with a twist, and `S i` the sum of the `N` gaps from `i` on.  The run
along the cycle returns to the matrix, with the first two vertices exchanged, and multiplies the
coordinate at a vertex by powers of the ratios `S i / S (i + 1)`; the exponents are the
potential of the arrows between the vertex and the cycle.

## Main definitions

* `cycleRatio`: the ratio `S i / S (i + 1)`.
* `IsMutationCycle`: a balanced oriented cycle in a matrix.
* `IsCycleWeight`: the normalised potential of a vertex.

## Main statements

* `foldl_cycleRun`: the matrix returns.
* `xMutationRun_cycleRun`: the new coordinates.
* `exists_xMutationRun_cycleRun`: the same in every field.
* `cycleRatio_eq_of_recurrence`: the ratios of a twisted periodic
  solution of the recurrence of the gaps.
-/

open Cluster Finset

namespace GarsideBaxter.DonaldsonThomas

section Sums

variable {K : Type*} [Field K] (y : ℕ → K) (N : ℕ)

/-- The gap after the `i`-th point. -/
def cycleGap (i : ℕ) : K :=
  ∏ l ∈ range i, (y (l + 1))⁻¹

/-- The factor by which the gaps grow over one turn. -/
def cycleTwist : K :=
  ∏ l ∈ range N, (y l)⁻¹

/-- The sum of the gaps over one turn from `i` on. -/
def cycleSum (i : ℕ) : K :=
  ∑ j ∈ Ico i N, cycleGap y j + cycleTwist y N * ∑ j ∈ range i, cycleGap y j

/-- The ratio of the sums of the gaps at two adjacent points. -/
def cycleRatio (i : ℕ) : K :=
  cycleSum y N i / cycleSum y N (i + 1)

/-- The recursion of the gaps. -/
theorem cycleGap_succ (i : ℕ) : cycleGap y (i + 1) = cycleGap y i * (y (i + 1))⁻¹ :=
  prod_range_succ _ i

/-- Adjacent sums differ by a multiple of the gap. -/
theorem cycleSum_sub {i : ℕ} (hi : i < N) :
    cycleSum y N i - cycleSum y N (i + 1) = (1 - cycleTwist y N) * cycleGap y i := by
  rw [cycleSum, cycleSum, sum_eq_sum_Ico_succ_bot hi, sum_range_succ]
  ring

/-- The sum after one turn. -/
theorem cycleSum_self : cycleSum y N N = cycleTwist y N * cycleSum y N 0 := by
  rw [cycleSum, cycleSum, Ico_self, sum_empty, zero_add, ← range_eq_Ico, range_zero, sum_empty,
    mul_zero, add_zero]

/-- The ratios depend on the values before `N` only. -/
theorem cycleRatio_congr {y' : ℕ → K} (h : ∀ i < N, y i = y' i) {i : ℕ} (hi : i < N) :
    cycleRatio y N i = cycleRatio y' N i := by
  have hgap : ∀ l < N, cycleGap y l = cycleGap y' l := fun l hl =>
    prod_congr rfl fun a ha => by rw [h (a + 1) (by have := mem_range.1 ha; omega)]
  have hsum : ∀ l ≤ N, cycleSum y N l = cycleSum y' N l := fun l hl => by
    rw [cycleSum, cycleSum, cycleTwist, cycleTwist,
      prod_congr rfl fun a ha => by rw [h a (mem_range.1 ha)],
      sum_congr rfl fun a ha => hgap a (mem_Ico.1 ha).2,
      sum_congr rfl fun a ha => hgap a (by have := mem_range.1 ha; omega)]
  rw [cycleRatio, cycleRatio, hsum i hi.le, hsum (i + 1) hi]

end Sums

section Positive

variable {y : ℕ → ℝ} {N : ℕ}

/-- The gaps of positive values are positive. -/
theorem cycleGap_pos (hy : ∀ i < N, 0 < y i) {i : ℕ} (hi : i < N) : 0 < cycleGap y i :=
  prod_pos fun l hl => inv_pos.2 (hy _ (by have := mem_range.1 hl; omega))

/-- The twist of positive values is positive. -/
theorem cycleTwist_pos (hy : ∀ i < N, 0 < y i) : 0 < cycleTwist y N :=
  prod_pos fun _ hl => inv_pos.2 (hy _ (mem_range.1 hl))

/-- The sums of positive values are positive. -/
theorem cycleSum_pos (hy : ∀ i < N, 0 < y i) (hN : 0 < N) {i : ℕ} (hi : i ≤ N) :
    0 < cycleSum y N i := by
  have h0 : 0 ≤ cycleTwist y N * ∑ j ∈ range i, cycleGap y j :=
    mul_nonneg (cycleTwist_pos hy).le <| sum_nonneg fun j hj =>
      (cycleGap_pos hy (by have := mem_range.1 hj; omega)).le
  rcases hi.eq_or_lt with rfl | h
  · simp only [cycleSum, Ico_self, sum_empty, zero_add]
    exact mul_pos (cycleTwist_pos hy) <| sum_pos
      (fun j hj => cycleGap_pos hy (mem_range.1 hj)) (nonempty_range_iff.2 hN.ne')
  · exact add_pos_of_pos_of_nonneg
      (sum_pos (fun j hj => cycleGap_pos hy (mem_Ico.1 hj).2) (nonempty_Ico.2 h)) h0

/-- The ratios of positive values are positive. -/
theorem cycleRatio_pos (hy : ∀ i < N, 0 < y i) {i : ℕ} (hi : i < N) : 0 < cycleRatio y N i :=
  div_pos (cycleSum_pos hy (by omega) hi.le) (cycleSum_pos hy (by omega) hi)

/-- The values after the mutation at the last vertex of a cycle with `n + 3` vertices. -/
noncomputable def shrinkValue (y : ℕ → ℝ) (n i : ℕ) : ℝ :=
  y i * (if i = 0 then 1 + y (n + 2) else 1) *
    if i = n + 1 then (1 + (y (n + 2))⁻¹)⁻¹ else 1

variable {n : ℕ}

/-- Shrinking the cycle keeps the gaps before the last one. -/
theorem cycleGap_shrink {i : ℕ} (hi : i < n + 1) :
    cycleGap (shrinkValue y n) i = cycleGap y i :=
  prod_congr rfl fun l hl => by
    have := mem_range.1 hl
    simp [shrinkValue, show l ≠ n by omega]

/-- Shrinking the cycle adds the last two gaps. -/
theorem cycleGap_shrink_last (hy : ∀ i < n + 3, 0 < y i) :
    cycleGap (shrinkValue y n) (n + 1) = cycleGap y (n + 1) + cycleGap y (n + 2) := by
  have h1 := (hy (n + 1) (by omega)).ne'
  have h2 := (hy (n + 2) (by omega)).ne'
  rw [cycleGap_succ, cycleGap_shrink (Nat.lt_succ_self n), cycleGap_succ y (n + 1),
    cycleGap_succ y n]
  simp only [shrinkValue, Nat.add_one_ne_zero, if_false, if_true, mul_one]
  field_simp

/-- Shrinking the cycle keeps the twist. -/
theorem cycleTwist_shrink (hy : ∀ i < n + 3, 0 < y i) :
    cycleTwist (shrinkValue y n) (n + 2) = cycleTwist y (n + 3) := by
  have hz := hy (n + 2) (by omega)
  have hmid : ∀ l ∈ range n, (shrinkValue y n (l + 1))⁻¹ = (y (l + 1))⁻¹ := fun l hl => by
    have := mem_range.1 hl
    simp [shrinkValue, show l ≠ n by omega]
  rw [cycleTwist, cycleTwist, prod_range_succ, prod_range_succ', prod_congr rfl hmid,
    prod_range_succ (fun l => (y l)⁻¹) (n + 2), prod_range_succ (fun l => (y l)⁻¹) (n + 1),
    prod_range_succ']
  simp only [shrinkValue, Nat.add_one_ne_zero, if_false, if_true, mul_one,
    show (0 : ℕ) ≠ n + 1 by omega]
  have := (hy 0 (by omega)).ne'
  have := (hy (n + 1) (by omega)).ne'
  have := hz.ne'
  have : (1 : ℝ) + y (n + 2) ≠ 0 := by positivity
  field_simp
  ring

/-- Shrinking the cycle keeps the sums before the last one. -/
theorem cycleSum_shrink (hy : ∀ i < n + 3, 0 < y i) {i : ℕ} (hi : i ≤ n + 1) :
    cycleSum (shrinkValue y n) (n + 2) i = cycleSum y (n + 3) i := by
  rw [cycleSum, cycleSum, cycleTwist_shrink hy, sum_Ico_succ_top hi, cycleGap_shrink_last hy,
    sum_Ico_succ_top (show i ≤ n + 2 by omega), sum_Ico_succ_top hi,
    sum_congr rfl fun j hj => cycleGap_shrink (mem_Ico.1 hj).2,
    sum_congr rfl fun j hj => cycleGap_shrink (y := y) (n := n)
      (show j < n + 1 by have := mem_range.1 hj; omega)]
  ring

/-- Shrinking the cycle keeps the last sum. -/
theorem cycleSum_shrink_self (hy : ∀ i < n + 3, 0 < y i) :
    cycleSum (shrinkValue y n) (n + 2) (n + 2) = cycleSum y (n + 3) (n + 3) := by
  rw [cycleSum_self, cycleSum_self, cycleTwist_shrink hy, cycleSum_shrink hy (Nat.zero_le _)]

/-- Shrinking the cycle keeps the ratios before the last one. -/
theorem cycleRatio_shrink (hy : ∀ i < n + 3, 0 < y i) {i : ℕ} (hi : i < n + 1) :
    cycleRatio (shrinkValue y n) (n + 2) i = cycleRatio y (n + 3) i := by
  rw [cycleRatio, cycleRatio, cycleSum_shrink hy hi.le, cycleSum_shrink hy hi]

/-- Shrinking the cycle multiplies the last two ratios. -/
theorem cycleRatio_shrink_last (hy : ∀ i < n + 3, 0 < y i) :
    cycleRatio (shrinkValue y n) (n + 2) (n + 1) =
      cycleRatio y (n + 3) (n + 1) * cycleRatio y (n + 3) (n + 2) := by
  rw [cycleRatio, cycleRatio, cycleRatio, cycleSum_shrink hy le_rfl, cycleSum_shrink_self hy,
    div_mul_div_cancel₀ (cycleSum_pos hy (by omega) (show n + 2 ≤ n + 3 by omega)).ne']

/-- The powers of the ratios of the shorter cycle in those of the longer one. -/
theorem prod_cycleRatio_shrink (hy : ∀ i < n + 3, 0 < y i) (e : ℕ → ℤ) :
    ∏ i ∈ range (n + 2), cycleRatio (shrinkValue y n) (n + 2) i ^ e (cycleNext (n + 2) i) =
      (∏ i ∈ range (n + 1), cycleRatio y (n + 3) i ^ e (i + 1)) *
        (cycleRatio y (n + 3) (n + 1) * cycleRatio y (n + 3) (n + 2)) ^ e 0 := by
  rw [prod_range_succ, cycleRatio_shrink_last hy, cycleNext, if_pos rfl]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  rw [cycleRatio_shrink hy hi, cycleNext, if_neg (by omega)]

/-- The two binomials of the last mutation, in the ratios. -/
theorem one_add_last (hy : ∀ i < n + 3, 0 < y i) :
    let w := (y (n + 2))⁻¹ * (cycleRatio y (n + 3) (n + 1) * cycleRatio y (n + 3) (n + 2))
    1 + w = (1 + (y (n + 2))⁻¹) * cycleRatio y (n + 3) (n + 2) ∧
      1 + w⁻¹ = (1 + y (n + 2)) / cycleRatio y (n + 3) (n + 1) := by
  have hz := (hy (n + 2) (by omega)).ne'
  have h1 := (cycleSum_pos hy (by omega) (show n + 1 ≤ n + 3 by omega)).ne'
  have h2 := (cycleSum_pos hy (by omega) (show n + 2 ≤ n + 3 by omega)).ne'
  have h3 := (cycleSum_pos hy (by omega) (le_refl (n + 3))).ne'
  have e1 := cycleSum_sub y (n + 3) (show n + 1 < n + 3 by omega)
  have e2 := cycleSum_sub y (n + 3) (show n + 2 < n + 3 by omega)
  rw [cycleGap_succ] at e2
  have key : cycleSum y (n + 3) (n + 1) - cycleSum y (n + 3) (n + 2) =
      y (n + 2) * (cycleSum y (n + 3) (n + 2) - cycleSum y (n + 3) (n + 3)) := by
    rw [e1, e2]
    field_simp
  simp only [cycleRatio]
  constructor <;> field_simp <;> linear_combination key

end Positive

variable {I : Type*} [DecidableEq I]

/-- The vertices `v 0, …, v (N - 1)` form an oriented cycle in the skew matrix `ε` and every other
vertex has as many arrows to it as from it. -/
structure IsMutationCycle (ε : Matrix I I ℤ) (v : ℕ → I) (N : ℕ) : Prop where
  skew : ∀ a b, ε b a = -ε a b
  injOn : Set.InjOn v (Set.Iio N)
  arrows : ∀ i < N, ∀ j < N, ε (v i) (v j) = cycleArrows N i j
  balanced : ∀ j, (∀ i < N, j ≠ v i) → ∑ i ∈ range N, ε (v i) j = 0

/-- The potential of the `k`-th vertex of the cycle: minus one at it and at the next one. -/
def cycleWeight (N k i : ℕ) : ℤ :=
  -(if i = k then 1 else 0) - if i = cycleNext N k then 1 else 0

/-- `d` is the potential of the arrows between the cycle and the vertex `j`, with least value zero
off the cycle and `cycleWeight` on it. -/
def IsCycleWeight (ε : Matrix I I ℤ) (v : ℕ → I) (N : ℕ) (j : I) (d : ℕ → ℤ) : Prop :=
  (∀ i < N, ε (v i) j = d i - d (cycleNext N i)) ∧
    ((∃ k < N, j = v k ∧ ∀ i < N, d i = cycleWeight N k i) ∨
      ((∀ i < N, j ≠ v i) ∧ (∀ i < N, 0 ≤ d i) ∧ ∃ i < N, d i = 0))

omit [DecidableEq I] in
/-- The matrix of a cycle has zero diagonal. -/
theorem IsMutationCycle.diag {ε : Matrix I I ℤ} {v : ℕ → I} {N : ℕ} (h : IsMutationCycle ε v N)
    (a : I) : ε a a = 0 := by
  have := h.skew a a
  omega

omit [DecidableEq I] in
/-- A cycle is a mutation cycle in every submatrix that contains it. -/
theorem IsMutationCycle.submatrix {J : Type*} {ε : Matrix J J ℤ} {f : I → J}
    (hf : Function.Injective f) {v : ℕ → I} {N : ℕ}
    (h : IsMutationCycle ε (fun u => f (v u)) N) : IsMutationCycle (ε.submatrix f f) v N where
  skew a b := h.skew (f a) (f b)
  injOn _ ha _ hb e := h.injOn ha hb (congrArg f e)
  arrows := h.arrows
  balanced j hj := h.balanced (f j) fun i hi e => hj i hi (hf e)

variable {ε : Matrix I I ℤ} {v : ℕ → I} {n : ℕ}

omit [DecidableEq I] in
/-- The exchange of the first two points fixes the last one. -/
theorem swap_apply_last (hv : Set.InjOn v (Set.Iio (n + 3))) [DecidableEq I] :
    Equiv.swap (v 0) (v 1) (v (n + 2)) = v (n + 2) :=
  Equiv.swap_apply_of_ne_of_ne (ne_last hv (by omega)).symm (ne_last hv (by omega)).symm

/-- After the mutation at the last vertex the others form a mutation cycle. -/
theorem IsMutationCycle.shrink (h : IsMutationCycle ε v (n + 3)) :
    IsMutationCycle (matrixMutation id ε (v (n + 2))) v (n + 2) := by
  set z := v (n + 2) with hz
  have hne : ∀ i < n + 2, v i ≠ z := fun i hi => ne_last h.injOn hi
  refine ⟨fun a b => ?_, h.injOn.mono (Set.Iio_subset_Iio (by omega)), fun i hi j hj => ?_,
    fun j hj => ?_⟩
  · by_cases hab : a = z ∨ b = z
    · rw [matrixMutation_of_eq id ε z b a hab.symm, matrixMutation_of_eq id ε z a b hab, h.skew]
    · rw [not_or] at hab
      rw [matrixMutation_of_ne id ε z b a hab.2 hab.1, matrixMutation_of_ne id ε z a b hab.1 hab.2,
        id, h.skew a b, h.skew z b, h.skew a z]
      simp only [neg_neg]
      ring
  · rw [matrixMutation_of_ne id ε z _ _ (hne i hi) (hne j hj), id,
      h.arrows i (by omega) j (by omega), h.arrows i (by omega) (n + 2) (by omega),
      h.arrows (n + 2) (by omega) j (by omega), cycleArrows_to_last hi, cycleArrows_last hj,
      cycleArrows_shrink hi hj]
    split_ifs <;> simp <;> omega
  · rcases eq_or_ne j z with rfl | hjz
    · have hsum : ∀ i ∈ range (n + 2), matrixMutation id ε z (v i) z =
          (if i = 0 then 1 else 0) - if i = n + 1 then 1 else 0 := fun i hi => by
        have hi := mem_range.1 hi
        rw [matrixMutation_of_eq id ε z _ z (.inr rfl), h.arrows i (by omega) (n + 2) (by omega),
          cycleArrows_to_last hi, neg_sub]
      rw [sum_congr rfl hsum, sum_sub_distrib, sum_ite_eq', sum_ite_eq']
      simp
    · have hoff : ∀ i < n + 3, j ≠ v i := fun i hi => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        exacts [hj i hi, hjz]
      have hbal := h.balanced j hoff
      rw [sum_range_succ] at hbal
      have hsum : ∀ i ∈ range (n + 2), matrixMutation id ε z (v i) j = ε (v i) j +
          ((if i = n + 1 then max (ε z j) 0 else 0) + if i = 0 then min (ε z j) 0 else 0) := by
        intro i hi
        have hi := mem_range.1 hi
        rw [matrixMutation_of_ne id ε z _ j (hne i hi) hjz, id,
          h.arrows i (by omega) (n + 2) (by omega), cycleArrows_to_last hi, add_assoc]
        congr 1
        split_ifs <;> simp <;> omega
      rw [sum_congr rfl hsum, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']
      simp only [mem_range, Nat.lt_succ_self, if_true, show 0 < n + 2 by omega, ← hz] at hbal ⊢
      omega

omit [DecidableEq I] in
/-- The run of a longer cycle wraps that of the shorter one. -/
theorem cycleRun_succ (v : ℕ → I) (n : ℕ) :
    cycleRun v (n + 1) = v (n + 2) :: cycleRun v n ++ [v (n + 2)] :=
  rfl

/-- **The run along the cycle returns to the matrix, with the first two vertices exchanged.** -/
theorem foldl_cycleRun : ∀ (n : ℕ) (ε : Matrix I I ℤ), IsMutationCycle ε v (n + 2) →
    (cycleRun v n).foldl (matrixMutation id) ε =
      Matrix.reindex (Equiv.swap (v 0) (v 1)) (Equiv.swap (v 0) (v 1)) ε := by
  intro n
  induction n with
  | zero =>
    intro ε h
    have h01 : ε (v 0) (v 1) = 0 := by
      rw [h.arrows 0 (by omega) 1 (by omega)]
      rfl
    have h10 : ε (v 1) (v 0) = 0 := by rw [h.skew, h01, neg_zero]
    have hne : v 0 ≠ v 1 := fun e => absurd (h.injOn (by simp) (by simp) e) (by omega)
    have hopp : ∀ j, j ≠ v 0 → j ≠ v 1 → ε (v 1) j = -ε (v 0) j := fun j h0 h1 => by
      have hb := h.balanced j fun i hi => by interval_cases i <;> assumption
      simp [sum_range_succ] at hb
      omega
    have hopp' : ∀ j, j ≠ v 0 → j ≠ v 1 → ε j (v 1) = -ε j (v 0) := fun j h0 h1 => by
      rw [h.skew (v 1) j, hopp j h0 h1, h.skew (v 0) j]
    rw [cycleRun, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    ext a b
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_swap]
    have hcases : ∀ a : I, a = v 0 ∨ a = v 1 ∨ (a ≠ v 0 ∧ a ≠ v 1) := fun a => by tauto
    have hn := hne.symm
    rcases hcases a with rfl | rfl | ⟨a0, a1⟩ <;> rcases hcases b with rfl | rfl | ⟨b0, b1⟩
    all_goals simp [matrixMutation_of_eq, matrixMutation_of_ne, h.diag,
      Equiv.swap_apply_of_ne_of_ne, *]
    linear_combination ε (v 0) b * max_zero_sub_max_neg_zero (ε a (v 0)) -
      ε a (v 0) * max_zero_sub_max_neg_zero (ε (v 0) b)
  | succ n ih =>
    intro ε h
    rw [cycleRun_succ, List.cons_append, List.foldl_cons, List.foldl_append, ih _ h.shrink,
      List.foldl_cons, List.foldl_nil]
    nth_rw 2 [← swap_apply_last h.injOn]
    rw [matrixMutation_reindex, matrixMutation_matrixMutation]

/-- The binomial of one mutation at a positive value. -/
theorem binomial_eq (e : ℤ) (w : ℝ) :
    (1 + w ^ (-Int.sign e)) ^ (-e) =
      (1 + w) ^ max (-e) 0 * ((1 + w⁻¹) ^ max e 0)⁻¹ := by
  rcases lt_trichotomy e 0 with he | rfl | he
  · rw [Int.sign_eq_neg_one_of_neg he, max_eq_left (by omega), max_eq_right he.le]
    simp
  · simp
  · rw [Int.sign_eq_one_of_pos he, max_eq_right (by omega), max_eq_left he.le]
    simp

/-- The successor inside the cycle. -/
theorem cycleNext_of_lt {i : ℕ} (h : i + 1 < n) : cycleNext n i = i + 1 :=
  if_neg h.ne

/-- The successor of the last point is the first. -/
theorem cycleNext_last : cycleNext (n + 1) n = 0 :=
  if_pos rfl

/-- The potential of a vertex after the mutation at the last vertex. -/
theorem IsCycleWeight.shrink (h : IsMutationCycle ε v (n + 3)) {j : I} {d : ℕ → ℤ}
    (hd : IsCycleWeight ε v (n + 3) j d) (hjz : j ≠ v (n + 2)) :
    IsCycleWeight (matrixMutation id ε (v (n + 2))) v (n + 2) j
      fun i => if i = 0 then min (d 0) (d (n + 2)) else d i := by
  set z := v (n + 2) with hz
  obtain ⟨hdiff, hcase⟩ := hd
  refine ⟨fun i hi => ?_, ?_⟩
  · have hzj := hdiff (n + 2) (by omega)
    rw [cycleNext_last, ← hz] at hzj
    rw [matrixMutation_of_ne id ε z _ j (ne_last h.injOn hi) hjz, id, hzj, hdiff i (by omega),
      h.arrows i (by omega) (n + 2) (by omega), cycleArrows_to_last hi,
      cycleNext_of_lt (show i + 1 < n + 3 by omega)]
    rcases eq_or_ne i (n + 1) with rfl | hi'
    · rw [cycleNext_last]
      simp
      omega
    · rw [cycleNext_of_lt (show i + 1 < n + 2 by omega)]
      simp only [Nat.add_one_ne_zero, if_false]
      split_ifs <;> simp_all
      all_goals omega
  · rcases hcase with ⟨k, hk, rfl, hw⟩ | ⟨hoff, h0, i₀, hi₀, hd₀⟩
    · have hk' : k < n + 2 := by
        by_contra hk'
        exact hjz (by rw [show k = n + 2 by omega])
      refine .inl ⟨k, hk', rfl, fun i hi => ?_⟩
      simp only [hw 0 (by omega), hw (n + 2) (by omega), hw i (by omega), cycleWeight,
        cycleNext_of_lt (show k + 1 < n + 3 by omega)]
      rcases eq_or_ne k (n + 1) with rfl | hk1
      · rw [cycleNext_last]
        split_ifs <;> simp_all
      · rw [cycleNext_of_lt (show k + 1 < n + 2 by omega)]
        split_ifs <;> simp_all
        all_goals omega
    · refine .inr ⟨fun i hi => hoff i (by omega), fun i hi => ?_, ?_⟩
      · have := h0 0 (by omega)
        have := h0 (n + 2) (by omega)
        have := h0 i (by omega)
        dsimp only
        split_ifs <;> omega
      · have := h0 0 (by omega)
        have := h0 (n + 2) (by omega)
        by_cases h' : i₀ = 0 ∨ i₀ = n + 2
        · refine ⟨0, by omega, ?_⟩
          rcases h' with rfl | rfl <;> simp <;> omega
        · exact ⟨i₀, by omega, by simp [show i₀ ≠ 0 by omega, hd₀]⟩

/-- The potential of the last vertex in the shorter cycle. -/
theorem IsMutationCycle.weight_last (h : IsMutationCycle ε v (n + 3)) :
    IsCycleWeight (matrixMutation id ε (v (n + 2))) v (n + 2) (v (n + 2))
      fun i => if i = 0 then 1 else 0 := by
  refine ⟨fun i hi => ?_, .inr ⟨fun i hi => (ne_last h.injOn hi).symm,
    fun i _ => by dsimp only; split_ifs <;> omega, 1, by omega, rfl⟩⟩
  rw [matrixMutation_of_eq id ε _ _ _ (.inr rfl), h.arrows i (by omega) (n + 2) (by omega),
    cycleArrows_to_last hi, neg_sub]
  rcases eq_or_ne i (n + 1) with rfl | hi'
  · simp [cycleNext_last]
  · simp [cycleNext_of_lt (show i + 1 < n + 2 by omega), hi']

/-- The coordinates after the run along a cycle with two vertices. -/
theorem xMutationRun_cycleRun_zero {ε : Matrix I I ℤ} (h : IsMutationCycle ε v 2) {x : I → ℝ}
    (hx : ∀ j, 0 < x j) {j : I} {d : ℕ → ℤ} (hd : IsCycleWeight ε v 2 j d) :
    xMutationRun ε (cycleRun v 0) x (Equiv.swap (v 0) (v 1) j) = x j *
      ∏ i ∈ range 2, cycleRatio (x ∘ v) 2 i ^ d (cycleNext 2 i) := by
  obtain ⟨hdiff, hcase⟩ := hd
  have h01 : ε (v 0) (v 1) = 0 := by
    rw [h.arrows 0 (by omega) 1 (by omega)]
    rfl
  have h10 : ε (v 1) (v 0) = 0 := by rw [h.skew, h01, neg_zero]
  have hne : v 0 ≠ v 1 := fun e => absurd (h.injOn (by simp) (by simp) e) (by omega)
  set p := x (v 0) with hp
  set q := x (v 1) with hq
  have p0 : 0 < p := hx _
  have q0 : 0 < q := hx _
  have hS0 : cycleSum (x ∘ v) 2 0 = 1 + q⁻¹ := by
    simp [cycleSum, cycleGap, sum_range_succ, hq]
  have hS1 : cycleSum (x ∘ v) 2 1 = q⁻¹ + p⁻¹ * q⁻¹ := by
    simp [cycleSum, cycleGap, cycleTwist, prod_range_succ, hp, hq]
    ring
  have hS2 : cycleSum (x ∘ v) 2 2 = p⁻¹ * q⁻¹ * (1 + q⁻¹) := by
    rw [cycleSum_self, hS0]
    simp [cycleTwist, prod_range_succ, hp, hq]
    left
    ring
  have hR0 : cycleRatio (x ∘ v) 2 0 = (1 + q) * (1 + p⁻¹)⁻¹ := by
    rw [cycleRatio, hS0, hS1]
    field_simp
    ring
  have hR1 : cycleRatio (x ∘ v) 2 1 = (1 + p) * (1 + q⁻¹)⁻¹ := by
    rw [cycleRatio, hS1, hS2]
    field_simp
    ring
  rw [prod_range_succ, prod_range_one, cycleNext_of_lt (by omega), cycleNext_last, hR0, hR1]
  simp only [cycleRun, xMutationRun]
  rcases hcase with ⟨k, hk, rfl, hw⟩ | ⟨hoff, h0, i₀, hi₀, hd₀⟩
  · have e0 : d 0 = -1 := by rw [hw 0 (by omega)]; interval_cases k <;> rfl
    have e1 : d 1 = -1 := by rw [hw 1 (by omega)]; interval_cases k <;> rfl
    interval_cases k
    · rw [Equiv.swap_apply_left, e0, e1]
      simp only [xMutationValue, hne.symm, if_false, if_true, h10, Int.sign_zero, neg_zero,
        zpow_zero, mul_one, zpow_neg_one, ← hp, ← hq]
      field_simp
      ring
    · rw [Equiv.swap_apply_right, e0, e1]
      simp only [xMutationValue, hne, if_false, if_true,
        matrixMutation_of_eq id ε (v 0) (v 0) (v 1) (.inl rfl), h01, neg_zero, Int.sign_zero,
        zpow_zero, mul_one, zpow_neg_one, ← hp, ← hq]
      field_simp
      ring
  · have hj0 := hoff 0 (by omega)
    have hj1 := hoff 1 (by omega)
    have a0 := hdiff 0 (by omega)
    rw [cycleNext_of_lt (by omega), zero_add] at a0
    have hb : ε (v 0) j + ε (v 1) j = 0 := by simpa [sum_range_succ] using h.balanced j hoff
    have e0 : ε j (v 0) = d 1 - d 0 := by rw [h.skew (v 0) j]; omega
    have e1 : ε j (v 1) = d 0 - d 1 := by rw [h.skew (v 1) j]; omega
    rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1]
    have hm : matrixMutation id ε (v 0) j (v 1) = ε j (v 1) := by
      rw [matrixMutation_of_ne id ε _ j (v 1) hj0 hne.symm, id, h01]
      simp
    simp only [xMutationValue, hj0, hj1, hne.symm, if_false, h10, Int.sign_zero, neg_zero,
      zpow_zero, mul_one, hm, binomial_eq, e0, e1, ← hp, ← hq]
    rcases (show d 0 = 0 ∧ 0 ≤ d 1 ∨ d 1 = 0 ∧ 0 ≤ d 0 by
      have := h0 0 (by omega)
      have := h0 1 (by omega)
      interval_cases i₀ <;> omega) with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    · simp [h, h', mul_zpow, inv_zpow', zpow_neg]
      ring

/-- **The coordinates after the run along a cycle**, at positive points. -/
theorem xMutationRun_cycleRun : ∀ (n : ℕ) (ε : Matrix I I ℤ), IsMutationCycle ε v (n + 2) →
    ∀ x : I → ℝ, (∀ j, 0 < x j) → ∀ (j : I) (d : ℕ → ℤ), IsCycleWeight ε v (n + 2) j d →
      xMutationRun ε (cycleRun v n) x (Equiv.swap (v 0) (v 1) j) = x j *
        ∏ i ∈ range (n + 2), cycleRatio (x ∘ v) (n + 2) i ^ d (cycleNext (n + 2) i) := by
  intro n
  induction n with
  | zero => exact fun ε h x hx j d hd => xMutationRun_cycleRun_zero h hx hd
  | succ n ih =>
    intro ε h x hx j d hd
    set z := v (n + 2) with hz
    set σ := Equiv.swap (v 0) (v 1) with hσ
    set y := x ∘ v with hydef
    have hy : ∀ i < n + 3, 0 < y i := fun i _ => hx _
    have hσz : σ z = z := swap_apply_last h.injOn
    set x₁ := xMutationValue ε z x with hx₁
    have hx₁pos : ∀ a, 0 < x₁ a := fun a => xMutationValue_pos ε z hx a
    have hy₁ : ∀ i < n + 2, (x₁ ∘ v) i = shrinkValue y n i := fun i hi => by
      simp only [Function.comp, hx₁, xMutationValue, ne_last h.injOn hi, if_false, shrinkValue,
        hydef, hz, h.arrows i (by omega) (n + 2) (by omega), cycleArrows_to_last hi]
      split_ifs <;> simp_all
    have hRcongr : ∀ i < n + 2,
        cycleRatio (x₁ ∘ v) (n + 2) i = cycleRatio (shrinkValue y n) (n + 2) i := fun i hi =>
      cycleRatio_congr _ _ hy₁ hi
    set R := cycleRatio y (n + 3) with hR
    have hprod : ∀ e : ℕ → ℤ, ∏ i ∈ range (n + 2), cycleRatio (x₁ ∘ v) (n + 2) i ^
        e (cycleNext (n + 2) i) =
          (∏ i ∈ range (n + 1), R i ^ e (i + 1)) * (R (n + 1) * R (n + 2)) ^ e 0 := fun e =>
      (prod_congr rfl fun i hi => by rw [hRcongr i (mem_range.1 hi)]).trans
        (prod_cycleRatio_shrink hy e)
    obtain ⟨u, hu⟩ : ∃ u, xMutationRun (matrixMutation id ε z) (cycleRun v n) x₁ = u := ⟨_, rfl⟩
    have hIH := fun j d hd => hu ▸ ih _ h.shrink x₁ hx₁pos j d hd
    have huz : u z = (y (n + 2))⁻¹ * (R (n + 1) * R (n + 2)) := by
      have := hIH z _ h.weight_last
      rw [hσz, hprod (fun i => if i = 0 then 1 else 0),
        show x₁ z = (y (n + 2))⁻¹ by simp [hx₁, xMutationValue, hydef, hz]] at this
      simpa using this
    rw [cycleRun_succ, ← hz, List.cons_append, xMutationRun, xMutationRun_append,
      foldl_cycleRun n _ h.shrink,
      hu, xMutationRun, xMutationRun,
      prod_range_succ _ (n + 2), prod_range_succ _ (n + 1), cycleNext_of_lt (by omega),
      cycleNext_last]
    have hgoalprod : ∏ i ∈ range (n + 1), R i ^ d (cycleNext (n + 3) i) =
        ∏ i ∈ range (n + 1), R i ^ d (i + 1) :=
      prod_congr rfl fun i hi => by
        rw [cycleNext_of_lt (by have := mem_range.1 hi; omega)]
    rw [hgoalprod]
    have R1 := cycleRatio_pos hy (show n + 1 < n + 3 by omega)
    have R2 := cycleRatio_pos hy (show n + 2 < n + 3 by omega)
    rcases eq_or_ne j z with rfl | hjz
    · obtain ⟨k, hk, hkz, hw⟩ | ⟨hoff, -⟩ := hd.2
      swap
      · exact absurd rfl (hoff (n + 2) (by omega))
      obtain rfl : k = n + 2 := h.injOn (show k < n + 3 from hk) (show n + 2 < n + 3 by omega)
        hkz.symm
      rw [hσz, xMutationValue, if_pos rfl, huz,
        prod_eq_one fun i hi => by
          rw [hw (i + 1) (by have := mem_range.1 hi; omega)]
          have := mem_range.1 hi
          simp [cycleWeight, cycleNext_last, show i ≠ n + 1 by omega],
        hw 0 (by omega), hw (n + 2) (by omega)]
      simp [cycleWeight, cycleNext_last, hydef, hz]
      field_simp
    · have hσj : σ j ≠ z := fun e => hjz (σ.injective (e.trans hσz.symm))
      have hM : Matrix.reindex σ σ (matrixMutation id ε z) (σ j) z = -ε j z := by
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          show σ.symm z = z by rw [hσ, Equiv.symm_swap]; exact hσz,
          matrixMutation_of_eq id ε z j z (.inr rfl)]
      have hzj := hd.1 (n + 2) (by omega)
      rw [cycleNext_last, ← hz] at hzj
      have he : ε j z = d 0 - d (n + 2) := by rw [h.skew z j]; omega
      simp only [xMutationValue, hσj, if_false]
      rw [hIH j _ (hd.shrink h hjz), hM, huz, binomial_eq,
        (one_add_last hy).1, (one_add_last hy).2,
        hprod (fun i => if i = 0 then min (d 0) (d (n + 2)) else d i), hx₁, xMutationValue,
        if_neg hjz, binomial_eq, ← hR, he, neg_neg]
      have h1 : 0 < 1 + y (n + 2) := by linarith [hy (n + 2) (by omega)]
      have h2 : 0 < 1 + (y (n + 2))⁻¹ := by
        linarith [inv_pos.2 (hy (n + 2) (show n + 2 < n + 3 by omega))]
      simp only [Nat.add_one_ne_zero, if_false, if_true, hydef, Function.comp, ← hz] at h1 h2 ⊢
      replace R1 : R (n + 1) ≠ 0 := R1.ne'
      replace R2 : R (n + 2) ≠ 0 := R2.ne'
      rcases le_total (d 0) (d (n + 2)) with hle | hle
      · obtain ⟨e, hd'⟩ : ∃ e, d (n + 2) = d 0 + e := ⟨d (n + 2) - d 0, by ring⟩
        rw [hd'] at hle ⊢
        rw [min_eq_left hle, max_eq_left (show 0 ≤ -(d 0 - (d 0 + e)) by omega),
          max_eq_right (show d 0 - (d 0 + e) ≤ 0 by omega),
          show -(d 0 - (d 0 + e)) = e by ring, zpow_add₀ R1]
        simp only [zpow_zero, mul_zpow, div_zpow]
        field_simp
      · obtain ⟨e, hd'⟩ : ∃ e, d 0 = d (n + 2) + e := ⟨d 0 - d (n + 2), by ring⟩
        rw [hd'] at hle ⊢
        rw [min_eq_right hle, max_eq_right (show -(d (n + 2) + e - d (n + 2)) ≤ 0 by omega),
          max_eq_left (show 0 ≤ d (n + 2) + e - d (n + 2) by omega),
          show d (n + 2) + e - d (n + 2) = e by ring, zpow_add₀ R2]
        simp only [zpow_zero, mul_zpow]
        field_simp

omit [DecidableEq I] in
/-- The ratio of the sums is a positive rational function of the values. -/
theorem isPositiveRational_cycleRatio (v : ℕ → I) {N i : ℕ} (hi : i < N) :
    IsPositiveRational fun K _ _ x => cycleRatio (K := K) (x ∘ v) N i := by
  classical
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → ∀ (K : Type) [Field K] [CharZero K], (I → K) → K),
      (∀ a, IsPositiveRational (f a)) → s.Nonempty →
      IsPositiveRational fun K _ _ x => ∑ a ∈ s, f a K x := by
    intro s f hf hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simpa using hf a
    | cons a s ha hs ih => simpa [sum_cons, sum_insert ha] using (hf a).add ih
  have hprod : ∀ (s : Finset ℕ) (g : ℕ → ℕ),
      IsPositiveRational fun K _ _ (x : I → K) => ∏ a ∈ s, (x (v (g a)))⁻¹ := by
    intro s g
    induction s using Finset.induction with
    | empty => simpa using IsPositiveRational.one
    | insert a s ha ih => simpa [prod_insert ha] using (IsPositiveRational.coord _).inv.mul ih
  have hgap : ∀ a, IsPositiveRational fun K _ _ (x : I → K) => cycleGap (x ∘ v) a := fun a =>
    hprod (range a) fun l => l + 1
  have htwist : IsPositiveRational fun K _ _ (x : I → K) => cycleTwist (x ∘ v) N :=
    hprod (range N) id
  have hS : ∀ a ≤ N, IsPositiveRational fun K _ _ (x : I → K) => cycleSum (x ∘ v) N a := by
    intro a ha
    rcases ha.eq_or_lt with rfl | ha
    · simpa [cycleSum] using htwist.mul
        (hsum (range a) (fun b K _ _ x => cycleGap (x ∘ v) b) hgap
          (nonempty_range_iff.2 (by omega)))
    · have h1 := hsum (Ico a N) (fun b K _ _ x => cycleGap (x ∘ v) b) hgap (nonempty_Ico.2 ha)
      rcases Nat.eq_zero_or_pos a with rfl | h0
      · simpa [cycleSum] using h1
      · exact h1.add (htwist.mul (hsum (range a) (fun b K _ _ x => cycleGap (x ∘ v) b) hgap
          (nonempty_range_iff.2 h0.ne')))
  simpa [cycleRatio, div_eq_mul_inv] using (hS i hi.le).mul (hS (i + 1) hi).inv

/-- **The coordinates after the run along a cycle**, in every field of characteristic zero outside
the zeros of a polynomial. -/
theorem exists_xMutationRun_cycleRun (h : IsMutationCycle ε v (n + 2)) {j : I} {d : ℕ → ℤ}
    (hd : IsCycleWeight ε v (n + 2) j d) :
    ∃ q : MvPolynomial I ℚ, q ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (x : I → K),
      MvPolynomial.aeval x q ≠ 0 →
      xMutationRun ε (cycleRun v n) x (Equiv.swap (v 0) (v 1) j) = x j *
        ∏ i ∈ range (n + 2), cycleRatio (x ∘ v) (n + 2) i ^ d (cycleNext (n + 2) i) := by
  classical
  have hprod : ∀ s ⊆ range (n + 2), IsPositiveRational fun K _ _ (x : I → K) =>
      ∏ i ∈ s, cycleRatio (x ∘ v) (n + 2) i ^ d (cycleNext (n + 2) i) := by
    intro s
    induction s using Finset.induction with
    | empty => exact fun _ => by simpa using IsPositiveRational.one
    | insert a s ha ih =>
      intro hs
      rw [insert_subset_iff] at hs
      simpa [prod_insert ha] using
        ((isPositiveRational_cycleRatio v (mem_range.1 hs.1)).zpow _).mul (ih hs.2)
  exact IsPositiveRational.exists_eq_of_pos
    (isPositiveRational_run (cycleRun v n) ε (fun a K _ _ x => x a) IsPositiveRational.coord _)
    ((IsPositiveRational.coord j).mul (hprod _ subset_rfl))
    fun x hx => xMutationRun_cycleRun n ε h x hx j d hd

section Recurrence

variable {K : Type*} [Field K] {y r : ℕ → K} {N : ℕ} {a : K}

/-- The gaps of a solution of their recurrence are proportional to its differences. -/
theorem cycleGap_eq_of_recurrence (hy : ∀ i < N, y i ≠ 0) (h01 : r 0 ≠ r 1)
    (hrec : ∀ i, i + 1 < N → r i - r (i + 1) = y (i + 1) * (r (i + 1) - r (i + 2))) {i : ℕ}
    (hi : i < N) : cycleGap y i = (r 0 - r 1)⁻¹ * (r i - r (i + 1)) := by
  induction i with
  | zero => simp [cycleGap, sub_ne_zero.2 h01]
  | succ i ih =>
    rw [cycleGap_succ, ih (by omega), hrec i hi]
    field_simp [hy (i + 1) hi]

/-- The twist of a twisted periodic solution of the recurrence of the gaps. -/
theorem cycleTwist_eq_of_recurrence (hy : ∀ i < N, y i ≠ 0) (h01 : r 0 ≠ r 1)
    (hrec : ∀ i, i + 1 < N → r i - r (i + 1) = y (i + 1) * (r (i + 1) - r (i + 2)))
    (hfirst : r (N - 1) - r N = a * (y 0 * (r 0 - r 1))) (hN : 0 < N) : cycleTwist y N = a := by
  have hlast := cycleGap_eq_of_recurrence hy h01 hrec (show N - 1 < N by omega)
  rw [show N - 1 + 1 = N by omega, hfirst] at hlast
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [cycleTwist, prod_range_succ', show ∏ l ∈ range M, (y (l + 1))⁻¹ = cycleGap y M from rfl,
    show M + 1 - 1 = M from rfl] at *
  rw [hlast]
  field_simp [hy 0 hN, sub_ne_zero.2 h01]

/-- The ratios of a twisted periodic solution of the recurrence of the gaps. -/
theorem cycleRatio_eq_of_recurrence (ha : a ≠ 1) (hy : ∀ i < N, y i ≠ 0) (h01 : r 0 ≠ r 1)
    (hrec : ∀ i, i + 1 < N → r i - r (i + 1) = y (i + 1) * (r (i + 1) - r (i + 2)))
    (hfirst : r (N - 1) - r N = a * (y 0 * (r 0 - r 1))) (hper : r N = a * r 0) {i : ℕ}
    (hi : i < N) : cycleRatio y N i = r i / r (i + 1) := by
  set c := (r 0 - r 1)⁻¹ with hc
  have htwist := cycleTwist_eq_of_recurrence hy h01 hrec hfirst (by omega)
  have htel : ∀ l ≤ N, ∑ b ∈ range l, cycleGap y b = c * (r 0 - r l) := by
    intro l hl
    rw [sum_congr rfl fun b hb => cycleGap_eq_of_recurrence hy h01 hrec
      (show b < N by have := mem_range.1 hb; omega), ← mul_sum, sum_range_sub']
  have hS : ∀ l ≤ N, cycleSum y N l = c * (1 - a) * r l := by
    intro l hl
    have h1 := sum_range_add_sum_Ico (fun b => cycleGap y b) hl
    rw [htel l hl, htel N le_rfl, hper] at h1
    rw [cycleSum, htwist, htel l hl]
    linear_combination h1
  rw [cycleRatio, hS i hi.le, hS (i + 1) hi, mul_div_mul_left]
  exact mul_ne_zero (inv_ne_zero (sub_ne_zero.2 h01)) (sub_ne_zero.2 ha.symm)

end Recurrence

end GarsideBaxter.DonaldsonThomas
