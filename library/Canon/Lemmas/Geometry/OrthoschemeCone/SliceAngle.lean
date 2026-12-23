/-
Coordinates and angles in slices of intervals of rank at most three.
-/
import Canon.Lemmas.Geometry.OrthoschemeCone.Slice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Angles in slices of rank three

For an interval of rank at most three a point of the slice has three coordinates of sum zero. In
rank three a unit point has an angle in `[0, π / 3]`; it gives the coordinates and the products,
and off the two ends a point has weight at both middle ranks.

## Main definitions

* `Geometry.OrthoschemeCone.sliceAngle p`: the angle of a unit point of the slice in rank three.

## Main results

* `Geometry.OrthoschemeCone.inner_vec_eq_cos_sliceAngle`: products are cosines of differences.
-/

open Set Function Real

namespace Geometry.OrthoschemeCone

variable {P : Type*} [PartialOrder P] [Fintype P] {N : ℕ} {r : P → ℕ} {a b : P}

/-- The coordinates vanish from the rank of the top on. -/
theorem tail_eq_zero_of_le (hr : StrictMono r) (p : OrthoschemeCone N r a b) {i : ℕ}
    (hi : r b ≤ i) : tail r i p.weight = 0 :=
  Finset.sum_eq_zero fun z _ => by
    by_cases hz : p.weight z = 0
    · simp [hz]
    · have := hr.monotone (p.mem z hz).2
      rw [if_neg (by omega)]

omit [PartialOrder P] in
/-- The difference of consecutive tails is the weight of one rank. -/
theorem tail_sub_tail_succ (i : ℕ) (w : P → ℝ) :
    tail r i w - tail r (i + 1) w = ∑ z, if r z = i + 1 then w z else 0 := by
  rw [tail, tail, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> first | omega | simp

/-- Below the rank of the top the tails decrease. -/
theorem tail_succ_le (p : OrthoschemeCone N r a b) {i : ℕ} (hi : i + 1 < r b) :
    tail r (i + 1) p.weight ≤ tail r i p.weight := by
  rw [← sub_nonneg, tail_sub_tail_succ]
  refine Finset.sum_nonneg fun z _ => ?_
  split_ifs with h
  · exact p.nonneg z fun e => by subst e; omega
  · rfl

omit [PartialOrder P] in
/-- Distinct consecutive tails come from a weight of the rank between. -/
theorem exists_weight_ne_zero_of_tail_lt {i : ℕ} {w : P → ℝ}
    (h : tail r (i + 1) w < tail r i w) : ∃ z, w z ≠ 0 ∧ r z = i + 1 := by
  have h' := sub_ne_zero.2 h.ne'
  rw [tail_sub_tail_succ] at h'
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  obtain ⟨h₁, h₂⟩ := ite_ne_right_iff.1 hz
  exact ⟨z, h₂, h₁⟩

omit [Fintype P] in
/-- In one chamber at most one element of each rank has weight. -/
theorem Joined.eq_of_rank_eq (hr : StrictMono r) {p q : OrthoschemeCone N r a b}
    (h : Joined p q) {z z' : P} (hz : p.weight z ≠ 0) (hz' : q.weight z' ≠ 0)
    (e : r z = r z') : z = z' := by
  by_contra hne
  rcases h (.inl hz) (.inr hz') hne with hle | hle
  · exact (hr (lt_of_le_of_ne hle hne)).ne e
  · exact (hr (lt_of_le_of_ne hle (Ne.symm hne))).ne e.symm

/-- In rank at most three a product of coordinate vectors has three terms. -/
theorem inner_vec_eq (hr : StrictMono r) (hN : ∀ z, r z ≤ N) (hk : r b ≤ r a + 3)
    (p q : OrthoschemeCone N r a b) :
    inner ℝ (vec p) (vec q) = tail r (r a) p.weight * tail r (r a) q.weight +
      tail r (r a + 1) p.weight * tail r (r a + 1) q.weight +
      tail r (r a + 2) p.weight * tail r (r a + 2) q.weight := by
  set G : ℕ → ℝ := fun i => if r a ≤ i then tail r i p.weight * tail r i q.weight else 0
  have hG : inner ℝ (vec p) (vec q) = ∑ i ∈ Finset.range N, G i := by
    rw [← Fin.sum_univ_eq_sum_range G N, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [vec, G]
    split_ifs <;> simp [mul_comm]
  have hzero : ∀ i, r b ≤ i → G i = 0 := fun i hi => by
    simp only [G, tail_eq_zero_of_le hr p hi, zero_mul, ite_self]
  have hbN := hN b
  rw [hG, Finset.sum_subset (s₂ := Finset.range (r a + N + 3))
      (Finset.range_mono (by omega)) fun i _ hi => hzero i (by
        rw [Finset.mem_range] at hi; omega),
    ← Finset.sum_subset (s₁ := {r a, r a + 1, r a + 2})]
  · simp [G, Finset.sum_insert, add_assoc]
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]
    omega
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    by_cases hai : r a ≤ i
    · exact hzero i (by omega)
    · simp only [G, if_neg hai]

/-- In rank at most three the three coordinates of a point of the slice add up to zero. -/
theorem tail_add_tail_add_tail (hr : StrictMono r) (hN : ∀ z, r z ≤ N) (hk : r b ≤ r a + 3)
    (p : Slice N r a b) :
    tail r (r a) p.1.weight + tail r (r a + 1) p.1.weight + tail r (r a + 2) p.1.weight = 0 := by
  set G : ℕ → ℝ := fun i => if r a ≤ i then tail r i p.1.weight else 0
  have hG : ∑ i ∈ Finset.range N, G i = 0 := by
    rw [← Fin.sum_univ_eq_sum_range G N]
    exact p.2
  have hzero : ∀ i, r b ≤ i → G i = 0 := fun i hi => by
    simp only [G, tail_eq_zero_of_le hr p.1 hi, ite_self]
  have hbN := hN b
  rw [Finset.sum_subset (s₂ := Finset.range (r a + N + 3))
      (Finset.range_mono (by omega)) fun i _ hi => hzero i (by
        rw [Finset.mem_range] at hi; omega),
    ← Finset.sum_subset (s₁ := {r a, r a + 1, r a + 2})] at hG
  · simpa [G, Finset.sum_insert, add_assoc] using hG
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]
    omega
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    by_cases hai : r a ≤ i
    · exact hzero i (by omega)
    · simp only [G, if_neg hai]

/-- The distance of a point of the slice from the origin is the length of its coordinates. -/
theorem dist_sliceRadial_origin (hr : StrictMono r) (hN : ∀ z, r z ≤ N) (p : Slice N r a b) :
    dist (sliceRadial hr hN).origin p = ‖vec p.1‖ := by
  rw [Subtype.dist_eq, dist_eq_of_joined (by simpa [Joined, sliceRadial] using p.1.chain),
    ← norm_neg (vec p.1)]
  congr 1
  ext i
  simp [vec, tail, sliceRadial]

/-- The angle of a unit point of the slice in rank three, from the rays of the elements above
the bottom towards those of the next rank. -/
noncomputable def sliceAngle (p : Slice N r a b) : ℝ :=
  arccos (√(3 / 2) * tail r (r a) p.1.weight)

section Angle

variable (hr : StrictMono r) (hN : ∀ z, r z ≤ N) (hk : r b = r a + 3)
  {p : Slice N r a b} (hp : ‖vec p.1‖ = 1)
include hr hN hk hp

/-- The angle lies in `[0, π / 3]` and gives the coordinates. -/
theorem sliceAngle_spec : (0 ≤ sliceAngle p ∧ sliceAngle p ≤ π / 3) ∧
    tail r (r a) p.1.weight = √(2 / 3) * cos (sliceAngle p) ∧
    tail r (r a + 1) p.1.weight - tail r (r a + 2) p.1.weight = √2 * sin (sliceAngle p) := by
  have hs := tail_add_tail_add_tail hr hN hk.le p
  have hn := inner_vec_eq hr hN hk.le p.1 p.1
  have h₁ := tail_succ_le p.1 (i := r a) (by omega)
  have h₂ : tail r (r a + 2) p.1.weight ≤ tail r (r a + 1) p.1.weight :=
    tail_succ_le p.1 (i := r a + 1) (by omega)
  rw [real_inner_self_eq_norm_sq, hp] at hn
  set A := tail r (r a) p.1.weight
  set B := tail r (r a + 1) p.1.weight
  set C := tail r (r a + 2) p.1.weight
  have hC : C = -A - B := by linarith
  rw [hC] at h₂ hn ⊢
  have hA0 : 0 ≤ A := by linarith
  set X := √(3 / 2) * A with hX
  have hX2 : X ^ 2 = 3 / 2 * A ^ 2 := by rw [hX, mul_pow, sq_sqrt (by norm_num)]
  have hX0 : 0 ≤ X := by positivity
  have hX1 : X ≤ 1 := by nlinarith [sq_nonneg (A + 2 * B)]
  have hXh : 1 / 2 ≤ X := by nlinarith
  have hcos : cos (sliceAngle p) = X := cos_arccos (by linarith) hX1
  refine ⟨⟨arccos_nonneg _, not_lt.1 fun hlt => ?_⟩, ?_, ?_⟩
  · have := cos_lt_cos_of_nonneg_of_le_pi (by positivity : (0 : ℝ) ≤ π / 3) (arccos_le_pi X) hlt
    rw [cos_pi_div_three, cos_arccos (by linarith) hX1] at this
    linarith
  · rw [hcos, hX, ← mul_assoc, ← sqrt_mul (by norm_num)]
    norm_num
  · rw [sliceAngle, sin_arccos, ← sqrt_mul (by norm_num),
      show 2 * (1 - (√(3 / 2) * A) ^ 2) = (B - (-A - B)) ^ 2 by rw [← hX, hX2]; nlinarith,
      sqrt_sq (by linarith)]

/-- A point off the ray of a second rank has weight at the first rank. -/
theorem exists_weight_of_sliceAngle_lt (h : sliceAngle p < π / 3) :
    ∃ x, p.1.weight x ≠ 0 ∧ r x = r a + 1 := by
  obtain ⟨⟨h0, -⟩, hA, hB⟩ := sliceAngle_spec hr hN hk hp
  refine exists_weight_ne_zero_of_tail_lt ?_
  have hs := tail_add_tail_add_tail hr hN hk.le p
  have hlt := cos_lt_cos_of_nonneg_of_le_pi h0 (by linarith [pi_pos]) h
  have hsin := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos])
    (by linarith [pi_pos]) h
  rw [cos_pi_div_three] at hlt
  rw [sin_pi_div_three] at hsin
  have e : √(2 / 3) * √3 = √2 := by rw [← sqrt_mul (by norm_num)]; norm_num
  have h2 : 0 < √2 := by positivity
  have h3 : 0 < √(2 / 3) := by positivity
  nlinarith [mul_lt_mul_of_pos_left hlt h3, mul_lt_mul_of_pos_left hsin h2,
    sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), sqrt_nonneg 3]

/-- A point off the ray of a first rank has weight at the second rank. -/
theorem exists_weight_of_sliceAngle_pos (h : 0 < sliceAngle p) :
    ∃ y, p.1.weight y ≠ 0 ∧ r y = r a + 2 := by
  obtain ⟨⟨-, h1⟩, -, hB⟩ := sliceAngle_spec hr hN hk hp
  refine exists_weight_ne_zero_of_tail_lt (i := r a + 1) ?_
  rw [← sub_pos]
  show 0 < tail r (r a + 1) p.1.weight - tail r (r a + 2) p.1.weight
  rw [hB]
  exact mul_pos (by positivity) (sin_pos_of_pos_of_lt_pi h (by linarith [pi_pos]))

/-- The product of two unit points is the cosine of the difference of their angles. -/
theorem inner_vec_eq_cos_sliceAngle {q : Slice N r a b} (hq : ‖vec q.1‖ = 1) :
    inner ℝ (vec p.1) (vec q.1) = cos (sliceAngle p - sliceAngle q) := by
  obtain ⟨-, hpA, hpB⟩ := sliceAngle_spec hr hN hk hp
  obtain ⟨-, hqA, hqB⟩ := sliceAngle_spec hr hN hk hq
  have hps := tail_add_tail_add_tail hr hN hk.le p
  have hqs := tail_add_tail_add_tail hr hN hk.le q
  rw [inner_vec_eq hr hN hk.le, cos_sub]
  have e : ∀ x : ℝ, 0 ≤ x → √x * √x = x := fun x hx => mul_self_sqrt hx
  set A := tail r (r a) p.1.weight
  set A' := tail r (r a) q.1.weight
  set B := tail r (r a + 1) p.1.weight
  set B' := tail r (r a + 1) q.1.weight
  set C := tail r (r a + 2) p.1.weight
  set C' := tail r (r a + 2) q.1.weight
  have : A * A' + B * B' + C * C' = 3 / 2 * (A * A') + (B - C) * (B' - C') / 2 := by
    rw [show C = -A - B by linarith, show C' = -A' - B' by linarith]
    ring
  rw [this, hpA, hqA, hpB, hqB]
  linear_combination (3 / 2 * cos (sliceAngle p) * cos (sliceAngle q)) * e (2 / 3) (by norm_num) +
    (sin (sliceAngle p) * sin (sliceAngle q) / 2) * e 2 (by norm_num)

/-- Two points with one angle and no weight off each other's chambers coincide. -/
theorem dist_eq_zero_of_sliceAngle_eq {q : Slice N r a b} (hq : ‖vec q.1‖ = 1)
    (he : sliceAngle p = sliceAngle q)
    (h : ∀ z, q.1.weight z ≠ 0 → z ≠ b → p.1.weight z ≠ 0) : dist p q = 0 := by
  have hj : Joined p.1 q.1 := by
    refine (p.1.chain.insert fun z hz _ => .inr (p.1.mem z hz).2).mono
      (union_subset (subset_insert b _) fun z hz => ?_)
    rcases eq_or_ne z b with rfl | hzb
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (h z hz hzb)
  rw [Subtype.dist_eq, dist_eq_of_joined hj, ← sq_eq_zero_iff, norm_sub_sq_real,
    inner_vec_eq_cos_sliceAngle hr hN hk hp hq, he, sub_self, cos_zero, hp, hq]
  norm_num

end Angle

omit [Fintype P] in
/-- A weighted element below the top has the first or the second rank of three. -/
theorem rank_eq_or_eq (hr : StrictMono r) (hk : r b = r a + 3) {p : OrthoschemeCone N r a b}
    {z : P} (hz : p.weight z ≠ 0) (hzb : z ≠ b) : r z = r a + 1 ∨ r z = r a + 2 := by
  have := hr (p.mem z hz).1
  have := hr (lt_of_le_of_ne (p.mem z hz).2 hzb)
  omega

end Geometry.OrthoschemeCone
