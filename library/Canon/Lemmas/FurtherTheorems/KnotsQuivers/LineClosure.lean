import Canon.Lemmas.FurtherTheorems.KnotsQuivers.LineOperators
import Canon.Lemmas.QuiverSeries.RationalForm.Pochhammer
import Canon.Lemmas.QuiverSeries.RibbonSkein.WebClosure

/-!
# The closure of tangles in the basis of ladders
-/

open Finset MelvinMorton QuiverSeries QuiverSeries.RibbonSkein

namespace FurtherTheorems.KnotsQuivers

variable {K : Type*} [Field K]

/-- Gaussian binomial coefficients as quotients of `(p; p)_n`. -/
theorem gaussBinom_mul_qPochhammerSelf (p : K) (u s : ℕ) :
    gaussBinom p (u + s) u * (qPochhammerSelf p u * qPochhammerSelf p s) =
      qPochhammerSelf p (u + s) := by
  obtain ⟨n, hn⟩ : ∃ n, n = u + s := ⟨_, rfl⟩
  rw [← hn]
  induction n generalizing u s with
  | zero =>
    obtain ⟨rfl, rfl⟩ : u = 0 ∧ s = 0 := by omega
    simp [gaussBinom]
  | succ n ih =>
    rcases u with _ | u
    · simp [gaussBinom, hn]
    have h1 := ih u s (by omega)
    rw [gaussBinom, qPochhammerSelf_succ', qPochhammerSelf_succ' p n]
    rcases s with _ | s
    · obtain rfl : n = u := by omega
      rw [gaussBinom_eq_zero p n.lt_succ_self]
      linear_combination (1 - p ^ (n + 1)) * h1
    · have h2 := ih (u + 1) s (by omega)
      rw [qPochhammerSelf_succ'] at h2 ⊢
      rw [qPochhammerSelf_succ'] at h1
      rw [show n + 1 = u + 1 + (s + 1) by omega, pow_add p (u + 1)]
      linear_combination (1 - p ^ (u + 1)) * h1 + p ^ (u + 1) * (1 - p ^ (s + 1)) * h2

/-- The products in the coefficients of a crossing. -/
theorem prod_pow_sub_pow (p : K) (u s : ℕ) :
    (∏ l ∈ range u, (p ^ (u + s) - p ^ l)) * qPochhammerSelf p s =
      (-1) ^ u * p ^ u.choose 2 * qPochhammerSelf p (u + s) := by
  induction u generalizing s with
  | zero => simp
  | succ u ih =>
    have h := ih (s + 1)
    rw [qPochhammerSelf_succ'] at h
    rw [prod_range_succ, show u + 1 + s = u + (s + 1) by omega, Nat.choose_succ_succ,
      Nat.choose_one_right, show p ^ (u + (s + 1)) - p ^ u = -p ^ u * (1 - p ^ (s + 1)) by
        rw [pow_add]; ring]
    linear_combination -p ^ u * h

/-- The twist factor of a sum. -/
theorem twistFactor_add (q a : K) (m n : ℕ) :
    twistFactor q a (m + n) = twistFactor q a m * twistFactor q a n * q ^ (2 * m * n) := by
  have h : ∀ k : ℕ, k * (k - 1) + k = k ^ 2 := fun k => by cases k <;> simp; ring
  have h2 : (m + n) * (m + n - 1) = m * (m - 1) + n * (n - 1) + 2 * m * n := by
    have h1 := h (m + n); have h3 := h m; have h4 := h n
    nlinarith
  rw [twistFactor, h2, twistFactor, twistFactor]
  ring

/-- A q-Pochhammer symbol read from its last factor. -/
theorem prod_mul_pow_sub_pow (p w : K) (u : ℕ) :
    ∏ m ∈ range u, (w * p ^ u - p * p ^ m) =
      (-1) ^ u * p ^ u.choose 2 * p ^ u * Ring.qPochhammer w p u := by
  induction u generalizing w with
  | zero => simp [Ring.qPochhammer]
  | succ u ih =>
    rw [prod_range_succ, prod_congr rfl fun m _ => show w * p ^ (u + 1) - p * p ^ m =
      p * w * p ^ u - p * p ^ m by ring, ih, qPochhammer_succ_left, Nat.choose_succ_succ,
      Nat.choose_one_right]
    ring

/-- The twist factor with a square in the exponent. -/
theorem twistFactor_mul_pow (q a : K) (n : ℕ) : twistFactor q a n * q ^ n = a ^ n * q ^ n ^ 2 := by
  rw [twistFactor, mul_assoc, ← pow_add]
  congr 2
  cases n <;> simp
  ring

variable (q a : K)

/-- The weight of a web in the closure of a tangle. -/
noncomputable def closeWeight (h n : ℕ) : K :=
  (q / a) ^ n * Ring.qPochhammer (a ^ 2 * (q ^ 2) ^ h) (q ^ 2) n /
    (qPochhammerSelf (q ^ 2) h * qPochhammerSelf (q ^ 2) n ^ 2 *
      (twistFactor q a (h + n) * twistFactor q a h))

/-- The closure of a tangle, up to `(q²; q²)_j`. -/
noncomputable def closeOp (f : ℕ → ℕ → K) (j : ℕ) : K :=
  ∑ h ∈ range (j + 1), closeWeight q a h (j - h) * f h (j - h)

variable {q a} (hq : ∀ n, 0 < n → q ^ n ≠ 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
include hq hq0 ha

/-- The closure of a double crossing. -/
theorem closeOp_expandOp (f : ℕ → ℕ → K) (j : ℕ) :
    closeOp q a (expandOp q f) j = closeOp q a (fun h n => twistFactor q a h ^ 2 * f h n) j := by
  have hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1 := fun n hn => by rw [← pow_mul]; exact hq _ (by omega)
  have hne := qPochhammerSelf_ne_zero hp
  have htw : ∀ n, twistFactor q a n ≠ 0 := fun n =>
    mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hq0)
  have key : ∀ h u l : ℕ, closeWeight q a h (u + l) * (gaussBinom (q ^ 2) (u + l) u *
      (∏ m ∈ range u, ((q ^ 2) ^ (u + l) - (q ^ 2) ^ m)) / q ^ (2 * h * u + u ^ 2)) =
      closeWeight q a (u + h) l * (gaussBinom (q ^ 2) (u + h) u *
        ∏ m ∈ range u, (a ^ 2 * (q ^ 2) ^ (u + h) / q ^ 2 - (q ^ 2) ^ m)) := fun h u l => by
    have h1 := eq_div_of_mul_eq (mul_ne_zero (hne u) (hne l))
      (gaussBinom_mul_qPochhammerSelf (q ^ 2) u l)
    have h2 := eq_div_of_mul_eq (mul_ne_zero (hne u) (hne h))
      (gaussBinom_mul_qPochhammerSelf (q ^ 2) u h)
    have h3 := eq_div_of_mul_eq (hne l) (prod_pow_sub_pow (q ^ 2) u l)
    have h4 : ∏ m ∈ range u, (a ^ 2 * (q ^ 2) ^ (u + h) / q ^ 2 - (q ^ 2) ^ m) =
        (-1) ^ u * (q ^ 2) ^ u.choose 2 * Ring.qPochhammer (a ^ 2 * (q ^ 2) ^ h) (q ^ 2) u := by
      have h4' := prod_mul_pow_sub_pow (q ^ 2) (a ^ 2 * (q ^ 2) ^ h) u
      rw [prod_congr rfl fun m _ => show a ^ 2 * (q ^ 2) ^ (u + h) / q ^ 2 - (q ^ 2) ^ m =
        (a ^ 2 * (q ^ 2) ^ h * (q ^ 2) ^ u - q ^ 2 * (q ^ 2) ^ m) / q ^ 2 by field_simp; ring,
        prod_div_distrib, h4', prod_const, card_range]
      field_simp
    have h6 : (q / a) ^ u * twistFactor q a u = q ^ u ^ 2 := by
      rw [div_pow, div_mul_eq_mul_div, mul_comm, twistFactor_mul_pow, mul_comm,
        mul_div_cancel_right₀ _ (pow_ne_zero _ ha)]
    rw [h1, h2, h3, h4, closeWeight, closeWeight, qPochhammer_add, twistFactor_add q a u h,
      show h + (u + l) = u + h + l by omega, pow_add (q / a),
      show a ^ 2 * (q ^ 2) ^ (u + h) = (q ^ 2) ^ u * (a ^ 2 * (q ^ 2) ^ h) by ring,
      pow_add q, ← h6]
    have := hne u; have := hne l; have := hne h; have := hne (u + l); have := hne (u + h)
    have := htw u; have := htw h; have := htw (u + h + l)
    field_simp
    ring
  have hflip := sum_range_diag_flip (j + 1) fun h u => closeWeight q a h (j - h) *
    (gaussBinom (q ^ 2) (j - h) u * (∏ m ∈ range u, ((q ^ 2) ^ (j - h) - (q ^ 2) ^ m)) /
      q ^ (2 * h * u + u ^ 2) * f (h + u) (j - h - u))
  rw [closeOp, closeOp]
  refine Eq.trans (sum_congr rfl fun h hh => ?_) (hflip.symm.trans (sum_congr rfl fun k hk => ?_))
  · rw [expandOp, mul_sum, show j + 1 - h = j - h + 1 by have := mem_range.1 hh; omega]
  · have hk' := mem_range.1 hk
    have hz : (a ^ 2 * (q ^ 2) ^ k / q ^ 2) ^ k = twistFactor q a k ^ 2 := by
      have := twistFactor_mul_pow q a k
      rw [div_pow, div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hq0)), mul_pow, ← pow_mul (q ^ 2) k k,
        ← pow_mul q, ← pow_mul q, pow_right_comm a, ← pow_mul a]
      linear_combination (-(a ^ k * q ^ k ^ 2) - twistFactor q a k * q ^ k) * this
    rw [← hz, ← sum_gaussBinom_prod_sub (q ^ 2) k, ← sum_range_reflect, sum_mul, mul_sum]
    refine sum_congr rfl fun u hu => ?_
    have hu' := mem_range.1 hu
    obtain ⟨h, rfl⟩ : ∃ h, k = u + h := ⟨k - u, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l, j = u + h + l := ⟨j - (u + h), by omega⟩
    have := key h u l
    rw [show u + h + 1 - 1 - u = h by omega, show u + h - h = u by omega,
      show u + h + l - h = u + l by omega, show u + l - u = l by omega, add_comm h u,
      show u + h + l - (u + h) = l by omega]
    linear_combination f (u + h) l * this

/-- The closure of a crossing in the basis of ladders. -/
theorem closeOp_expandOp_swapOp_ladderOp (f : ℕ → ℕ → K) (j : ℕ) :
    closeOp q a (expandOp q (swapOp q (ladderOp q f))) j = ∑ k ∈ range (j + 1),
      (q / a) ^ k * (twistFactor q a (j - k) / twistFactor q a j) *
        Ring.qPochhammer (a ^ 2 * (q ^ 2) ^ j) (q ^ 2) k /
        (qPochhammerSelf (q ^ 2) k ^ 2 * qPochhammerSelf (q ^ 2) (j - k)) * f k (j - k) := by
  have hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1 := fun n hn => by rw [← pow_mul]; exact hq _ (by omega)
  have hne := qPochhammerSelf_ne_zero hp
  have htw : ∀ n, twistFactor q a n ≠ 0 := fun n =>
    mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hq0)
  have key : ∀ u s l : ℕ, closeWeight q a (u + l) s * (twistFactor q a (u + l) ^ 2 *
      (gaussBinom (q ^ 2) (u + l) u * q ^ u ^ 2)) =
      (q / a) ^ (u + s) * (twistFactor q a l / twistFactor q a (u + s + l)) *
        (gaussBinom (q ^ 2) (u + s) u * ((q ^ 2) ^ u.choose 2 * (a ^ 2 * (q ^ 2) ^ l) ^ u *
          (∏ m ∈ range u, ((q ^ 2) ^ m - (q ^ 2) ^ (u + s))) *
            Ring.qPochhammer (a ^ 2 * (q ^ 2) ^ l * (q ^ 2) ^ u) (q ^ 2) s)) /
        (qPochhammerSelf (q ^ 2) (u + s) ^ 2 * qPochhammerSelf (q ^ 2) l) := fun u s l => by
    have h1 := eq_div_of_mul_eq (mul_ne_zero (hne u) (hne l))
      (gaussBinom_mul_qPochhammerSelf (q ^ 2) u l)
    have h2 := eq_div_of_mul_eq (mul_ne_zero (hne u) (hne s))
      (gaussBinom_mul_qPochhammerSelf (q ^ 2) u s)
    have h3 : ∏ m ∈ range u, ((q ^ 2) ^ m - (q ^ 2) ^ (u + s)) =
        (q ^ 2) ^ u.choose 2 * qPochhammerSelf (q ^ 2) (u + s) / qPochhammerSelf (q ^ 2) s := by
      have hs : ((-1 : K) ^ u) * (-1) ^ u = 1 := by rw [← mul_pow]; simp
      rw [prod_congr rfl fun m _ => (neg_sub ((q ^ 2) ^ (u + s)) ((q ^ 2) ^ m)).symm, prod_neg,
        card_range, eq_div_of_mul_eq (hne s) (prod_pow_sub_pow (q ^ 2) u s)]
      linear_combination ((q ^ 2) ^ u.choose 2 * qPochhammerSelf (q ^ 2) (u + s) /
        qPochhammerSelf (q ^ 2) s) * hs
    have h5 : twistFactor q a u * q ^ u ^ 2 =
        (q / a) ^ u * ((q ^ 2) ^ u.choose 2) ^ 2 * (a ^ 2) ^ u := by
      have h6 := twistFactor_mul_pow q a u
      have h7 : (q ^ 2) ^ u.choose 2 * q ^ u = q ^ u ^ 2 := by
        rw [← pow_mul, ← pow_add, two_mul_choose_two_add]
      rw [← h7] at h6 ⊢
      field_simp
      rw [h6, div_pow, ← pow_mul a 2 u, mul_comm 2 u, pow_mul a u 2]
      field_simp
    rw [h1, h2, h3, closeWeight, twistFactor_add q a u l,
      show a ^ 2 * (q ^ 2) ^ (u + l) = a ^ 2 * (q ^ 2) ^ l * (q ^ 2) ^ u by ring, pow_add (q / a),
      mul_pow (a ^ 2), show u + l + s = u + s + l by omega]
    have := hne u; have := hne l; have := hne s; have := hne (u + l); have := hne (u + s)
    have := htw u; have := htw l; have := htw (u + s + l)
    field_simp
    linear_combination Ring.qPochhammer (a ^ 2 * (q ^ 2) ^ l * (q ^ 2) ^ u) (q ^ 2) s *
      q ^ (2 * u * l) * h5
  rw [closeOp_expandOp hq hq0 ha, closeOp, ← sum_range_reflect (fun k => (q / a) ^ k *
    (twistFactor q a (j - k) / twistFactor q a j) * _ / _ * _)]
  have hflip := sum_range_diag_flip (j + 1) fun l u => closeWeight q a (u + l) (j - (u + l)) *
    (twistFactor q a (u + l) ^ 2 * (gaussBinom (q ^ 2) (u + l) u * q ^ u ^ 2)) * f (j - l) l
  refine Eq.trans (sum_congr rfl fun h hh => ?_) (hflip.trans (sum_congr rfl fun l hl => ?_))
  · rw [swapOp, ladderOp, ← sum_range_reflect, mul_sum, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun l hl => ?_
    have hh' := mem_range.1 hh
    have hl' := mem_range.1 hl
    obtain ⟨u, rfl⟩ : ∃ u, h = u + l := ⟨h - l, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n, j = u + l + n := ⟨j - (u + l), by omega⟩
    rw [show u + l + 1 - 1 - l = u by omega, show u + l - l = u by omega,
      show u + l + n - (u + l) = n by omega, show n + u = u + l + n - l by omega,
      show u + l - u = l by omega]
    field_simp
    ring
  · have hl' := mem_range.1 hl
    obtain ⟨k, rfl⟩ : ∃ k, j = k + l := ⟨j - l, by omega⟩
    rw [show k + l + 1 - 1 - l = k by omega, show k + l - k = l by omega,
      show k + l + 1 - l = k + 1 by omega, show k + l - l = k by omega,
      show a ^ 2 * (q ^ 2) ^ (k + l) = (q ^ 2) ^ k * (a ^ 2 * (q ^ 2) ^ l) by ring,
      ← sum_gaussBinom_vandermonde, mul_sum, sum_div, sum_mul]
    refine sum_congr rfl fun u hu => ?_
    obtain ⟨s, rfl⟩ : ∃ s, k = u + s := ⟨k - u, by have := mem_range.1 hu; omega⟩
    rw [show u + s + l - (u + l) = s by omega, key, Nat.add_sub_cancel_left]

end FurtherTheorems.KnotsQuivers
