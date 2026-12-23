import Canon.Published3.ColouredJones.CrossingWeight
import Canon.Lemmas.ColoredJones.Tail.LocalRaising
import Canon.Lemmas.QuantumSl2.HabiroPProduct

/-!
# The weight of a crossing in the coloured vertex sum

The proof about the tails of the coloured Jones polynomials counts at each of the four ends of a
crossing the strands that leave it there, and gives the crossing a weight in units `A` and `η`
with `η⁴ = -A²` and `q = A⁻⁴`.  Garoufalidis and Lê label the four arcs by numbers, which count
the strands against the direction of the arc, and give the crossing a weight in a square root of
`q`, here `A⁻²`.  The two weights are the same up to the factor `A^(± (n² + 2 n))` of the framing
and one factor for each of the four arcs.  The factor of an arc with the label `x` is `(q)_x` at
its upper end and the inverse at its lower end, which cancel along the arc, times a power of `η`,
which belongs to the turning of the arc.

## Main results

* `Published3.Links.CrossingWeight.crossingWeight_comparison`: the two weights.
-/

open PowerSeries

namespace Published3.Links.CrossingWeight

open Published3.ColouredJones

variable {R : Type*} [CommRing R] {A η : Rˣ} {φ : PowerSeries ℤ →+* R}

/-- The product `(q)_n` in the ring is the image of the power series. -/
theorem map_qPochhammerSelf (q : R) (hq : φ X = q) (n : ℕ) :
    φ (qPochhammerSelf X n) = qPochhammerSelf q n := by
  simp [qPochhammerSelf, hq]

/-- The product `(q)_n` is invertible. -/
theorem qPochhammerSelf_mul_map_invOfUnit (q : R) (hq : φ X = q) (n : ℕ) :
    qPochhammerSelf q n * φ (invOfUnit (qPochhammerSelf X n) 1) = 1 := by
  rw [← map_qPochhammerSelf q hq, ← map_mul, Diagram.PD.qPochhammerSelf_X_mul_invOfUnit, map_one]

/-- The falling product of `q`-numbers as a quotient of the products `(q)_n`. -/
theorem qFallingProd_mul_qPochhammerSelf (u : Rˣ) (m : ℕ) : ∀ i : ℕ,
    qFallingProd u ((m + i : ℕ) : ℤ) i * qPochhammerSelf (u : R) m =
      (-1) ^ i * qPochhammerSelf (u : R) (m + i)
  | 0 => by simp [qFallingProd]
  | i + 1 => by
    have h := qFallingProd_mul_qPochhammerSelf u m i
    rw [← add_assoc, Nat.cast_succ, QuantumSl2.qFallingProd_succ_succ, mul_assoc, h,
      show qPochhammerSelf (u : R) (m + i + 1) =
        qPochhammerSelf (u : R) (m + i) * (1 - (u : R) ^ (m + i + 1)) from
      Finset.prod_Icc_succ_top (by omega) _, qNum, ← Nat.cast_succ, zpow_natCast,
      Units.val_pow_eq_pow_val, Nat.succ_eq_add_one]
    ring

/-- The Gaussian binomial coefficient as a quotient of the products `(q)_n`. -/
theorem qBinomial_eq (u : Rˣ) (hq : φ X = (u : R)) (m i : ℕ) :
    qBinomial u ((m + i : ℕ) : ℤ) i = qPochhammerSelf (u : R) (m + i) *
      (φ (invOfUnit (qPochhammerSelf X m) 1) * φ (invOfUnit (qPochhammerSelf X i) 1)) := by
  have h := QuantumSl2.qFallingProd_eq_qBinomialNat_mul u (m + i) i
  have h1 := qFallingProd_mul_qPochhammerSelf u m i
  have h2 := qFallingProd_mul_qPochhammerSelf u 0 i
  have h0 : qPochhammerSelf (u : R) 0 = 1 := by simp [qPochhammerSelf]
  rw [zero_add, h0, mul_one] at h2
  rw [h, h2] at h1
  have h3 : ((-1 : R) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hm := qPochhammerSelf_mul_map_invOfUnit (u : R) hq m
  have hi := qPochhammerSelf_mul_map_invOfUnit (u : R) hq i
  change qBinomialNat u (m + i) i = _
  generalize φ (invOfUnit (qPochhammerSelf X m) 1) = x at hm ⊢
  generalize φ (invOfUnit (qPochhammerSelf X i) 1) = y at hi ⊢
  generalize qBinomialNat u (m + i) i = B at h1 ⊢
  generalize qPochhammerSelf (u : R) (m + i) = P at h1 ⊢
  have h4 : B * (qPochhammerSelf (u : R) m * qPochhammerSelf (u : R) i) = P := by
    linear_combination (-1 : R) ^ i * h1 + (P - B * (qPochhammerSelf (u : R) m *
      qPochhammerSelf (u : R) i)) * h3
  rw [← h4]
  linear_combination -B * hm - B * qPochhammerSelf (u : R) m * x * hi

/-- The weight of the vertex sum at counts for which no factor vanishes. -/
theorem tail_crossingWeight_eq (η : Rˣ) {q : R} (hq : φ X = q) {n i j k : ℕ} {m₁ m₃ : ℤ}
    (hi : i ≤ n) (hj : j ≤ n) (hk : (i : ℤ) + j - n = k) (h₁ : 0 ≤ m₁) (h₃ : 0 ≤ m₃) :
    ColoredJones.Tail.crossingWeight η A φ n i m₁ j m₃ =
      ((A ^ ((n : ℤ) ^ 2 - 2 * ((n - i) * m₃ + (n - j) * m₁)) * η ^ (2 * (k : ℤ)) : Rˣ) : R) *
        (qPochhammerSelf q i * φ (invOfUnit (qPochhammerSelf X (n - i)) 1) *
          (qPochhammerSelf q j * φ (invOfUnit (qPochhammerSelf X (n - j)) 1)) *
          φ (invOfUnit (qPochhammerSelf X k) 1)) := by
  have hi' : (n : ℤ) - i = (n - i : ℕ) := (Nat.cast_sub hi).symm
  have hj' : (n : ℤ) - j = (n - j : ℕ) := (Nat.cast_sub hj).symm
  have hN : ∀ m : ℕ, ¬((m : ℤ) < 0) := fun m => (Int.natCast_nonneg m).not_gt
  rw [ColoredJones.Tail.crossingWeight, hk, hi', hj']
  simp only [ColoredJones.Tail.qNum, ColoredJones.Tail.qDen, ColoredJones.Tail.nonnegOne, hN,
    h₁.not_gt, h₃.not_gt, if_false, Int.toNat_natCast, map_qPochhammerSelf q hq, mul_one]

/-- The products of two weights with factors for the arcs, in which invertible factors cancel. -/
theorem mul_weight_eq {u₁ u₂ pa pb pc pd pk pm xa xb xd xk yk : R} (hb : pb * xb = 1)
    (hk : pk * yk = 1) (hd : pd * xd = 1) :
    pa * pb * (u₁ * u₂ * pk * (pm * (xa * xk)) * (pc * (xb * yk))) =
      u₁ * (pc * pd * (u₂ * (pa * xa * (pm * xd) * xk))) := by
  linear_combination u₁ * u₂ * pa * pm * xa * xk * pc * (pk * yk * hb + hk - hd)

/-- The weights of a positive crossing. -/
theorem crossingWeight_positive {v : Rˣ} (hv : v = A ^ (-2 : ℤ)) (hq : φ X = (v : R) ^ 2)
    {n a b c d : ℕ} (h : a + b = c + d) :
    qPochhammerSelf (v ^ 2 : R) a * qPochhammerSelf (v ^ 2 : R) b *
        crossingWeight v n true a b c d =
      ((A ^ (-(n ^ 2 + 2 * n) : ℤ) * η ^ (b + d - a - c : ℤ) : Rˣ) : R) *
        (qPochhammerSelf (v ^ 2 : R) c * qPochhammerSelf (v ^ 2 : R) d *
          ColoredJones.Tail.crossingWeight η A φ n a (n - c) (n - d) b) := by
  by_cases h0 : (a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ d ≤ n) ∧ d ≤ a
  · obtain ⟨⟨ha, hb, hc, hd⟩, hda⟩ := h0
    have e1 : (n : ℤ) - d = (n - d : ℕ) := (Nat.cast_sub hd).symm
    have q1 := qBinomial_eq (v ^ 2) hq (n - a) (a - d)
    have q2 := qBinomial_eq (v ^ 2) hq b (c - b)
    rw [show n - a + (a - d) = n - d by omega, Units.val_pow_eq_pow_val] at q1
    rw [show b + (c - b) = c by omega, Units.val_pow_eq_pow_val] at q2
    have hU : v ^ (n + n * d + n * b - a * b - d * c : ℤ) =
        A ^ (-(n ^ 2 + 2 * n) : ℤ) * η ^ (b + d - a - c : ℤ) *
          (A ^ ((n : ℤ) ^ 2 - 2 * ((n - a) * b + (n - (n - d : ℕ)) * (n - c))) *
            η ^ (2 * ((a - d : ℕ) : ℤ))) := by
      have e2 : (b + d - a - c : ℤ) = -(2 * ((a - d : ℕ) : ℤ)) := by omega
      rw [e2, hv, ← zpow_mul, zpow_neg η, mul_mul_mul_comm, ← zpow_add, inv_mul_cancel, mul_one,
        ← e1]
      congr 1
      ring
    rw [crossingWeight, if_pos ⟨⟨ha, hb, hc, hd⟩, h, by simpa using hda⟩, if_pos rfl, e1, q1, q2,
      tail_crossingWeight_eq η hq (k := a - d) ha (Nat.sub_le n d) (by omega) (by omega) (by omega),
      hU, Units.val_mul (A ^ _ * η ^ _), Nat.sub_sub_self hd]
    exact mul_weight_eq (qPochhammerSelf_mul_map_invOfUnit _ hq b)
      (qPochhammerSelf_mul_map_invOfUnit _ hq _) (qPochhammerSelf_mul_map_invOfUnit _ hq d)
  · have h1 : crossingWeight v n true a b c d = 0 :=
      if_neg fun h' => h0 ⟨h'.1, by simpa using h'.2.2⟩
    have h2 : ColoredJones.Tail.crossingWeight η A φ n a (n - c) (n - d) b = 0 := by
      by_contra h'
      have := ColoredJones.Tail.le_of_crossingWeight_ne_zero h'
      exact h0 (by omega)
    rw [h1, h2, mul_zero, mul_zero, mul_zero]

/-- The weights of a negative crossing. -/
theorem crossingWeight_negative {v : Rˣ} (hv : v = A ^ (-2 : ℤ)) (hq : φ X = (v : R) ^ 2)
    (hη : (η : R) ^ 4 = -(A : R) ^ 2) {n a b c d : ℕ} (h : a + b = c + d) :
    qPochhammerSelf (v ^ 2 : R) a * qPochhammerSelf (v ^ 2 : R) b *
        crossingWeight v n false a b c d =
      ((A ^ (n ^ 2 + 2 * n : ℤ) * η ^ (b + d - a - c : ℤ) : Rˣ) : R) *
        (qPochhammerSelf (v ^ 2 : R) c * qPochhammerSelf (v ^ 2 : R) d *
          ColoredJones.Tail.crossingWeight η A φ n b a (n - c) (n - d)) := by
  by_cases h0 : (a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ d ≤ n) ∧ a ≤ d
  · obtain ⟨⟨ha, hb, hc, hd⟩, had⟩ := h0
    have e1 : (n : ℤ) - c = (n - c : ℕ) := (Nat.cast_sub hc).symm
    have q1 := qBinomial_eq (v ^ 2) hq (n - b) (b - c)
    have q2 := qBinomial_eq (v ^ 2) hq a (d - a)
    rw [show n - b + (b - c) = n - c by omega, Units.val_pow_eq_pow_val] at q1
    rw [show a + (d - a) = d by omega, Units.val_pow_eq_pow_val] at q2
    have hη' : η ^ (4 : ℤ) = -A ^ (2 : ℤ) := Units.ext (by
      rw [Units.val_neg, ← Nat.cast_ofNat (R := ℤ), zpow_natCast, Units.val_pow_eq_pow_val, hη]
      rfl)
    have hU : (-1) ^ (b - c) * v ^ (-n - n * b - n * d + b * d + a * c - b + c : ℤ) =
        A ^ (n ^ 2 + 2 * n : ℤ) * η ^ (b + d - a - c : ℤ) *
          (A ^ ((n : ℤ) ^ 2 - 2 * ((n - b) * (n - d) + (n - (n - c : ℕ)) * a)) *
            η ^ (2 * ((b - c : ℕ) : ℤ))) := by
      have e2 : (b + d - a - c : ℤ) = 2 * ((b - c : ℕ) : ℤ) := by omega
      have e3 : (2 * ((b - c : ℕ) : ℤ)) + 2 * ((b - c : ℕ) : ℤ) = 4 * ((b - c : ℕ) : ℤ) := by ring
      rw [e2, hv, ← zpow_mul, mul_mul_mul_comm, ← zpow_add, ← zpow_add, e3, zpow_mul η, hη',
        zpow_natCast, neg_pow (A ^ (2 : ℤ)), ← zpow_natCast (A ^ (2 : ℤ)), ← zpow_mul,
        mul_left_comm, ← zpow_add, ← e1, Nat.cast_sub (by omega)]
      congr 2
      ring
    have hU' : (-1 : R) ^ (b - c) *
        ((v ^ (-n - n * b - n * d + b * d + a * c - b + c : ℤ) : Rˣ) : R) = _ :=
      .trans (by simp) (congrArg Units.val hU)
    rw [crossingWeight, if_pos ⟨⟨ha, hb, hc, hd⟩, h, by simpa using had⟩,
      if_neg Bool.false_ne_true, e1, q1, q2, hU',
      tail_crossingWeight_eq η hq (k := b - c) hb (Nat.sub_le n c) (by omega) (by omega) (by omega),
      Units.val_mul (A ^ _ * η ^ _), Nat.sub_sub_self hc, mul_comm (qPochhammerSelf _ a),
      mul_comm (qPochhammerSelf _ c), show d - a = b - c by omega]
    exact mul_weight_eq (qPochhammerSelf_mul_map_invOfUnit _ hq a)
      (qPochhammerSelf_mul_map_invOfUnit _ hq _) (qPochhammerSelf_mul_map_invOfUnit _ hq c)
  · have h1 : crossingWeight v n false a b c d = 0 :=
      if_neg fun h' => h0 ⟨h'.1, by simpa using h'.2.2⟩
    have h2 : ColoredJones.Tail.crossingWeight η A φ n b a (n - c) (n - d) = 0 := by
      by_contra h'
      have := ColoredJones.Tail.le_of_crossingWeight_ne_zero h'
      exact h0 (by omega)
    rw [h1, h2, mul_zero, mul_zero, mul_zero]

/-- **The two weights of a crossing agree** up to the factor of the framing and one factor for each
of the four arcs.  The counts are those of a crossing with the labels `a`, `b` above and `c`, `d`
below, listed counterclockwise from an end of the lower strand: at a positive crossing from the
upper left end and at a negative one from the upper right end.  Officially `a`, `b` stand below and
`c`, `d` above.  This gives the same weight, which does not change when the crossing is turned by
half a turn and the labels are subtracted from `n`. -/
theorem crossingWeight_comparison {v : Rˣ} (hv : v = A ^ (-2 : ℤ)) (hq : φ X = (v : R) ^ 2)
    (hη : (η : R) ^ 4 = -(A : R) ^ 2) {n a b c d : ℕ} (h : a + b = c + d) :
    qPochhammerSelf (v ^ 2 : R) a * qPochhammerSelf (v ^ 2 : R) b *
        crossingWeight v n true a b c d =
      ((A ^ (-(n ^ 2 + 2 * n) : ℤ) * η ^ (b + d - a - c : ℤ) : Rˣ) : R) *
        (qPochhammerSelf (v ^ 2 : R) c * qPochhammerSelf (v ^ 2 : R) d *
          ColoredJones.Tail.crossingWeight η A φ n a (n - c) (n - d) b) ∧
    qPochhammerSelf (v ^ 2 : R) a * qPochhammerSelf (v ^ 2 : R) b *
        crossingWeight v n false a b c d =
      ((A ^ (n ^ 2 + 2 * n : ℤ) * η ^ (b + d - a - c : ℤ) : Rˣ) : R) *
        (qPochhammerSelf (v ^ 2 : R) c * qPochhammerSelf (v ^ 2 : R) d *
          ColoredJones.Tail.crossingWeight η A φ n b a (n - c) (n - d)) :=
  ⟨crossingWeight_positive hv hq h, crossingWeight_negative hv hq hη h⟩

end Published3.Links.CrossingWeight
