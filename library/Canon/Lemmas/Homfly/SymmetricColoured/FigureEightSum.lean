/-
The summation identity of the coloured invariants of the figure-eight knot.
-/
import Canon.Lemmas.ColoredJones.FigureEightSum
import Canon.Lemmas.Homfly.SymmetricColoured.BraidExpansion
import Canon.Lemmas.Homfly.SymmetricColoured.FigureEightSeq
import Mathlib.Data.Fin.Tuple.NatAntidiagonal

/-!
# The sums of the coloured invariants of the figure-eight knot

For a parameter `B`, which stands for `q ^ (N - 1)`, the double sum of the state sum of the
figure-eight knot is the single sum of its cyclotomic expansion.  The proof expands one
`q`-Pochhammer product by the `q`-binomial theorem; the sum over the middle index is then the
expansion of `1` in the products `(y; q)_k y ^ (m - k)`.  The file also compares the balanced
Gaussian binomials with `MelvinMorton.gaussBinom` at `q = v ^ (± 2)` and sums the powers of `q`
over the compositions.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.sum_figureEight_eq`: the identity of the two sums;
* `Homfly.SymColour.sum_antidiagonalTuple_gaussBinom`: the sum over the compositions.
-/

noncomputable section

open Finset MelvinMorton QHolonomic

namespace Homfly.SymColour

section Ring

variable {R : Type*} [CommRing R]

/-- The first `s` and the next `k` factors of a Pochhammer product. -/
theorem qPoch_add (Q z : R) (s k : ℕ) :
    qPoch Q z (s + k) = qPoch Q z s * qPoch Q (z * Q ^ s) k := by
  rw [qPoch, prod_range_add]
  congr 1
  exact prod_congr rfl fun i _ => by ring

/-- `1` in the products `(y; q)_k y ^ (m - k)`. -/
theorem sum_gaussBinom_qPoch_mul_pow (Q y : R) (m : ℕ) :
    ∑ k ∈ range (m + 1), gaussBinom Q m k * qPoch Q y k * y ^ (m - k) = 1 := by
  induction m with
  | zero => simp [qPoch, gaussBinom]
  | succ m ih =>
    set g : ℕ → R := fun k => Q ^ k * gaussBinom Q m k * qPoch Q y k * y ^ (m + 1 - k) with hg
    have hsplit : ∀ k, gaussBinom Q (m + 1) (k + 1) * qPoch Q y (k + 1) * y ^ (m + 1 - (k + 1)) =
        gaussBinom Q m k * qPoch Q y (k + 1) * y ^ (m - k) + g (k + 1) := fun k => by
      simp only [hg, gaussBinom, Nat.add_sub_add_right]
      ring
    have hshift : ∑ k ∈ range (m + 1), g (k + 1) + g 0 = ∑ k ∈ range (m + 1), g k := by
      rw [← sum_range_succ' g (m + 1), sum_range_succ,
        show g (m + 1) = 0 by simp [hg, gaussBinom_eq_zero_of_lt Q (Nat.lt_succ_self m)], add_zero]
    rw [sum_range_succ', sum_congr rfl fun k _ => hsplit k, sum_add_distrib, add_assoc,
      show gaussBinom Q (m + 1) 0 * qPoch Q y 0 * y ^ (m + 1 - 0) = g 0 by
        simp [hg, gaussBinom_zero_right], hshift, ← sum_add_distrib]
    refine (sum_congr rfl fun k hk => ?_).trans ih
    have hk' : m + 1 - k = m - k + 1 := by have := mem_range.1 hk; omega
    simp only [hg, hk', qPoch_succ]
    ring

/-- The hockey stick of the Gaussian binomials. -/
theorem sum_pow_mul_gaussBinom (q : R) (M T : ℕ) :
    ∑ t ∈ range (T + 1), q ^ t * gaussBinom q (M + t) t = gaussBinom q (M + 1 + T) T := by
  induction T with
  | zero => simp [gaussBinom_zero_right]
  | succ T ih =>
    rw [sum_range_succ, ih, show M + (T + 1) = M + 1 + T by omega,
      show M + 1 + (T + 1) = M + 1 + T + 1 by omega]
    rfl

/-- **The powers of `q` over the compositions of `r` in `d + 1` parts**, weighted by a Gaussian
binomial of the last part. -/
theorem sum_antidiagonalTuple_gaussBinom (q : R) (d r a : ℕ) :
    ∑ z ∈ Nat.antidiagonalTuple (d + 1) r,
        q ^ (∑ i : Fin (d + 1), (i : ℕ) * z i) * gaussBinom q (z (Fin.last d)) a =
      if a ≤ r then q ^ (d * a) * gaussBinom q (d + r) (r - a) else 0 := by
  induction d generalizing r with
  | zero =>
    rw [Nat.antidiagonalTuple_one, sum_singleton]
    split_ifs with h
    · have := gaussBinom_symm q a (r - a)
      rw [Nat.add_sub_cancel' h] at this
      simp [this]
    · simp [gaussBinom_eq_zero_of_lt q (not_le.1 h)]
  | succ d ih =>
    have hsum : ∑ z ∈ Nat.antidiagonalTuple (d + 1 + 1) r,
          q ^ (∑ i : Fin (d + 1 + 1), (i : ℕ) * z i) * gaussBinom q (z (Fin.last (d + 1))) a =
        ∑ p ∈ antidiagonal r, q ^ p.2 * ∑ z ∈ Nat.antidiagonalTuple (d + 1) p.2,
          q ^ (∑ i : Fin (d + 1), (i : ℕ) * z i) * gaussBinom q (z (Fin.last d)) a := by
      simp only [mul_sum]
      rw [sum_sigma' (antidiagonal r)]
      refine sum_bij' (fun z _ => ⟨(z 0, ∑ i, Fin.tail z i), Fin.tail z⟩)
        (fun x _ => Fin.cons x.1.1 x.2) (fun z hz => ?_) (fun x hx => ?_)
        (fun z _ => Fin.cons_self_tail z) (fun x hx => ?_) fun z hz => ?_
      · simp only [Nat.mem_antidiagonalTuple, Fin.sum_univ_succ (n := d + 1)] at hz
        simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, Nat.mem_antidiagonalTuple]
        exact ⟨hz, trivial⟩
      · simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, Nat.mem_antidiagonalTuple] at hx ⊢
        rw [Fin.sum_univ_succ]
        simp [hx.2, hx.1]
      · simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, Nat.mem_antidiagonalTuple] at hx
        obtain ⟨⟨i, j⟩, x⟩ := x
        simp only [Fin.cons_zero, Fin.tail_cons]
        simp only at hx
        rw [hx.2]
      · rw [Nat.mem_antidiagonalTuple, Fin.sum_univ_succ] at hz
        dsimp only
        rw [← mul_assoc, ← pow_add, show Fin.tail z (Fin.last d) = z (Fin.last (d + 1)) from rfl,
          Fin.sum_univ_succ (f := fun i : Fin (d + 2) => (i : ℕ) * z i)]
        congr 2
        simp only [Fin.val_zero, zero_mul, zero_add, Fin.val_succ, add_mul, one_mul,
          sum_add_distrib, Fin.tail]
        ring
    rw [hsum, sum_congr rfl fun p _ => congrArg (q ^ p.2 * ·) (ih p.2),
      Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [mul_ite, mul_zero]
    rw [← sum_range_reflect]
    split_ifs with h
    · obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.succ_eq_add_one, show a + T + 1 = a + (T + 1) by omega, sum_range_add,
        sum_eq_zero (fun j hj => if_neg (by have := mem_range.1 hj; omega)), zero_add]
      rw [Nat.add_sub_cancel_left, show d + 1 + (a + T) = d + a + 1 + T by omega,
        ← sum_pow_mul_gaussBinom, mul_sum]
      refine sum_congr rfl fun t ht => ?_
      have := mem_range.1 ht
      have h1 : a + T - (a + (T + 1) - 1 - (a + t)) = a + t := by omega
      rw [h1, if_pos (by omega), Nat.add_sub_cancel_left, ← add_assoc]
      ring
    · exact sum_eq_zero fun j hj => if_neg (by have := mem_range.1 hj; omega)

/-- The product of three Gaussian binomials in the two ways of choosing. -/
theorem gaussBinom_trinomial (q : R) {n b k s a : ℕ} (hb : b = k + s) (ha : a ≤ s) (hn : b ≤ n) :
    gaussBinom q n b * gaussBinom q b a * gaussBinom q (b - a) (s - a) =
      gaussBinom q n s * gaussBinom q s a * gaussBinom q (n - s) k := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ha
  subst hb
  have h1 := gaussBinom_mul_gaussBinom q a j k
  have h2 := gaussBinom_mul_gaussBinom q e k (a + j)
  have s1 := gaussBinom_symm q a (j + k)
  have s2 := gaussBinom_symm q j k
  have s3 := gaussBinom_symm q (a + j) k
  have s4 := gaussBinom_symm q a j
  have ek : k + (a + j) + e - (a + j) = e + k := by omega
  have eb : k + (a + j) - a = j + k := by omega
  rw [ek, eb, Nat.add_sub_cancel_left, show k + (a + j) + e = e + k + (a + j) by omega,
    show k + (a + j) = a + j + k by omega, s2, s4]
  rw [← add_assoc] at s1
  rw [s1]
  rw [show k + (a + j) = a + j + k by omega, s3, show e + k + (a + j) = e + k + (a + j) from rfl]
    at h2
  linear_combination gaussBinom q (e + k + (a + j)) (a + j + k) * h1 + gaussBinom q (a + j) j * h2

end Ring

variable {K : Type*} [Field K]

/-- **The double sum of the figure-eight knot is a single sum.** -/
theorem sum_figureEight_eq {B Q : K} (hB : B ≠ 0) (hQ : Q ≠ 0) (n : ℕ) :
    ∑ b ∈ range (n + 1), ∑ a ∈ range (b + 1),
        B ^ (n - b) * (B ^ a * Q ^ (a * b))⁻¹ * gaussBinom Q n b * qPoch Q B b *
          gaussBinom Q b a * gammaProd Q (b - a) (n - b) =
      ∑ s ∈ range (n + 1),
        gaussBinom Q n s * qPoch Q B s * ((B * Q ^ n) ^ s)⁻¹ * qPoch Q (B * Q ^ (n + 1)) s := by
  let F : ℕ → ℕ → ℕ → K := fun b s a => B ^ (n - b) * (B ^ a * Q ^ (a * b))⁻¹ * gaussBinom Q n b *
    qPoch Q B b * gaussBinom Q b a *
      (gaussBinom Q (b - a) (s - a) * ((-1) ^ (s - a) * Q ^ (s - a).choose 2 *
        (Q ^ (n - b + 1)) ^ (s - a)))
  have expand : ∀ b ∈ range (n + 1), ∑ a ∈ range (b + 1),
      B ^ (n - b) * (B ^ a * Q ^ (a * b))⁻¹ * gaussBinom Q n b * qPoch Q B b *
        gaussBinom Q b a * gammaProd Q (b - a) (n - b) =
      ∑ s ∈ range (b + 1), ∑ a ∈ range (s + 1), F b s a := by
    intro b _
    refine Eq.trans ?_ (sum_range_succ_sum_range_sub (fun a j => F b (a + j) a) b |>.trans
      (sum_congr rfl fun s _ => sum_congr rfl fun a ha => ?_))
    · refine sum_congr rfl fun a _ => ?_
      simp only [F, Nat.add_sub_cancel_left, ← mul_sum, ← qPoch_eq_sum, qPoch_pow_succ]
    · simp only [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 ha))]
  rw [sum_congr rfl expand,
    sum_range_succ_sum_range_succ (fun b s => ∑ a ∈ range (s + 1), F b s a) n,
    sum_comm' (s' := fun s => range (n - s + 1)) (t' := range (n + 1))
      (fun x y => by simp only [mem_range]; omega)]
  refine sum_congr rfl fun s hs => ?_
  have hs' : s ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hs)
  rw [sum_comm]
  have hone : ∀ a ∈ range (s + 1), ∑ k ∈ range (n - s + 1), F (k + s) s a =
      gaussBinom Q n s * qPoch Q B s * (gaussBinom Q s a *
        ((-1) ^ (s - a) * Q ^ (s - a).choose 2 * Q ^ (s - a) * (B ^ a * Q ^ (a * n))⁻¹)) := by
    intro a ha
    have ha' : a ≤ s := Nat.lt_succ_iff.1 (mem_range.1 ha)
    refine (sum_congr rfl ?_).trans ((mul_sum _ _ _).symm.trans
      ((congrArg _ (sum_gaussBinom_qPoch_mul_pow Q (B * Q ^ s) (n - s))).trans (mul_one _)))
    intro k hk
    have hk' : k ≤ n - s := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have htri := gaussBinom_trinomial Q (n := n) (b := k + s) rfl ha' (by omega)
    have hp : qPoch Q B (k + s) = qPoch Q B s * qPoch Q (B * Q ^ s) k := by
      rw [add_comm k s, qPoch_add]
    have hpow : B ^ (n - (k + s)) * (B ^ a * Q ^ (a * (k + s)))⁻¹ *
        (Q ^ (n - (k + s) + 1)) ^ (s - a) =
        Q ^ (s - a) * (B ^ a * Q ^ (a * n))⁻¹ * (B * Q ^ s) ^ (n - s - k) := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk'
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ha'
      have h1 : n - (k + (a + j)) = e := by omega
      rw [h1, he, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
        show n = k + (a + j) + e by omega, ← pow_mul, mul_pow, ← pow_mul]
      field_simp
      ring
    calc F (k + s) s a = gaussBinom Q n (k + s) * gaussBinom Q (k + s) a *
          gaussBinom Q (k + s - a) (s - a) * qPoch Q B (k + s) *
          ((-1) ^ (s - a) * Q ^ (s - a).choose 2) *
          (B ^ (n - (k + s)) * (B ^ a * Q ^ (a * (k + s)))⁻¹ *
            (Q ^ (n - (k + s) + 1)) ^ (s - a)) := by simp only [F]; ring
      _ = _ := by rw [htri, hp, hpow]; ring
  rw [sum_congr rfl hone, ← mul_sum, mul_assoc (gaussBinom Q n s * qPoch Q B s)]
  congr 1
  rw [qPoch_eq_sum, mul_sum, ← sum_range_reflect _ (s + 1)]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ s := Nat.lt_succ_iff.1 (mem_range.1 hj)
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hj'
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.add_sub_cancel,
    gaussBinom_symm Q j a, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  field_simp
  ring

variable (v : Kˣ)

/-- The parameter `v ^ (-2)` of the Gaussian binomials. -/
def sqInv : K := ((v ^ (-2 : ℤ) : Kˣ) : K)

/-- The balanced factorial in `q`-products. -/
theorem qFact_natCast_eq_gammaProd (t : ℕ) :
    qFact v (t : ℤ) = ((v ^ ((t + 1).choose 2 : ℤ) : Kˣ) : K) * gammaProd (sqInv v) t 0 := by
  induction t with
  | zero => simp [qFact_zero, gammaProd]
  | succ t ih =>
    rw [qFact_natCast_eq_prod, prod_range_succ, ← qFact_natCast_eq_prod, ih,
      show gammaProd (sqInv v) (t + 1) 0 = gammaProd (sqInv v) t 0 * (1 - sqInv v ^ (0 + t + 1))
        from prod_range_succ _ _,
      show (t + 1 + 1).choose 2 = (t + 1).choose 2 + (t + 1) by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm],
      Nat.cast_add, zpow_add, Units.val_mul]
    simp only [brc, sqInv, zero_add, Units.val_zpow_eq_zpow_val, ← zpow_natCast (n := t + 1),
      zpow_neg, Nat.cast_add, Nat.cast_one, Units.val_inv_eq_inv_val]
    have hw : ((v : K) ^ (2 : ℤ))⁻¹ ^ ((t : ℤ) + 1) =
        ((v : K) ^ ((t : ℤ) + 1))⁻¹ * ((v : K) ^ ((t : ℤ) + 1))⁻¹ := by
      rw [inv_zpow, ← zpow_mul, ← mul_inv, ← zpow_add₀ v.ne_zero]
      congr 2
      ring
    have := zpow_ne_zero ((t : ℤ) + 1) v.ne_zero
    rw [hw]
    field_simp

/-- The balanced binomial at `v ^ (-2)`. -/
theorem symBinom_eq_gaussBinom (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (n t : ℕ) :
    symBinom v n t =
      ((v ^ ((t : ℤ) * ((n : ℤ) - t)) : Kˣ) : K) * gaussBinom (sqInv v) n t := by
  rcases lt_or_ge n t with h | h
  · rw [symBinom_eq_zero h, gaussBinom_eq_zero_of_lt _ h, mul_zero]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  have hne : ∀ m : ℕ, qFact v (m : ℤ) ≠ 0 := fun m => by
    simpa using qFact_ne_zero v hv one_ne_zero (Nat.cast_nonneg m)
  have hr : ((t + r : ℕ) : ℤ) - t = (r : ℕ) := by omega
  rw [symBinom_eq, hr, qFactInv_of_nonneg v (by omega), qFactInv_of_nonneg v (by omega)]
  have h1 := hne t
  have h2 := hne r
  field_simp
  rw [qFact_natCast_eq_gammaProd, qFact_natCast_eq_gammaProd, qFact_natCast_eq_gammaProd,
    add_comm t r, ← gaussBinom_mul_gammaProd_mul (sqInv v) r t, add_comm r t]
  have hexp : ((t + r + 1).choose 2 : ℤ) =
      (t : ℤ) * r + (t + 1).choose 2 + (r + 1).choose 2 := by
    have e1 := ColoredJones.cast_choose_two_mul_two (t + r + 1)
    have e2 := ColoredJones.cast_choose_two_mul_two (t + 1)
    have e3 := ColoredJones.cast_choose_two_mul_two (r + 1)
    push_cast at e1 e2 e3
    linarith
  rw [hexp, zpow_add, zpow_add, Units.val_mul, Units.val_mul]
  ring

/-- The inversion of the parameter of a Gaussian binomial. -/
theorem gaussBinom_inv (q : Kˣ) (r k : ℕ) :
    gaussBinom (q : K) (r + k) k = (q : K) ^ (r * k) * gaussBinom ((q⁻¹ : Kˣ) : K) (r + k) k := by
  suffices H : ∀ s r k : ℕ, r + k = s → gaussBinom (q : K) (r + k) k =
      (q : K) ^ (r * k) * gaussBinom ((q⁻¹ : Kˣ) : K) (r + k) k from H _ r k rfl
  intro s
  induction s with
  | zero =>
    intro r k h
    obtain rfl : r = 0 := by omega
    obtain rfl : k = 0 := by omega
    simp [gaussBinom]
  | succ s ih =>
    intro r k h
    rcases k with _ | k
    · simp [gaussBinom_zero_right]
    rcases r with _ | r
    · simp [gaussBinom_self]
    have h1 := ih (r + 1) k (by omega)
    have h2 := ih r (k + 1) (by omega)
    rw [show r + 1 + (k + 1) = r + 1 + k + 1 by omega]
    nth_rewrite 2 [gaussBinom_succ_add]
    rw [gaussBinom, h1, show r + 1 + k = r + (k + 1) by omega, h2, mul_add]
    have hq : (q : K) ^ (r + 1) * ((q⁻¹ : Kˣ) : K) ^ (r + 1) = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    linear_combination -((q : K) ^ ((r + 1) * k) *
      gaussBinom ((q⁻¹ : Kˣ) : K) (r + (k + 1)) k) * hq

end Homfly.SymColour

end
