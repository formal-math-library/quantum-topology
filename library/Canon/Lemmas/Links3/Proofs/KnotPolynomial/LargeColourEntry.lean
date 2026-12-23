import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Rationality.Basic
import Canon.Published3.ColoredJones.LargeColour

/-!
# The crossings of a variable colour and the large colour R-matrix

The proof of the rationality of the coloured Jones series weighs a crossing by its own entries in
`Q` and `T`.  They are the entries of the large colour R-matrix at `q = Q` and `x = T`, of its
inverse at a negative crossing, in a rescaled basis and up to a monomial.

## Main results

* `Published3.Links.normEntry_mul_labelScale`
* `Published3.Links.normCrossing_mul_labelScale`
-/

noncomputable section

open Finset Canon.MelvinMorton

namespace Published3.Links

variable {k : Type*} [CommRing k] (s z : kˣ)

/-- The factor `∏_{1 ≤ l ≤ j} (1 - x q^(-l))` by which the basis vector `v^j` is rescaled, for
`s` and `z` that stand for `q^{1/2}` and `x^{1/2}`.  Over a domain it is zero only if `x` is one of
the powers `q, …, q^j`. -/
def labelScale (j : ℕ) : k :=
  ∏ l ∈ range j, (1 - ((z ^ (2 : ℤ) * s ^ (-(2 * ((l : ℤ) + 1))) : kˣ) : k))

/-- The factors from `r + 1` to `r + m`. -/
private def steps (r m : ℕ) : k :=
  ∏ l ∈ range m, (1 - ((z ^ (2 : ℤ) * s ^ (-(2 * ((r : ℤ) + l + 1))) : kˣ) : k))

private theorem labelScale_add (r m : ℕ) :
    labelScale s z (r + m) = labelScale s z r * steps s z r m := by
  simp [labelScale, steps, prod_range_add]

/-- The balanced binomial coefficient is the Gaussian one at the square, shifted. -/
private theorem qBinomial_eq_gaussian : ∀ n m : ℕ,
    QuantumGroup.qBinomial s n m = ((s ^ (-((m : ℤ) * ((n : ℤ) - m))) : kˣ) : k) *
      gaussian ((s ^ (2 : ℤ) : kˣ) : k) n m
  | _, 0 => by simp [gaussian_zero_right]
  | 0, m + 1 => by simp [gaussian, QuantumGroup.qBinomial]
  | n + 1, m + 1 => by
    have h₁ : (s ^ ((m : ℤ) + 1) * s ^ (-(((m + 1 : ℕ) : ℤ) * ((n : ℤ) - (m + 1 : ℕ)))) : kˣ) =
        s ^ (-(((m + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - (m + 1 : ℕ)))) *
          (s ^ (2 : ℤ)) ^ (m + 1) := by
      rw [← zpow_natCast (s ^ (2 : ℤ)), ← zpow_mul, ← zpow_add, ← zpow_add]
      congr 1
      push_cast
      ring
    have h₂ : (s ^ ((m : ℤ) - n) * s ^ (-((m : ℤ) * ((n : ℤ) - m))) : kˣ) =
        s ^ (-(((m + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - (m + 1 : ℕ)))) := by
      rw [← zpow_add]
      congr 1
      push_cast
      ring
    rw [← _root_.QuantumGroup.otherQBinom_eq, Canon.qBinom_succ_succ,
      _root_.QuantumGroup.otherQBinom_eq, _root_.QuantumGroup.otherQBinom_eq,
      qBinomial_eq_gaussian n (m + 1), qBinomial_eq_gaussian n m, gaussian, ← mul_assoc,
      ← mul_assoc, ← Units.val_mul, ← Units.val_mul, h₁, h₂, Units.val_mul,
      Units.val_pow_eq_pow_val]
    ring

/-- The factors of a crossing in `Q` and `T`. -/
private theorem prod_stepUnit (pos : Bool) (r m : ℕ) :
    ∏ i ∈ range m, ((stepUnit (z ^ (2 : ℤ)) pos : kˣ) : k) *
        (((z ^ (2 : ℤ) * (s ^ (2 : ℤ)) ^ ((i : ℤ) - (r + m : ℕ)) : kˣ) : k) - 1) =
      (if pos then (-1) ^ m * ((z ^ (-(2 * (m : ℤ))) : kˣ) : k) else 1) * steps s z r m := by
  rw [← prod_range_reflect]
  have h (i : ℕ) (hi : i ∈ range m) : ((stepUnit (z ^ (2 : ℤ)) pos : kˣ) : k) *
        (((z ^ (2 : ℤ) * (s ^ (2 : ℤ)) ^ (((m - 1 - i : ℕ) : ℤ) - (r + m : ℕ)) : kˣ) : k) - 1) =
      (if pos then -((z ^ (-2 : ℤ) : kˣ) : k) else 1) *
        (1 - ((z ^ (2 : ℤ) * s ^ (-(2 * ((r : ℤ) + i + 1))) : kˣ) : k)) := by
    have hi := mem_range.1 hi
    rw [← zpow_mul, show (2 : ℤ) * (((m - 1 - i : ℕ) : ℤ) - (r + m : ℕ)) =
      -(2 * ((r : ℤ) + i + 1)) by omega]
    cases pos
    · simp [stepUnit]
    · simp [stepUnit, zpow_neg]
      ring
  rw [prod_congr rfl h, prod_mul_distrib, prod_const, card_range, steps]
  congr 1
  cases pos
  · simp
  · simp only [if_true]
    rw [neg_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, neg_mul]

/-- The sign of a crossing. -/
private def crossingSign (pos : Bool) : ℤ := if pos then 1 else -1

/-- The factors of an entry of the R-matrix or of its inverse. -/
private theorem prod_coefficient (pos : Bool) (j m : ℕ) :
    ∏ l ∈ Icc 1 m, (1 - (((z ^ crossingSign pos) ^ (-2 : ℤ) *
        (s ^ crossingSign pos) ^ (2 * ((j : ℤ) + l)) : kˣ) : k)) =
      (if pos then (-1) ^ m * ((z ^ (-(2 * (m : ℤ))) * s ^ ((m : ℤ) * (2 * j + m + 1)) : kˣ) : k)
        else 1) * steps s z j m := by
  induction m with
  | zero => cases pos <;> simp [steps]
  | succ m ih =>
    rw [prod_Icc_succ_top (Nat.le_add_left 1 m), ih, steps, steps, prod_range_succ]
    cases pos
    · simp only [crossingSign, Bool.false_eq_true, if_false, ← zpow_mul]
      push_cast
      ring_nf
    · have h₁ : (z ^ (-(2 * ((m + 1 : ℕ) : ℤ))) *
          s ^ (((m + 1 : ℕ) : ℤ) * (2 * j + (m + 1 : ℕ) + 1)) : kˣ) =
            z ^ (-(2 * (m : ℤ))) * s ^ ((m : ℤ) * (2 * j + m + 1)) *
              (z ^ (-2 : ℤ) * s ^ (2 * ((j : ℤ) + (m + 1 : ℕ)))) := by
        rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add]
        congr 2 <;> push_cast <;> ring
      have h₂ : (z ^ (-2 : ℤ) * s ^ (2 * ((j : ℤ) + (m + 1 : ℕ))) *
          (z ^ (2 : ℤ) * s ^ (-(2 * ((j : ℤ) + m + 1)))) : kˣ) = 1 := by
        rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add]
        push_cast
        ring_nf
        simp
      simp only [crossingSign, if_true, zpow_one]
      rw [h₁, pow_succ]
      generalize z ^ (-(2 * (m : ℤ))) * s ^ ((m : ℤ) * (2 * j + m + 1)) = A
      generalize z ^ (-2 : ℤ) * s ^ (2 * ((j : ℤ) + (m + 1 : ℕ))) = e at h₂ ⊢
      generalize z ^ (2 : ℤ) * s ^ (-(2 * ((j : ℤ) + m + 1))) = e' at h₂ ⊢
      generalize
        (∏ l ∈ range m, (1 - ((z ^ (2 : ℤ) * s ^ (-(2 * ((j : ℤ) + l + 1))) : kˣ) : k))) = P
      have h₃ : (e : k) * e' = 1 := by rw [← Units.val_mul, h₂, Units.val_one]
      rw [Units.val_mul]
      linear_combination (-(-1) ^ m * A * P) * h₃

/-- The monomials of the two entries. -/
private theorem monomial_eq (pos : Bool) (r j m : ℕ) :
    (((z ^ (2 : ℤ)) ^ ((if pos then -1 else 1 : ℤ) * (((r + m : ℕ) : ℤ) - m)) *
        (s ^ (2 : ℤ)) ^ entryPower pos (r + m) j m : kˣ) : k) *
      (if pos then (-1) ^ m * ((z ^ (-(2 * (m : ℤ))) : kˣ) : k) else 1) =
    ((z ^ (crossingSign pos * ((j : ℤ) - r + 1)) * s ^ (crossingSign pos * ((j : ℤ) - r - 1)) :
        kˣ) : k) * ((s ^ (-((m : ℤ) * (((r + m : ℕ) : ℤ) - m))) : kˣ) : k) *
      (if pos then (-1) ^ m * ((z ^ (-(2 * (m : ℤ))) * s ^ ((m : ℤ) * (2 * j + m + 1)) : kˣ) : k)
        else 1) *
      (((z ^ crossingSign pos) ^ (-(((r + m : ℕ) : ℤ) - m + j + 1)) *
        (s ^ crossingSign pos) ^ (2 * (((r + m : ℕ) : ℤ) - m) * j + (((r + m : ℕ) : ℤ) - m) * m +
          (((r + m : ℕ) : ℤ) - m + j + 1)) : kˣ) : k) := by
  have htri : 2 * (((m + 1).choose 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
    have h := Nat.add_one_mul_choose_eq m 1
    rw [Nat.choose_one_right] at h
    have h' : 2 * (m + 1).choose 2 = m * (m + 1) := by linarith
    exact_mod_cast h'
  have hcomb (x y x' y' : ℤ) :
      (z ^ x * s ^ y) * (z ^ x' * s ^ y') = z ^ (x + x') * s ^ (y + y') := by
    rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add]
  have hs (y : ℤ) : s ^ y = z ^ (0 : ℤ) * s ^ y := by rw [zpow_zero, one_mul]
  cases pos
  · simp only [crossingSign, entryPower, Bool.false_eq_true, if_false, mul_one, ← Units.val_mul,
      ← zpow_mul]
    rw [hs (-((m : ℤ) * _)), hcomb, hcomb]
    congr 3 <;> push_cast <;> ring
  · have h : (z ^ (2 : ℤ)) ^ ((-1 : ℤ) * (((r + m : ℕ) : ℤ) - m)) *
        (s ^ (2 : ℤ)) ^ entryPower true (r + m) j m * (z ^ (-(2 * (m : ℤ))) * s ^ (0 : ℤ)) =
        z ^ ((j : ℤ) - r + 1) * s ^ ((j : ℤ) - r - 1) * s ^ (-((m : ℤ) * (((r + m : ℕ) : ℤ) - m))) *
          (z ^ (-(2 * (m : ℤ))) * s ^ ((m : ℤ) * (2 * j + m + 1))) *
          (z ^ (-(((r + m : ℕ) : ℤ) - m + j + 1)) * s ^ (2 * (((r + m : ℕ) : ℤ) - m) * j +
            (((r + m : ℕ) : ℤ) - m) * m + (((r + m : ℕ) : ℤ) - m + j + 1))) := by
      simp only [entryPower, if_true, ← zpow_mul]
      rw [hs (-((m : ℤ) * _)), hcomb, hcomb, hcomb, hcomb]
      congr 2
      · push_cast
        ring
      · push_cast at htri ⊢
        linear_combination htri
    rw [zpow_zero, mul_one] at h
    have h' := congrArg Units.val h
    simp only [crossingSign, if_true, one_mul, zpow_one, Units.val_mul] at h' ⊢
    linear_combination (-1) ^ m * h'

/-- The entry of a crossing from the lower label `i` and the upper label `j` to `i - m` and `j + m`,
in `Q = s²` and `T = z²`, is the coefficient of `v^(j+m) ⊗ v^(i-m)` in the image of `v^i ⊗ v^j`
under the large colour R-matrix, after the basis vectors are rescaled by `labelScale` and up to a
monomial.  At a negative crossing `s` and `z` are inverted, which gives the inverse R-matrix with
the two tensor factors exchanged. -/
theorem normEntry_mul_labelScale {pos : Bool} {ε : ℤ} (hε : ε = if pos then 1 else -1)
    (i j m : ℕ) :
    normEntry (s ^ (2 : ℤ)) (z ^ (2 : ℤ)) pos i j m *
        (labelScale s z (i - m) * labelScale s z (j + m)) =
      ((z ^ (ε * ((j : ℤ) - (i - m : ℕ) + 1)) * s ^ (ε * ((j : ℤ) - (i - m : ℕ) - 1)) : kˣ) : k) *
        LargeColour.coefficient (s ^ ε) (z ^ ε) i j m * (labelScale s z i * labelScale s z j) := by
  obtain rfl : ε = crossingSign pos := hε
  rcases lt_or_ge i m with h | h
  · rw [normEntry, gaussian_eq_zero_of_lt _ h, LargeColour.coefficient,
      _root_.QuantumGroup.qBinomial_eq_zero_of_lt _ h]
    simp
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h
  have hb : QuantumGroup.qBinomial (s ^ crossingSign pos) (r + m) m =
      QuantumGroup.qBinomial s (r + m) m := by
    cases pos
    · simp [crossingSign, _root_.QuantumGroup.qBinomial_inv]
    · simp [crossingSign]
  have hm := monomial_eq s z pos r j m
  rw [Nat.add_sub_cancel, normEntry, prod_stepUnit, LargeColour.coefficient, prod_coefficient, hb,
    qBinomial_eq_gaussian, labelScale_add, labelScale_add]
  linear_combination (gaussian ((s ^ (2 : ℤ) : kˣ) : k) (r + m) m * steps s z r m *
    labelScale s z r * labelScale s z j * steps s z j m) * hm

/-- The weight of a crossing with the upper labels `u`, `u'` and the lower labels `l`, `l'` before
and after it is the coefficient of `v^u' ⊗ v^l'` in the image of `v^l ⊗ v^u` under the large colour
R-matrix, after the basis vectors are rescaled by `labelScale` and up to a monomial.  At a negative
crossing `s` and `z` are inverted, which gives the inverse R-matrix with the two tensor factors
exchanged. -/
theorem normCrossing_mul_labelScale {pos : Bool} {ε : ℤ} (hε : ε = if pos then 1 else -1)
    (u l u' l' : ℕ) :
    normCrossing (s ^ (2 : ℤ)) (z ^ (2 : ℤ)) pos u l u' l' *
        (labelScale s z l' * labelScale s z u') =
      ((z ^ (ε * ((u : ℤ) - l' + 1)) * s ^ (ε * ((u : ℤ) - l' - 1)) : kˣ) : k) *
        LargeColour.rMatrix (s ^ ε) (z ^ ε) (u', l') (l, u) *
        (labelScale s z l * labelScale s z u) := by
  rw [normCrossing, LargeColour.rMatrix]
  by_cases h : l' ≤ l ∧ l' + u' = l + u
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h.1
    obtain rfl : u' = u + m := by omega
    have hm := normEntry_mul_labelScale s z hε (l' + m) u m
    rw [Nat.add_sub_cancel] at hm
    rw [if_pos h, if_pos ⟨Nat.le_add_right u m, by simp only; omega⟩, Nat.add_sub_cancel_left]
    simpa using hm
  · rw [if_neg h, if_neg fun h' => h (by simp only at h'; omega)]
    simp

end Published3.Links
