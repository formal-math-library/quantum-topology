/-
The braiding of symmetric powers expanded along its last colour.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.Braid
import Canon.Lemmas.QHolonomic.ProperBinomial

/-!
# The braiding of symmetric powers expanded along its last colour

Let `b` have no colour above `i` and let `m = b i`.  The recursion of `Homfly.SymColour.symBraid`
from the colour `i + 1` sums to
`[m, r] R (x^a ⊗ x^(b - r e_i + r e_(i+1))) = ∑ s, (-1) ^ s v ^ (s (r - 1 - m)) [a_i, s]
F_i^(r - s) R (x^(a - s e_i + s e_(i+1)) ⊗ x^b)`, with `F_i^(t)` the divided powers of the
generator on pairs, whose matrix entries are products of two Gaussian binomial coefficients and a
power of `v`; the inverse braiding has a formula of the same shape.  All three are inductions by
`[x + y] = v ^ y [x] + v ^ (-x) [y]`.  The braiding and its inverse preserve the content.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.divLower_single`, `Homfly.SymColour.divLower_apply`;
* `Homfly.SymColour.symBraid_expansion`, `Homfly.SymColour.symBraidInv_expansion`;
* `Homfly.SymColour.symBraid_content`, `Homfly.SymColour.symBraidInv_content`.
-/

noncomputable section

open Finset QHolonomic

namespace Homfly.SymColour

variable {K : Type*} [Field K] (v : Kˣ)

/-- The quantum integer is the bracket divided by `v - v⁻¹`. -/
theorem qInt_eq_brc_div (m : ℤ) : qInt v m = brc v m / ((v : K) - ((v⁻¹ : Kˣ) : K)) := rfl

/-- The addition rule of quantum integers. -/
theorem qInt_add (x y : ℤ) :
    qInt v (x + y) = ((v ^ y : Kˣ) : K) * qInt v x + ((v ^ (-x) : Kˣ) : K) * qInt v y := by
  simp only [qInt, ← mul_div_assoc, ← add_div, mul_sub, ← Units.val_mul, ← zpow_add, neg_add,
    add_comm y x]
  congr 1
  rw [add_comm (-x) y, ← sub_eq_neg_add, ← sub_eq_add_neg]
  ring

variable {v}

/-- The quantum integer of a nonzero integer does not vanish. -/
theorem qInt_ne_zero_of_zpow (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) {m : ℤ} (hm : m ≠ 0) :
    qInt v m ≠ 0 := by
  rw [qInt_eq_brc_div]
  refine div_ne_zero (by simpa using brc_ne_zero v hv one_ne_zero hm) ?_
  have := brc_ne_zero v hv one_ne_zero (n := 1) one_ne_zero
  simpa [brc] using this

variable (v) in
/-- The Gaussian binomial coefficient of two natural numbers. -/
def symBinom (n t : ℕ) : K :=
  zBinom v n t

/-- The Gaussian binomial coefficient as a quotient of factorials. -/
theorem symBinom_eq (n t : ℕ) :
    symBinom v n t = qFact v n * qFactInv v t * qFactInv v ((n : ℤ) - t) := by
  rw [symBinom, zBinom, qFactInv_of_neg v (by omega : -(n : ℤ) - 1 < 0), mul_zero, add_zero]

/-- The Gaussian binomial coefficient vanishes above the diagonal. -/
theorem symBinom_eq_zero {n t : ℕ} (h : n < t) : symBinom v n t = 0 := by
  rw [symBinom_eq, qFactInv_of_neg v (by omega : (n : ℤ) - t < 0), mul_zero]

/-- The Gaussian binomial coefficient `[n, 0]` is `1`. -/
theorem symBinom_zero_right (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (n : ℕ) : symBinom v n 0 = 1 := by
  rw [symBinom_eq, Nat.cast_zero, sub_zero]
  have h := qFact_mul_qFactInv v hv one_ne_zero (N := (n : ℤ)) (by positivity)
  rw [pow_one] at h
  simp [qFactInv_of_nonneg v le_rfl, qFact_zero, h]

/-- The Gaussian binomial coefficient does not vanish up to the diagonal. -/
theorem symBinom_ne_zero (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) {n t : ℕ} (h : t ≤ n) :
    symBinom v n t ≠ 0 := by
  rw [symBinom_eq, qFactInv_of_nonneg v (by positivity), qFactInv_of_nonneg v (by omega)]
  have hne : ∀ {N : ℤ}, 0 ≤ N → qFact v N ≠ 0 := fun hN => by
    simpa using qFact_ne_zero v hv one_ne_zero hN
  exact mul_ne_zero (mul_ne_zero (hne (by positivity)) (inv_ne_zero (hne (by positivity))))
    (inv_ne_zero (hne (by omega)))

/-- `[n - t] [n, t] = [t + 1] [n, t + 1]`. -/
theorem qInt_sub_mul_symBinom (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (n t : ℕ) :
    symBinom v n t * qInt v ((n - t : ℕ) : ℤ) = qInt v ((t : ℤ) + 1) * symBinom v n (t + 1) := by
  rcases lt_or_ge t n with h | h
  · have hne : ∀ {N : ℤ}, 0 ≤ N → qFact v N ≠ 0 := fun hN => by
      simpa using qFact_ne_zero v hv one_ne_zero hN
    have e1 : (n : ℤ) - t = ((n : ℤ) - (t + 1 : ℕ)) + 1 := by push_cast; ring
    rw [symBinom_eq, symBinom_eq, Nat.cast_sub h.le, qInt_eq_brc_div, qInt_eq_brc_div, e1,
      qFactInv_of_nonneg v (by positivity), qFactInv_of_nonneg v (by omega),
      qFactInv_of_nonneg v (by positivity), qFactInv_of_nonneg v (by omega),
      qFact_succ v (by omega), Nat.cast_succ, qFact_succ v (by positivity)]
    have := qInt_ne_zero_of_zpow hv (m := (t : ℤ) + 1) (by omega)
    have := qInt_ne_zero_of_zpow hv (m := ((n : ℤ) - (t + 1 : ℕ)) + 1) (by omega)
    rw [qInt_eq_brc_div, div_ne_zero_iff] at *
    push_cast at *
    obtain ⟨h1, h2⟩ := ‹brc v ((t : ℤ) + 1) ≠ 0 ∧ _›
    obtain ⟨h3, -⟩ := ‹brc v ((n : ℤ) - ((t : ℤ) + 1) + 1) ≠ 0 ∧ _›
    field_simp
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, qInt_zero, mul_zero, symBinom_eq_zero (by omega),
      mul_zero]

/-- `[n] [n - 1, t] = [t + 1] [n, t + 1]`. -/
theorem qInt_mul_symBinom_pred (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (n t : ℕ) :
    qInt v n * symBinom v (n - 1) t = qInt v ((t : ℤ) + 1) * symBinom v n (t + 1) := by
  rcases n with - | n
  · rw [Nat.cast_zero, qInt_zero, zero_mul, symBinom_eq_zero t.succ_pos, mul_zero]
  · have hne : ∀ {N : ℤ}, 0 ≤ N → qFact v N ≠ 0 := fun hN => by
      simpa using qFact_ne_zero v hv one_ne_zero hN
    have h1 : qFactInv v ((t : ℤ)) =
        brc v ((t : ℤ) + 1) * qFactInv v ((t : ℤ) + 1) := by
      rw [qFactInv_of_nonneg v (by positivity), qFactInv_of_nonneg v (by positivity),
        qFact_succ v (by positivity)]
      have := brc_ne_zero v hv one_ne_zero (n := (t : ℤ) + 1) (by omega)
      rw [pow_one] at this
      field_simp
    rw [Nat.add_sub_cancel, symBinom_eq, symBinom_eq, Nat.cast_succ, Nat.cast_succ,
      qFact_succ v (Int.natCast_nonneg n), qInt_eq_brc_div, qInt_eq_brc_div, h1,
      add_sub_add_right_eq_sub]
    ring

/-- Move `s` boxes from the colour `i` to the colour `i + 1`. -/
def moveMono (i s : ℕ) (a : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  (a - Finsupp.single i s) + Finsupp.single (i + 1) s

/-- Move `s` boxes from the colour `i + 1` to the colour `i`. -/
def unmoveMono (i s : ℕ) (a : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  (a - Finsupp.single (i + 1) s) + Finsupp.single i s

/-- The entries of `moveMono`. -/
theorem moveMono_apply (i s : ℕ) (a : ℕ →₀ ℕ) (c : ℕ) :
    moveMono i s a c =
      if c = i then a c - s else if c = i + 1 then a c + s else a c := by
  by_cases h : c = i
  · subst h
    simp [moveMono]
  · by_cases h' : c = i + 1
    · subst h'
      simp [moveMono]
    · simp [moveMono, Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne h', h, h']

/-- The entries of `unmoveMono`. -/
theorem unmoveMono_apply (i s : ℕ) (a : ℕ →₀ ℕ) (c : ℕ) :
    unmoveMono i s a c =
      if c = i then a c + s else if c = i + 1 then a c - s else a c := by
  by_cases h : c = i
  · subst h
    simp [unmoveMono]
  · by_cases h' : c = i + 1
    · subst h'
      simp [unmoveMono]
    · simp [unmoveMono, Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne h', h, h']

/-- The entries of `lowerMono`. -/
theorem lowerMono_apply (i : ℕ) (a : ℕ →₀ ℕ) (c : ℕ) :
    lowerMono i a c =
      if c = i then a c - 1 else if c = i + 1 then a c + 1 else a c :=
  moveMono_apply i 1 a c

/-- The entries of `raiseMono`. -/
theorem raiseMono_apply (i : ℕ) (a : ℕ →₀ ℕ) (c : ℕ) :
    raiseMono i a c =
      if c = i then a c + 1 else if c = i + 1 then a c - 1 else a c :=
  unmoveMono_apply i 1 a c

/-- Moving no box changes nothing. -/
theorem moveMono_zero (i : ℕ) (a : ℕ →₀ ℕ) : moveMono i 0 a = a := by
  simp [moveMono]

/-- Lowering after moving. -/
theorem lowerMono_moveMono {i s : ℕ} {a : ℕ →₀ ℕ} (h : s < a i) :
    lowerMono i (moveMono i s a) = moveMono i (s + 1) a := by
  ext c
  simp only [lowerMono_apply, moveMono_apply]
  split_ifs <;> subst_vars <;> omega

/-- Moving after lowering. -/
theorem moveMono_lowerMono {i s : ℕ} {a : ℕ →₀ ℕ} (h : s < a i) :
    moveMono i s (lowerMono i a) = moveMono i (s + 1) a := by
  ext c
  simp only [lowerMono_apply, moveMono_apply]
  split_ifs <;> subst_vars <;> omega

/-- Raising undoes the last box moved. -/
theorem raiseMono_moveMono_succ {i s : ℕ} {a : ℕ →₀ ℕ} (h : s < a i) :
    raiseMono i (moveMono i (s + 1) a) = moveMono i s a := by
  ext c
  simp only [raiseMono_apply, moveMono_apply]
  split_ifs <;> subst_vars <;> omega

/-- The divided powers of the generator `F_i` on pairs of monomials. -/
def divLower (v : Kˣ) (i : ℕ) : ℕ →
    (((ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) →ₗ[K] ((ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K))
  | 0 => LinearMap.id
  | t + 1 => (qInt v ((t : ℤ) + 1))⁻¹ • lowerPair v i ∘ₗ divLower v i t

/-- `F F^(t) = [t + 1] F^(t + 1)`. -/
theorem lowerPair_divLower (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (i t : ℕ)
    (S : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) :
    lowerPair v i (divLower v i t S) = qInt v ((t : ℤ) + 1) • divLower v i (t + 1) S := by
  rw [divLower, LinearMap.smul_apply, smul_smul,
    mul_inv_cancel₀ (qInt_ne_zero_of_zpow hv (by omega)), one_smul, LinearMap.comp_apply]

/-- The generator on a basis pair. -/
theorem lowerPair_single (v : Kˣ) (i : ℕ) (p q : ℕ →₀ ℕ) (c : K) :
    lowerPair v i (Finsupp.single (p, q) c) =
      (c * qInt v (p i) * ((v ^ (-rootDegree i q) : Kˣ) : K)) •
          Finsupp.single (lowerMono i p, q) (1 : K) +
        (c * qInt v (q i)) • Finsupp.single (p, lowerMono i q) (1 : K) := by
  simp [lowerPair, Finsupp.linearCombination_single, mul_assoc]

section Rules

variable {M : Type*} [AddCommGroup M] [Module K M]

/-- The rule for lowering a moved monomial with its binomial weight. -/
theorem symBinom_lowerMono_moveMono (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (i s : ℕ) (a : ℕ →₀ ℕ)
    (f : (ℕ →₀ ℕ) → M) :
    (symBinom v (a i) s * qInt v (moveMono i s a i)) • f (lowerMono i (moveMono i s a)) =
      (qInt v ((s : ℤ) + 1) * symBinom v (a i) (s + 1)) • f (moveMono i (s + 1) a) := by
  rw [moveMono_apply, if_pos rfl, qInt_sub_mul_symBinom hv]
  rcases lt_or_ge s (a i) with h | h
  · rw [lowerMono_moveMono h]
  · rw [symBinom_eq_zero (by omega : a i < s + 1), mul_zero, zero_smul, zero_smul]

/-- The rule for moving a lowered monomial with its binomial weight. -/
theorem symBinom_moveMono_lowerMono (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (i s : ℕ) (a : ℕ →₀ ℕ)
    (f : (ℕ →₀ ℕ) → M) :
    (qInt v (a i) * symBinom v (lowerMono i a i) s) • f (moveMono i s (lowerMono i a)) =
      (qInt v ((s : ℤ) + 1) * symBinom v (a i) (s + 1)) • f (moveMono i (s + 1) a) := by
  rw [lowerMono_apply, if_pos rfl, qInt_mul_symBinom_pred hv]
  rcases lt_or_ge s (a i) with h | h
  · rw [moveMono_lowerMono h]
  · rw [symBinom_eq_zero (by omega : a i < s + 1), mul_zero, zero_smul, zero_smul]

/-- A sum of `[r + 1 - s] A s + [s] B s` up to `r + 1` as two sums up to `r`. -/
theorem sum_qInt_split (r : ℕ) (A B : ℕ → M) :
    ∑ s ∈ range (r + 2), (qInt v ((r : ℤ) + 1 - s) • A s + qInt v (s : ℤ) • B s) =
      ∑ s ∈ range (r + 1), qInt v ((r : ℤ) + 1 - s) • A s +
        ∑ s ∈ range (r + 1), qInt v ((s : ℤ) + 1) • B (s + 1) := by
  rw [sum_add_distrib, sum_range_succ, sum_range_succ' (fun s => qInt v (s : ℤ) • B s)]
  simp [qInt_zero]

end Rules

/-- **The divided powers of the generator on a basis pair.** -/
theorem divLower_single (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (i : ℕ) (p q : ℕ →₀ ℕ) (t : ℕ) :
    divLower v i t (Finsupp.single (p, q) 1) =
      ∑ j ∈ range (t + 1), (((v ^ ((j : ℤ) * ((t : ℤ) - j - rootDegree i q)) : Kˣ) : K) *
        symBinom v (p i) j * symBinom v (q i) (t - j)) •
          Finsupp.single (moveMono i j p, moveMono i (t - j) q) (1 : K) := by
  induction t with
  | zero => simp [divLower, symBinom_zero_right hv, moveMono_zero]
  | succ t ih =>
    refine smul_right_injective _ (qInt_ne_zero_of_zpow hv (m := (t : ℤ) + 1) (by omega)) ?_
    dsimp only
    rw [← lowerPair_divLower hv, ih, map_sum, smul_sum]
    -- the summand of the right-hand side, split by the addition rule
    set D := rootDegree i q with hD
    let X : ℕ → ((ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) := fun j =>
      (symBinom v (p i) j * symBinom v (q i) (t + 1 - j)) •
        Finsupp.single (moveMono i j p, moveMono i (t + 1 - j) q) (1 : K)
    let A : ℕ → ((ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) := fun j =>
      ((v ^ ((j : ℤ) * ((t : ℤ) - j - D)) : Kˣ) : K) • X j
    let B : ℕ → ((ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) := fun j =>
      ((v ^ ((j : ℤ) * ((t : ℤ) + 1 - j - D) + ((t : ℤ) + 1 - j)) : Kˣ) : K) • X j
    have hsplit : ∀ j ∈ range (t + 1 + 1), qInt v ((t : ℤ) + 1) •
        ((((v ^ ((j : ℤ) * (((t + 1 : ℕ) : ℤ) - j - D)) : Kˣ) : K) *
          symBinom v (p i) j * symBinom v (q i) (t + 1 - j)) •
            Finsupp.single (moveMono i j p, moveMono i (t + 1 - j) q) (1 : K)) =
        qInt v ((t : ℤ) + 1 - j) • A j + qInt v (j : ℤ) • B j := by
      intro j _
      simp only [A, B, X, smul_smul, ← add_smul]
      congr 1
      have e1 : ((t + 1 : ℕ) : ℤ) - j - D = (t : ℤ) + 1 - j - D := by push_cast; ring
      have e2 : (j : ℤ) * ((t : ℤ) - j - D) = (j : ℤ) * ((t : ℤ) + 1 - j - D) + -(j : ℤ) := by ring
      rw [show qInt v ((t : ℤ) + 1) = qInt v ((j : ℤ) + ((t : ℤ) + 1 - j)) by ring_nf, qInt_add,
        e1, e2, zpow_add, zpow_add, Units.val_mul, Units.val_mul]
      ring
    rw [sum_congr rfl hsplit, sum_qInt_split, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [map_smul, lowerPair_single, smul_add, smul_smul, smul_smul, add_comm]
    congr 1
    · -- the box moved on the second factor
      have h := symBinom_lowerMono_moveMono (K := K) hv i (t - j) q
        fun y => Finsupp.single (moveMono i j p, y) (1 : K)
      rw [show t - j + 1 = t + 1 - j by omega] at h
      simp only [A, X, smul_smul]
      rw [show qInt v ((t : ℤ) + 1 - j) = qInt v (((t - j : ℕ) : ℤ) + 1) by
        rw [Nat.cast_sub (by omega)]; ring_nf]
      calc _ = (((v ^ ((j : ℤ) * ((t : ℤ) - j - D)) : Kˣ) : K) * symBinom v (p i) j) •
            ((symBinom v (q i) (t - j) * qInt v (moveMono i (t - j) q i)) •
              Finsupp.single (moveMono i j p, lowerMono i (moveMono i (t - j) q)) (1 : K)) := by
            rw [smul_smul]; congr 1; ring
        _ = _ := by rw [h, smul_smul]; congr 1; ring
    · -- the box moved on the first factor
      have h := symBinom_lowerMono_moveMono (K := K) hv i j p
        fun y => Finsupp.single (y, moveMono i (t - j) q) (1 : K)
      simp only [B, X, smul_smul, show t + 1 - (j + 1) = t - j by omega]
      rcases lt_or_ge (q i) (t - j) with hq | hq
      · simp [symBinom_eq_zero hq]
      have hdeg : rootDegree i (moveMono i (t - j) q) = D - 2 * ((t : ℤ) - j) := by
        rw [hD, rootDegree, rootDegree, moveMono_apply, moveMono_apply, if_pos rfl,
          if_neg (by omega), if_pos rfl, Nat.cast_sub hq]
        push_cast [Nat.cast_sub (show j ≤ t by omega)]
        ring
      calc _ = (((v ^ ((j : ℤ) * ((t : ℤ) - j - D)) : Kˣ) : K) *
            ((v ^ (-(D - 2 * ((t : ℤ) - j))) : Kˣ) : K) * symBinom v (q i) (t - j)) •
            ((symBinom v (p i) j * qInt v (moveMono i j p i)) •
              Finsupp.single (lowerMono i (moveMono i j p), moveMono i (t - j) q) (1 : K)) := by
            rw [smul_smul, hdeg]; congr 1; ring
        _ = _ := by
            rw [h, smul_smul, ← Units.val_mul, ← zpow_add]
            congr 1
            rw [show ((j : ℤ) * ((t : ℤ) - j - D) + -(D - 2 * ((t : ℤ) - j))) =
                ((j + 1 : ℕ) : ℤ) * ((t : ℤ) + 1 - ((j + 1 : ℕ) : ℤ) - D) +
                  ((t : ℤ) + 1 - ((j + 1 : ℕ) : ℤ)) by push_cast; ring]
            ring

/-- **The entries of the divided powers of the generator.** -/
theorem divLower_apply (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (i t : ℕ)
    (S : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) (p' q' : ℕ →₀ ℕ) :
    divLower v i t S (p', q') = ∑ j ∈ range (t + 1),
      if j ≤ p' (i + 1) ∧ t - j ≤ q' (i + 1) then
        ((v ^ ((j : ℤ) * ((t : ℤ) - j - rootDegree i (unmoveMono i (t - j) q'))) : Kˣ) : K) *
          symBinom v (unmoveMono i j p' i) j * symBinom v (unmoveMono i (t - j) q' i) (t - j) *
            S (unmoveMono i j p', unmoveMono i (t - j) q')
      else 0 := by
  classical
  induction S using Finsupp.induction_linear with
  | zero => simp
  | add S S' hS hS' =>
    rw [map_add, Finsupp.add_apply, hS, hS', ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [Finsupp.add_apply, mul_add]
    · rw [add_zero]
  | single pq c =>
    obtain ⟨p, q⟩ := pq
    rw [show Finsupp.single (p, q) c = c • Finsupp.single (p, q) (1 : K) by simp, map_smul,
      divLower_single hv, Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [Finsupp.smul_apply, Finsupp.single_apply, Prod.ext_iff, smul_eq_mul]
    by_cases hb : j ≤ p i ∧ t - j ≤ q i
    · have key : ∀ (s : ℕ) (y y' : ℕ →₀ ℕ), s ≤ y i →
          (moveMono i s y = y' ↔ s ≤ y' (i + 1) ∧ y = unmoveMono i s y') := by
        intro s y y' hs
        constructor
        · rintro rfl
          refine ⟨?_, ?_⟩
          · rw [moveMono_apply, if_neg (by omega), if_pos rfl]
            omega
          · ext c
            simp only [unmoveMono_apply, moveMono_apply]
            split_ifs <;> subst_vars <;> omega
        · rintro ⟨h1, rfl⟩
          ext c
          simp only [unmoveMono_apply, moveMono_apply]
          split_ifs <;> subst_vars <;> omega
      simp only [key j p p' hb.1, key (t - j) q q' hb.2]
      by_cases h : (j ≤ p' (i + 1) ∧ p = unmoveMono i j p') ∧
          t - j ≤ q' (i + 1) ∧ q = unmoveMono i (t - j) q'
      · rw [if_pos h, if_pos ⟨h.1.1, h.2.1⟩, if_pos ⟨h.1.2, h.2.2⟩, ← h.1.2, ← h.2.2]
        ring
      · rw [if_neg h, mul_zero, mul_zero]
        split_ifs with h1 h2
        · exact absurd ⟨⟨h1.1, h2.1⟩, h1.2, h2.2⟩ h
        · rw [mul_zero, mul_zero]
        · rfl
    · have hz : symBinom v (p i) j * symBinom v (q i) (t - j) = 0 := by
        rcases not_and_or.1 hb with h | h
        · rw [symBinom_eq_zero (not_le.1 h), zero_mul]
        · rw [symBinom_eq_zero (not_le.1 h), mul_zero]
      rw [mul_assoc _ (symBinom v (p i) j), hz, mul_zero, zero_mul, mul_zero]
      split_ifs with h0 h1
      · rw [← h1.1, ← h1.2, mul_assoc _ (symBinom v (p i) j), hz, mul_zero, zero_mul]
      · rw [mul_zero, mul_zero]
      · rfl

/-- The last step of a monomial with boxes at `i + 1` and none above is `i`. -/
theorem lastStep_eq {i : ℕ} {b : ℕ →₀ ℕ} (h : b (i + 1) ≠ 0) (h' : ∀ c, i + 1 < c → b c = 0) :
    lastStep b = i := by
  have h1 : b.support.sup id = i + 1 := by
    refine le_antisymm (Finset.sup_le fun c hc => ?_)
      (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h))
    by_contra hlt
    exact Finsupp.mem_support_iff.1 hc (h' c (not_le.1 hlt))
  rw [lastStep, h1, Nat.add_sub_cancel]

/-- One step of the recursion of the braiding along the last colour. -/
theorem symBraid_moveMono_succ {i r : ℕ} {b : ℕ →₀ ℕ} (hb : ∀ c, i < c → b c = 0) (hr : r < b i)
    (a : ℕ →₀ ℕ) :
    symBraid v a (moveMono i (r + 1) b) = (qInt v ((b i - r : ℕ) : ℤ))⁻¹ •
      (lowerPair v i (symBraid v a (moveMono i r b)) -
        (((v ^ (-((b i : ℤ) - 2 * r)) : Kˣ) : K) * qInt v (a i)) •
          symBraid v (lowerMono i a) (moveMono i r b)) := by
  have h1 : moveMono i (r + 1) b (i + 1) = r + 1 := by
    rw [moveMono_apply, if_neg (by omega), if_pos rfl, hb (i + 1) (by omega), zero_add]
  have hlast : lastStep (moveMono i (r + 1) b) = i := lastStep_eq (by omega) fun c hc => by
    rw [moveMono_apply, if_neg (by omega), if_neg (by omega), hb c (by omega)]
  have h2 : moveMono i r b i = b i - r := by rw [moveMono_apply, if_pos rfl]
  have h3 : rootDegree i (moveMono i r b) = (b i : ℤ) - 2 * r := by
    rw [rootDegree, h2, moveMono_apply, if_neg (by omega), if_pos rfl, hb (i + 1) (by omega),
      Nat.cast_sub hr.le]
    push_cast
    ring
  rw [symBraid, if_neg fun hsub => by
    have := hsub (Finsupp.mem_support_iff.2 (by omega : moveMono i (r + 1) b (i + 1) ≠ 0))
    simp at this]
  simp only [hlast, raiseMono_moveMono_succ hr, h2, h3]

/-- One step of the recursion of the inverse braiding along the last colour. -/
theorem symBraidInv_moveMono_succ {i r : ℕ} {b : ℕ →₀ ℕ} (hb : ∀ c, i < c → b c = 0)
    (hr : r < b i) (a : ℕ →₀ ℕ) :
    symBraidInv v (moveMono i (r + 1) b) a =
      ((qInt v ((b i - r : ℕ) : ℤ))⁻¹ * ((v ^ rootDegree i a : Kˣ) : K)) •
        (lowerPair v i (symBraidInv v (moveMono i r b) a) -
          qInt v (a i) • symBraidInv v (moveMono i r b) (lowerMono i a)) := by
  have h1 : moveMono i (r + 1) b (i + 1) = r + 1 := by
    rw [moveMono_apply, if_neg (by omega), if_pos rfl, hb (i + 1) (by omega), zero_add]
  have hlast : lastStep (moveMono i (r + 1) b) = i := lastStep_eq (by omega) fun c hc => by
    rw [moveMono_apply, if_neg (by omega), if_neg (by omega), hb c (by omega)]
  have h2 : moveMono i r b i = b i - r := by rw [moveMono_apply, if_pos rfl]
  rw [symBraidInv, if_neg fun hsub => by
    have := hsub (Finsupp.mem_support_iff.2 (by omega : moveMono i (r + 1) b (i + 1) ≠ 0))
    simp at this]
  simp only [hlast, raiseMono_moveMono_succ hr, h2]

/-- **The braiding along its last colour.** -/
theorem symBraid_expansion (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) {i : ℕ} {b : ℕ →₀ ℕ}
    (hb : ∀ c, i < c → b c = 0) {r : ℕ} (hr : r ≤ b i) (a : ℕ →₀ ℕ) :
    symBinom v (b i) r • symBraid v a (moveMono i r b) = ∑ s ∈ range (r + 1),
      ((-1) ^ s * ((v ^ ((s : ℤ) * ((r : ℤ) - 1 - b i)) : Kˣ) : K) * symBinom v (a i) s) •
        divLower v i (r - s) (symBraid v (moveMono i s a) b) := by
  induction r generalizing a with
  | zero => simp [divLower, symBinom_zero_right hv, moveMono_zero]
  | succ r ih =>
    have hr' : r < b i := by omega
    refine smul_right_injective _ (qInt_ne_zero_of_zpow hv (m := (r : ℤ) + 1) (by omega)) ?_
    dsimp only
    rw [smul_smul, ← qInt_sub_mul_symBinom hv, symBraid_moveMono_succ hb hr', smul_smul,
      mul_assoc, mul_inv_cancel₀ (qInt_ne_zero_of_zpow hv (by omega)), mul_one, smul_sub,
      ← map_smul, smul_comm (symBinom v (b i) r), ih (by omega), ih (by omega) (lowerMono i a)]
    simp only [smul_sum, map_sum]
    set m := (b i : ℤ) with hm
    let X : ℕ → ((ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) := fun s =>
      ((-1) ^ s * symBinom v (a i) s) • divLower v i (r + 1 - s) (symBraid v (moveMono i s a) b)
    let A : ℕ → ((ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) := fun s =>
      ((v ^ ((s : ℤ) * ((r : ℤ) - 1 - m)) : Kˣ) : K) • X s
    let B : ℕ → ((ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) := fun s =>
      ((v ^ ((s : ℤ) * ((r : ℤ) - m) + ((r : ℤ) + 1 - s)) : Kˣ) : K) • X s
    have hsplit : ∀ s ∈ range (r + 1 + 1), qInt v ((r : ℤ) + 1) •
        (((-1) ^ s * ((v ^ ((s : ℤ) * (((r + 1 : ℕ) : ℤ) - 1 - m)) : Kˣ) : K) *
          symBinom v (a i) s) • divLower v i (r + 1 - s) (symBraid v (moveMono i s a) b)) =
        qInt v ((r : ℤ) + 1 - s) • A s + qInt v (s : ℤ) • B s := by
      intro s _
      simp only [A, B, X, smul_smul, ← add_smul]
      congr 1
      have e1 : ((r + 1 : ℕ) : ℤ) - 1 - m = (r : ℤ) - m := by push_cast; ring
      have e2 : (s : ℤ) * ((r : ℤ) - 1 - m) = (s : ℤ) * ((r : ℤ) - m) + -(s : ℤ) := by ring
      rw [show qInt v ((r : ℤ) + 1) = qInt v ((s : ℤ) + ((r : ℤ) + 1 - s)) by ring_nf, qInt_add,
        e1, e2, zpow_add, zpow_add, Units.val_mul, Units.val_mul]
      ring
    rw [sum_congr rfl hsplit, sum_qInt_split, sub_eq_add_neg, ← sum_neg_distrib]
    refine congrArg₂ (· + ·) (sum_congr rfl fun s hs => ?_) (sum_congr rfl fun s hs => ?_)
    · rw [mem_range] at hs
      rw [map_smul, lowerPair_divLower hv, smul_smul]
      simp only [A, X, smul_smul, show r - s + 1 = r + 1 - s by omega]
      congr 1
      rw [show ((r - s : ℕ) : ℤ) + 1 = (r : ℤ) + 1 - s by omega]
      ring
    · rw [mem_range] at hs
      have h := symBinom_moveMono_lowerMono (K := K) hv i s a
        fun y => divLower v i (r - s) (symBraid v y b)
      simp only [B, X, smul_smul, show r + 1 - (s + 1) = r - s by omega, ← neg_smul]
      calc _ = (-((v ^ (-(m - 2 * r)) : Kˣ) : K) * ((-1) ^ s *
            ((v ^ ((s : ℤ) * ((r : ℤ) - 1 - m)) : Kˣ) : K))) •
            ((qInt v (a i) * symBinom v (lowerMono i a i) s) •
              divLower v i (r - s) (symBraid v (moveMono i s (lowerMono i a)) b)) := by
            rw [smul_smul]; congr 1; ring
        _ = _ := by
            rw [h, smul_smul]
            congr 1
            rw [show ((s + 1 : ℕ) : ℤ) * ((r : ℤ) - m) + ((r : ℤ) + 1 - ((s + 1 : ℕ) : ℤ)) =
                -(m - 2 * r) + (s : ℤ) * ((r : ℤ) - 1 - m) by push_cast; ring, zpow_add,
              Units.val_mul, pow_succ]
            ring

/-- **The inverse braiding along its last colour.** -/
theorem symBraidInv_expansion (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) {i : ℕ} {b : ℕ →₀ ℕ}
    (hb : ∀ c, i < c → b c = 0) {r : ℕ} (hr : r ≤ b i) (a : ℕ →₀ ℕ) :
    symBinom v (b i) r • symBraidInv v (moveMono i r b) a = ∑ s ∈ range (r + 1),
      ((-1) ^ s * ((v ^ ((r : ℤ) * rootDegree i a - (s : ℤ) * ((r : ℤ) - 1)) : Kˣ) : K) *
        symBinom v (a i) s) • divLower v i (r - s) (symBraidInv v b (moveMono i s a)) := by
  induction r generalizing a with
  | zero => simp [divLower, symBinom_zero_right hv, moveMono_zero]
  | succ r ih =>
    have hr' : r < b i := by omega
    refine smul_right_injective _ (qInt_ne_zero_of_zpow hv (m := (r : ℤ) + 1) (by omega)) ?_
    dsimp only
    rw [smul_smul, ← qInt_sub_mul_symBinom hv, symBraidInv_moveMono_succ hb hr', smul_smul,
      ← mul_assoc, mul_assoc (symBinom v (b i) r),
      mul_inv_cancel₀ (qInt_ne_zero_of_zpow hv (by omega)), mul_one, mul_comm (symBinom v (b i) r),
      ← smul_smul, smul_sub, ← map_smul, smul_comm (symBinom v (b i) r), ih (by omega),
      ih (by omega) (lowerMono i a), smul_sub]
    simp only [smul_sum, map_sum]
    set D := rootDegree i a with hD
    let X : ℕ → ((ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) := fun s =>
      ((-1) ^ s * symBinom v (a i) s) • divLower v i (r + 1 - s) (symBraidInv v b (moveMono i s a))
    let A : ℕ → ((ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) := fun s =>
      ((v ^ (((r : ℤ) + 1) * D - (s : ℤ) * r + s) : Kˣ) : K) • X s
    let B : ℕ → ((ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) := fun s =>
      ((v ^ (((r : ℤ) + 1) * D - (s : ℤ) * r + -((r : ℤ) + 1 - s)) : Kˣ) : K) • X s
    have hsplit : ∀ s ∈ range (r + 1 + 1), qInt v ((r : ℤ) + 1) •
        (((-1) ^ s * ((v ^ (((r + 1 : ℕ) : ℤ) * D - (s : ℤ) * (((r + 1 : ℕ) : ℤ) - 1)) : Kˣ) : K) *
          symBinom v (a i) s) • divLower v i (r + 1 - s) (symBraidInv v b (moveMono i s a))) =
        qInt v ((r : ℤ) + 1 - s) • A s + qInt v (s : ℤ) • B s := by
      intro s _
      simp only [A, B, X, smul_smul, ← add_smul]
      congr 1
      have e1 : ((r + 1 : ℕ) : ℤ) * D - (s : ℤ) * (((r + 1 : ℕ) : ℤ) - 1) =
          ((r : ℤ) + 1) * D - (s : ℤ) * r := by push_cast; ring
      rw [show qInt v ((r : ℤ) + 1) = qInt v (((r : ℤ) + 1 - s) + s) by ring_nf, qInt_add, e1,
        zpow_add, zpow_add, Units.val_mul, Units.val_mul]
      ring
    rw [sum_congr rfl hsplit, sum_qInt_split, sub_eq_add_neg, ← sum_neg_distrib]
    refine congrArg₂ (· + ·) (sum_congr rfl fun s hs => ?_) (sum_congr rfl fun s hs => ?_)
    · rw [mem_range] at hs
      rw [map_smul, lowerPair_divLower hv, smul_smul, smul_smul]
      simp only [A, X, smul_smul, show r - s + 1 = r + 1 - s by omega]
      congr 1
      rw [show ((r - s : ℕ) : ℤ) + 1 = (r : ℤ) + 1 - s by omega,
        show ((r : ℤ) + 1) * D - (s : ℤ) * r + s =
          D + ((r : ℤ) * D - (s : ℤ) * ((r : ℤ) - 1)) by ring, zpow_add, Units.val_mul]
      ring
    · rw [mem_range] at hs
      have h := symBinom_moveMono_lowerMono (K := K) hv i s a
        fun y => divLower v i (r - s) (symBraidInv v b y)
      simp only [B, X, smul_smul, show r + 1 - (s + 1) = r - s by omega, ← neg_smul]
      rcases Nat.eq_zero_or_pos (a i) with ha | ha
      · rw [ha, Nat.cast_zero, qInt_zero, symBinom_eq_zero s.succ_pos]
        simp
      have hdeg : rootDegree i (lowerMono i a) = D - 2 := by
        rw [hD, rootDegree, rootDegree, lowerMono_apply, lowerMono_apply, if_pos rfl,
          if_neg (by omega), if_pos rfl]
        push_cast [Nat.cast_sub (show 1 ≤ a i by omega)]
        ring
      calc _ = (-((v ^ D : Kˣ) : K) * ((-1) ^ s *
            ((v ^ ((r : ℤ) * (D - 2) - (s : ℤ) * ((r : ℤ) - 1)) : Kˣ) : K))) •
            ((qInt v (a i) * symBinom v (lowerMono i a i) s) •
              divLower v i (r - s) (symBraidInv v b (moveMono i s (lowerMono i a)))) := by
            rw [smul_smul, hdeg]; congr 1; ring
        _ = _ := by
            rw [h, smul_smul]
            congr 1
            rw [show ((r : ℤ) + 1) * D - ((s + 1 : ℕ) : ℤ) * r +
                -((r : ℤ) + 1 - ((s + 1 : ℕ) : ℤ)) =
                D + ((r : ℤ) * (D - 2) - (s : ℤ) * ((r : ℤ) - 1)) by push_cast; ring, zpow_add,
              Units.val_mul, pow_succ]
            ring

/-- The generator moves the pairs of content `c` to those of content `lowerMono i c`. -/
theorem lowerPair_mem_supported (i : ℕ) (c : ℕ →₀ ℕ) {S : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K}
    (hS : S ∈ Finsupp.supported K K {p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) | p.1 + p.2 = c}) :
    lowerPair v i S ∈
      Finsupp.supported K K {p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) | p.1 + p.2 = lowerMono i c} := by
  rw [← Finsupp.sum_single S, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hp' : p.1 + p.2 = c := hS hp
  rw [lowerPair_single]
  refine Submodule.add_mem _ ?_ ?_
  · rcases Nat.eq_zero_or_pos (p.1 i) with h | h
    · simp [h, qInt_zero]
    · refine Submodule.smul_mem _ _ (Finsupp.single_mem_supported K _ ?_)
      show lowerMono i p.1 + p.2 = lowerMono i c
      rw [← hp']
      ext e
      simp only [lowerMono_apply, Finsupp.add_apply]
      split_ifs <;> subst_vars <;> omega
  · rcases Nat.eq_zero_or_pos (p.2 i) with h | h
    · simp [h, qInt_zero]
    · refine Submodule.smul_mem _ _ (Finsupp.single_mem_supported K _ ?_)
      show p.1 + lowerMono i p.2 = lowerMono i c
      rw [← hp']
      ext e
      simp only [lowerMono_apply, Finsupp.add_apply]
      split_ifs <;> subst_vars <;> omega

/-- **The braiding preserves the content.** -/
theorem symBraid_content (a b : ℕ →₀ ℕ) :
    symBraid v a b ∈
      Finsupp.supported K K {p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) | p.1 + p.2 = a + b} := by
  induction h : pathWeight b using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    rw [symBraid]
    split_ifs with hb
    · exact Finsupp.single_mem_supported K _ (add_comm b a)
    · have hne := apply_lastStep_succ_ne_zero hb
      set i := lastStep b with hi
      have hlt : pathWeight (raiseMono i b) < n := h ▸ pathWeight_raiseMono_lt hne
      have hcon : lowerMono i (a + raiseMono i b) = a + b := by
        ext e
        simp only [lowerMono_apply, raiseMono_apply, Finsupp.add_apply]
        split_ifs <;> subst_vars <;> omega
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
      · rw [← hcon]
        exact lowerPair_mem_supported i _ (ih _ hlt a _ rfl)
      · rcases Nat.eq_zero_or_pos (a i) with ha | ha
        · simp [ha, qInt_zero]
        · refine Submodule.smul_mem _ _ ?_
          have hcon' : lowerMono i a + raiseMono i b = a + b := by
            ext e
            simp only [lowerMono_apply, raiseMono_apply, Finsupp.add_apply]
            split_ifs <;> subst_vars <;> omega
          rw [← hcon']
          exact ih _ hlt _ _ rfl

/-- **The inverse braiding preserves the content.** -/
theorem symBraidInv_content (b a : ℕ →₀ ℕ) :
    symBraidInv v b a ∈
      Finsupp.supported K K {p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) | p.1 + p.2 = b + a} := by
  induction h : pathWeight b using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    rw [symBraidInv]
    split_ifs with hb
    · exact Finsupp.single_mem_supported K _ (add_comm a b)
    · have hne := apply_lastStep_succ_ne_zero hb
      set i := lastStep b with hi
      have hlt : pathWeight (raiseMono i b) < n := h ▸ pathWeight_raiseMono_lt hne
      have hcon : lowerMono i (raiseMono i b + a) = b + a := by
        ext e
        simp only [lowerMono_apply, raiseMono_apply, Finsupp.add_apply]
        split_ifs <;> subst_vars <;> omega
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
      · rw [← hcon]
        exact lowerPair_mem_supported i _ (ih _ hlt _ a rfl)
      · rcases Nat.eq_zero_or_pos (a i) with ha | ha
        · simp [ha, qInt_zero]
        · refine Submodule.smul_mem _ _ ?_
          have hcon' : raiseMono i b + lowerMono i a = b + a := by
            ext e
            simp only [lowerMono_apply, raiseMono_apply, Finsupp.add_apply]
            split_ifs <;> subst_vars <;> omega
          rw [← hcon']
          exact ih _ hlt _ _ rfl

end Homfly.SymColour

end
