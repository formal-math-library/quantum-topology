/-
The defects of the caps of the three fibres in terms of the fibre terms.
-/
import Canon.Lemmas.Knot.SliceRibbon.PretzelLens

/-!
# The defects of the caps of a pretzel knot's fibres

A cap of a leg `L(n, b)` at the character with the value `t / n` on the generator has the defect
`(E t - E 0) / n²`, `E t = pairSum n c t` for the inverse `c` of `b`.  For a fibre of order `p`
refilled along `c + k h` the weight is `b = ± p` with the sign of `N = p k - 1`, the inverse
`± k` and the value that of the regular fibre; for a fibre refilled along the regular fibre the
weight is `- sign p` and the value that of the colour.  These defects are the fibre terms.

## Main statements

* `PretzelColour.abs_fibreTerms_le_of_capTerms`: the case of a unit on the regular fibre.
* `PretzelColour.abs_zeroFibreTerms_le_of_capTerms`: the case of zero on the regular fibre.
-/

open Finset Knot.LensDefect

namespace PretzelColour

variable {n : ℕ}

/-- The defect of a cap: the sum at a residue less that at zero, over the square of the order. -/
def capTerm (n : ℕ) (c t : ℤ) : ℚ := ((pairSum n c t - pairSum n c 0 : ℤ) : ℚ) / (n : ℚ) ^ 2

/-- The sum depends on the residues of the multiplier and of the argument. -/
theorem pairSum_congr {c c' t t' : ℤ} (hc : (n : ℤ) ∣ c - c') (ht : (n : ℤ) ∣ t - t') :
    pairSum n c t = pairSum n c' t' := by
  refine sum_congr rfl fun i _ => ?_
  congr 1
  refine sawtooth_congr ((dvd_add (hc.mul_right (t - i)) (ht.mul_left c')).trans (dvd_of_eq ?_))
  ring

/-- The sum for a multiplier is that for its inverse at the transformed residue. -/
theorem pairSum_inverse [NeZero n] {p k : ℤ} (h : (n : ℤ) ∣ p * k - 1) (t : ℤ) :
    pairSum n k t = pairSum n p (k * t) := by
  have hz : (p : ZMod n) * k = 1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
    push_cast at this
    exact sub_eq_zero.1 this
  let e : ZMod n ≃ ZMod n :=
    { toFun := fun x => (t : ZMod n) - (p : ZMod n) * x
      invFun := fun y => (k : ZMod n) * ((t : ZMod n) - y)
      left_inv := fun x => by
        linear_combination x * hz
      right_inv := fun y => by
        linear_combination -((t : ZMod n) - y) * hz }
  rw [pairSum_eq_univ, pairSum_eq_univ]
  conv_rhs => rw [← Equiv.sum_comp e.symm]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_comm]
  congr 1 <;> refine sawtooth_congr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_) <;>
    push_cast [ZMod.natCast_zmod_val] <;> simp only [e, Equiv.coe_fn_symm_mk]
  · ring
  · linear_combination ((y : ZMod n) - t) * hz

/-- The sum is even in the residue. -/
theorem pairSum_neg_right [NeZero n] (c t : ℤ) : pairSum n c (-t) = pairSum n c t := by
  rw [pairSum_eq_univ, pairSum_eq_univ, ← Equiv.sum_comp (Equiv.neg (ZMod n))]
  refine sum_congr rfl fun x _ => ?_
  rw [← neg_mul_neg, ← sawtooth_neg, ← sawtooth_neg]
  congr 1 <;> refine sawtooth_congr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_) <;>
    simp [sub_eq_add_neg, add_comm, add_left_comm]

/-- **The cap of a refilled fibre.**  With `n = |p k - 1|` and the value `-p x / d` on the
generator. -/
theorem fibreTerm_eq_neg_capTerm {p k x t : ℤ} {d : ℕ} (hd : 0 < d) (hk : (d : ℤ) ∣ p * k - 1)
    (hne : p * k - 1 ≠ 0) (hn : n = (p * k - 1).natAbs)
    (ht : (d : ℤ) * n ∣ d * t + p * x * n) :
    fibreTerm p k d x =
      -capTerm n ((p * k - 1).sign * k) t - ((p * (p * k - 1)).sign : ℚ) := by
  have : NeZero n := ⟨by rw [hn]; exact Int.natAbs_ne_zero.2 hne⟩
  obtain ⟨e, he⟩ := Int.natCast_dvd.1 hk
  rw [← hn] at he
  have hε : (p * k - 1).sign = 1 ∨ (p * k - 1).sign = -1 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inr (Int.sign_eq_neg_one_of_neg h)
    · exact Or.inl (Int.sign_eq_one_of_pos h)
  have hnd : (n : ℤ) ∣ p * k - 1 := by rw [hn]; exact Int.natAbs_dvd_self
  have hden : (n : ℤ) = d * e := by exact_mod_cast he
  have hdiv : (((n / d : ℕ) : ℤ)) = e := by rw [he, Nat.mul_div_cancel_left e hd]
  obtain ⟨u, hu⟩ : (n : ℤ) ∣ t + p * x * e := by
    obtain ⟨u, hu⟩ := ht
    refine ⟨u, mul_left_cancel₀ (show (d : ℤ) ≠ 0 by omega) ?_⟩
    linear_combination hu - p * x * hden
  have hswap : ∀ s y : ℤ, (n : ℤ) ∣ k * s + y →
      pairSum n k s = pairSum n p y := fun s y h => by
    rw [pairSum_inverse hnd, ← pairSum_neg_right p y]
    exact pairSum_congr (by simp) (h.trans (dvd_of_eq (by ring)))
  have h1 := hswap t (x * e) ((dvd_sub (dvd_mul_right (n : ℤ) (k * u)) (hnd.mul_right (x * e))).trans
    (dvd_of_eq (by linear_combination -k * hu)))
  have h0 := hswap 0 0 (by simp)
  rw [fibreTerm, capTerm, ← hn, hdiv]
  rcases hε with hs | hs <;>
    simp only [hs, one_mul, neg_mul, pairSum_neg, h1, h0] <;> push_cast <;> ring

/-- **The bound for a unit on the regular fibre.**  With the signs of `exists_refillings`. -/
theorem abs_fibreTerms_le_of_capTerms {p q r k₁ k₂ k₃ x y z t₁ t₂ t₃ : ℤ} {d n₁ n₂ n₃ : ℕ}
    (hd : 0 < d) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (h₁ : (d : ℤ) ∣ p * k₁ - 1)
    (h₂ : (d : ℤ) ∣ q * k₂ - 1) (h₃ : (d : ℤ) ∣ -r * k₃ - 1) (s₁ : 0 < p * k₁ - 1)
    (s₂ : q * k₂ - 1 < 0) (s₃ : 0 < -r * k₃ - 1) (hn₁ : n₁ = (p * k₁ - 1).natAbs)
    (hn₂ : n₂ = (q * k₂ - 1).natAbs) (hn₃ : n₃ = (-r * k₃ - 1).natAbs)
    (ht₁ : (d : ℤ) * n₁ ∣ d * t₁ + p * x * n₁) (ht₂ : (d : ℤ) * n₂ ∣ d * t₂ + q * y * n₂)
    (ht₃ : (d : ℤ) * n₃ ∣ d * t₃ + -r * z * n₃)
    (hle : |capTerm n₁ k₁ t₁ + capTerm n₂ (-k₂) t₂ + capTerm n₃ k₃ t₃| ≤ 1) :
    |fibreTerm p k₁ d x + fibreTerm q k₂ d y + fibreTerm (-r) k₃ d z - 1| ≤ 1 := by
  rw [fibreTerm_eq_neg_capTerm hd h₁ s₁.ne' hn₁ ht₁, fibreTerm_eq_neg_capTerm hd h₂ s₂.ne hn₂ ht₂,
    fibreTerm_eq_neg_capTerm hd h₃ s₃.ne' hn₃ ht₃, Int.sign_mul, Int.sign_mul, Int.sign_mul,
    Int.sign_eq_one_of_pos s₁, Int.sign_eq_neg_one_of_neg s₂, Int.sign_eq_one_of_pos s₃,
    Int.sign_eq_one_of_pos hp, Int.sign_eq_one_of_pos hq,
    Int.sign_eq_neg_one_of_neg (neg_lt_zero.2 hr)]
  simp only [one_mul, neg_mul, mul_one]
  refine le_of_eq_of_le ?_ hle
  rw [← abs_neg]
  congr 1
  push_cast
  ring

/-- The cap of a fibre refilled along the regular fibre. -/
theorem zeroFibreTerm_eq_capTerm {x t : ℤ} {d : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hdn : x % d ≠ 0 → d ∣ n) (ht : (d : ℤ) * n ∣ d * t - x * n) :
    zeroFibreTerm n d x = capTerm n 1 t + if x % d = 0 then 0 else 1 := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [zeroFibreTerm, capTerm]
  split_ifs with h
  · obtain ⟨u, hu⟩ := Int.dvd_of_emod_eq_zero h
    obtain ⟨v, hv⟩ := ht
    have ht0 : (n : ℤ) ∣ t - 0 := by
      refine ⟨v + u, mul_left_cancel₀ (show (d : ℤ) ≠ 0 by omega) ?_⟩
      linear_combination hv + (n : ℤ) * hu
    rw [pairSum_congr (c' := 1) (by simp) ht0]
    simp
  · obtain ⟨e, rfl⟩ := hdn h
    obtain ⟨v, hv⟩ := ht
    push_cast at hv
    rw [Nat.mul_div_cancel_left e hd, pairSum_congr (c := 1) (c' := 1) (t' := t) (by simp)
      ⟨-v - x / d, mul_left_cancel₀ (show (d : ℤ) ≠ 0 by omega) (by
        push_cast
        linear_combination -hv + (d : ℤ) * e * Int.emod_add_mul_ediv x d)⟩]

/-- **The bound for zero on the regular fibre.** -/
theorem abs_zeroFibreTerms_le_of_capTerms {p q r d : ℕ} {a b t₁ t₂ t₃ : ℤ} {η : ℕ} (hd : 0 < d)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (ha : a % d ≠ 0 → d ∣ p) (hb : b % d ≠ 0 → d ∣ q)
    (hc : (a + b) % d ≠ 0 → d ∣ r) (ht₁ : (d : ℤ) * p ∣ d * t₁ - a * p)
    (ht₂ : (d : ℤ) * q ∣ d * t₂ - b * q) (ht₃ : (d : ℤ) * r ∣ d * t₃ - (a + b) * r)
    (hη : η + 2 = (if a % (d : ℤ) = 0 then 0 else 1) + (if b % (d : ℤ) = 0 then 0 else 1) +
      if (a + b) % (d : ℤ) = 0 then 0 else 1)
    (hle : |capTerm r 1 t₃ - capTerm p 1 t₁ - capTerm q 1 t₂ - 1| ≤ 1 + η) :
    |zeroFibreTerm r d (a + b) - zeroFibreTerm p d a - zeroFibreTerm q d b| ≤ 2 := by
  rw [zeroFibreTerm_eq_capTerm hd hr hc ht₃, zeroFibreTerm_eq_capTerm hd hp ha ht₁,
    zeroFibreTerm_eq_capTerm hd hq hb ht₂]
  rw [abs_le] at hle ⊢
  split_ifs at hη ⊢ with h₁ h₂ h₃ h₄ h₅ h₆ h₇ <;>
    first
    | omega
    | (have hη' : η = 0 := by omega
       subst hη'
       push_cast at hle
       constructor <;> linarith)
    | (have hη' : η = 1 := by omega
       subst hη'
       push_cast at hle
       constructor <;> linarith)

end PretzelColour
