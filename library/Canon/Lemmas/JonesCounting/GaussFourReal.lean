import Canon.Lemmas.Complexity.NumberField.Computable
import Canon.Lemmas.JonesCounting.GaussFourPolyTime
import Canon.Lemmas.JonesCounting.LaplacianTables

/-!
# The integer written by the code of a Gauss sum modulo four

The elimination `JonesCounting.gaussFour` writes a Gauss sum modulo `4` as a code of zero or of
`i ^ u * (1 + i) ^ e` (`JonesCounting.codeVal`). When the sum is known to be an ordinary integer
it is read off the real part of the code: since `(1 + i) ^ 2 = 2 i`, the real part is a sign
`1`, `0` or `-1` times `2 ^ ⌊e / 2⌋`, and the sign is a function of `u + ⌊e / 2⌋` modulo `4` and
of the parity of `e`. No case has to be excluded by the caller.

* `JonesCounting.codeSgn`: the sign.
* `JonesCounting.re_codeVal`: the real part of the Gaussian integer of a code.
* `JonesCounting.eq_codeSgn_mul_of_intCast_eq_codeVal`: an integer `z` with `z * 2 ^ m` written by
  the code is the sign times `2 ^ (⌊e / 2⌋ - m)`.
* `JonesCounting.fieldPolyTime_codeSgn_mul_two_pow`: that integer, as an element of a field
  with a basis over `ℚ`, is computed in polynomial time from the code.
-/

namespace JonesCounting

open Complexity

/-- The sign of the real part of the Gaussian integer written by a code: the real part of
`i ^ (u + ⌊e / 2⌋) * (1 + i) ^ (e mod 2)`, one of `1`, `0`, `-1`, for the code of
`i ^ u * (1 + i) ^ e`, and `0` for the code of zero. -/
def codeSgn (c : Bool × Fin 4 × List Unit) : ℤ :=
  if c.1 then
    (chiFour (c.2.1 + Fin.ofNat 4 (c.2.2.length / 2)) *
      (⟨1, 1⟩ : GaussianInt) ^ (c.2.2.length % 2)).re
  else 0

/-- The sign of a code is `0`, `1` or `-1`. -/
theorem codeSgn_eq (c : Bool × Fin 4 × List Unit) :
    codeSgn c = 0 ∨ codeSgn c = 1 ∨ codeSgn c = -1 := by
  obtain ⟨b, u, l⟩ := c
  unfold codeSgn
  cases b
  · exact Or.inl rfl
  · have h : ∀ (a : Fin 4) (r : Fin 2), (chiFour a * (⟨1, 1⟩ : GaussianInt) ^ (r : ℕ)).re = 0 ∨
        (chiFour a * (⟨1, 1⟩ : GaussianInt) ^ (r : ℕ)).re = 1 ∨
        (chiFour a * (⟨1, 1⟩ : GaussianInt) ^ (r : ℕ)).re = -1 := by decide
    exact h _ ⟨l.length % 2, Nat.mod_lt _ two_pos⟩

/-- **The real part of the Gaussian integer of a code** is its sign times the power of `2`
with half the exponent of `1 + i`, rounded down. -/
theorem re_codeVal (c : Bool × Fin 4 × List Unit) :
    (codeVal c).re = codeSgn c * 2 ^ (c.2.2.length / 2) := by
  obtain ⟨b, u, l⟩ := c
  unfold codeVal codeSgn
  cases b
  · simp
  · have h2 : (⟨1, 1⟩ : GaussianInt) ^ 2 = 2 * ⟨0, 1⟩ := by decide
    have h4 : (⟨0, 1⟩ : GaussianInt) ^ 4 = 1 := by decide
    have hχ : ∀ k : ℕ, chiFour (Fin.ofNat 4 k) = (⟨0, 1⟩ : GaussianInt) ^ k := by
      intro k
      unfold chiFour
      rw [Fin.val_ofNat]
      exact (pow_eq_pow_mod k h4).symm
    have hl : (⟨1, 1⟩ : GaussianInt) ^ l.length =
        ((2 ^ (l.length / 2) : ℤ) : GaussianInt) *
          (chiFour (Fin.ofNat 4 (l.length / 2)) * ⟨1, 1⟩ ^ (l.length % 2)) := by
      conv_lhs => rw [← Nat.div_add_mod l.length 2, pow_add, pow_mul, h2, mul_pow]
      rw [hχ]
      push_cast
      ring
    simp only [if_true]
    rw [hl, chiFour_add, mul_comm _ ((2 : ℤ) ^ (l.length / 2)), ← Zsqrtd.re_smul]
    congr 1
    ring

/-- **The integer written by a code.** If the Gaussian integer of a code is the ordinary
integer `z * 2 ^ m`, then `z` is the sign of the code times a power of `2`, whose exponent is
half the exponent of `1 + i`, rounded down, less `m`. -/
theorem eq_codeSgn_mul_of_intCast_eq_codeVal {z : ℤ} {m : ℕ} {c : Bool × Fin 4 × List Unit}
    (h : ((z * 2 ^ m : ℤ) : GaussianInt) = codeVal c) :
    z = codeSgn c * 2 ^ (c.2.2.length / 2 - m) := by
  have hre : z * 2 ^ m = codeSgn c * 2 ^ (c.2.2.length / 2) := by
    rw [← re_codeVal, ← h, Zsqrtd.re_intCast]
  have h2 : (2 : ℤ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  rcases codeSgn_eq c with h0 | h1
  · rw [h0, zero_mul] at hre ⊢
    exact (mul_eq_zero.1 hre).resolve_right h2
  · have hdvd : (2 : ℤ) ^ m ∣ 2 ^ (c.2.2.length / 2) := by
      rcases h1 with h1 | h1
      · rw [h1, one_mul] at hre
        exact Dvd.intro_left z hre
      · rw [h1, neg_one_mul] at hre
        exact dvd_neg.1 (Dvd.intro_left z hre)
    have hle : m ≤ c.2.2.length / 2 :=
      (Nat.pow_dvd_pow_iff_le_right (le_refl 2)).1 (by exact_mod_cast hdvd)
    refine mul_right_cancel₀ h2 ?_
    rw [hre, mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

section PolyTime

variable {α : Type} [PCode α] {d : ℕ} {K : Type*} [Field K] [Algebra ℚ K]

/-- The sign of a code computed in polynomial time, as an element of a field with a basis over
`ℚ`, is computed in polynomial time. -/
theorem fieldPolyTime_codeSgn (b : Module.Basis (Fin d) ℚ K) {f : α → Bool × Fin 4 × List Unit}
    (hf : PolyTime f) : FieldPolyTime b fun a => ((codeSgn (f a) : ℤ) : K) := by
  have hhalf : PolyTime fun a => (f a).2.2.length / 2 :=
    PolyTime.of_unary ((polyTime_unary_half.comp hf.snd.snd).congr fun a => rfl)
  have ht : PolyTime fun a => ((f a).1, (f a).2.1 + Fin.ofNat 4 ((f a).2.2.length / 2),
      Fin.ofNat 2 (f a).2.2.length) := by
    have h1 : PolyTime fun a => (f a).2.1 + Fin.ofNat 4 ((f a).2.2.length / 2) :=
      (PolyTime.of_finite fun t : Fin 4 × Fin 4 => t.1 + t.2).comp
        (hf.snd.fst.prodMk (PolyTime.finOfNat 4 hhalf))
    exact hf.fst.prodMk (h1.prodMk (PolyTime.finOfNat 2 hf.snd.snd.natLength))
  obtain ⟨L, hL⟩ : ∃ L : Bool × Fin 4 × Fin 2 → ℤ, L = fun t =>
      if t.1 then (chiFour t.2.1 * (⟨1, 1⟩ : GaussianInt) ^ (t.2.2 : ℕ)).re else 0 := ⟨_, rfl⟩
  have key : ∀ t, L t = 0 ∨ L t = 1 ∨ L t = -1 := by
    subst hL
    decide
  have hval : ∀ a, codeSgn (f a) = L ((f a).1, (f a).2.1 + Fin.ofNat 4 ((f a).2.2.length / 2),
      Fin.ofNat 2 (f a).2.2.length) := by
    subst hL
    exact fun a => rfl
  have hpos := (PolyTime.of_finite fun t => decide (L t = 1)).comp ht
  have hneg := (PolyTime.of_finite fun t => decide (L t = -1)).comp ht
  refine (FieldPolyTime.cond hpos (FieldPolyTime.const b 1) (FieldPolyTime.cond hneg
    (FieldPolyTime.const b (-1)) (FieldPolyTime.const b 0))).congr fun a => ?_
  rw [hval]
  rcases key ((f a).1, (f a).2.1 + Fin.ofNat 4 ((f a).2.2.length / 2),
    Fin.ofNat 2 (f a).2.2.length) with h | h | h <;> rw [h] <;> simp

/-- **The integer written by a code, in a field, in polynomial time.** For a code and a
number `m` computed in polynomial time, the integer `codeSgn c * 2 ^ (⌊e / 2⌋ - m)`, with `e`
the exponent of `1 + i` in the code `c`, is computed in polynomial time as an element of a
field with a basis over `ℚ`. -/
theorem fieldPolyTime_codeSgn_mul_two_pow (b : Module.Basis (Fin d) ℚ K)
    {f : α → Bool × Fin 4 × List Unit} (hf : PolyTime f) {m : α → ℕ} (hm : PolyTime m) :
    FieldPolyTime b fun a =>
      ((codeSgn (f a) * 2 ^ ((f a).2.2.length / 2 - m a) : ℤ) : K) := by
  have hhalf : PolyTime fun a => List.replicate ((f a).2.2.length / 2) () :=
    (polyTime_unary_half.comp hf.snd.snd).congr fun a => rfl
  have hexp : PolyTime fun a => List.replicate ((f a).2.2.length / 2 - m a) () :=
    PolyTime.unary_of_le ((PolyTime.of_unary hhalf).natSub hm) hhalf fun a => Nat.sub_le _ _
  refine ((fieldPolyTime_codeSgn b hf).mul ((FieldPolyTime.const b 2).pow hexp)).congr fun a => ?_
  push_cast
  rfl

end PolyTime

end JonesCounting
