import Canon.Lemmas.Complexity.PolyTime.NatDiv
import Canon.Lemmas.Complexity.PolyTime.NatSub
import Canon.Lemmas.Complexity.PolyTime.Pi
import Canon.Lemmas.Complexity.PolyTime.Raw

/-!
# Integer combinations of the powers of a root of unity, in polynomial time

Let `s` be a unit of a commutative ring with `s ^ M = 1` and let `δ = -s - s⁻¹` have the square
`δ ^ 2 = q`, a natural number. Then an integer times `s ^ a * δ ^ E` is an integer combination of
the powers `s ^ j`, `j < M`, with explicit coefficients (`JonesCounting.sum_rootCoeff`): the
number `q ^ (E / 2)` at the place `a % M` if `E` is even, and at the places `(a + 1) % M` and
`(a + M - 1) % M` with the opposite sign if `E` is odd. The coefficients are computed in
polynomial time when the integer and `a` are, and `E` is computed in unary
(`JonesCounting.exists_polyTime_rootCoeff`).
-/

namespace JonesCounting

open Complexity

/-- The coefficient at `s ^ j` of `(m - m') * s ^ a * δ ^ E`, counted with its sign as a natural
number: the positive part, when `m` is the positive and `m'` the negative part of the
integer. Here `s ^ M = 1`, `δ = -s - s⁻¹` and `δ ^ 2 = q`. -/
def rootCoeff (M q m m' a E j : ℕ) : ℕ :=
  if E % 2 = 0 then (if j = a % M then m * q ^ (E / 2) else 0)
  else m' * q ^ (E / 2) *
    ((if j = (a + 1) % M then 1 else 0) + if j = (a + (M - 1)) % M then 1 else 0)

section Value

variable {K : Type*} [CommRing K] (s : Kˣ) {M : ℕ}

/-- A combination of the powers of `s` below `M` with one coefficient, at the place `k % M`. -/
theorem sum_ite_eq_mod_zsmul_pow (hM : 0 < M) (hs : (s : K) ^ M = 1) (k : ℕ) (z : ℤ) :
    ∑ j : Fin M, (if (j : ℕ) = k % M then z else 0) • (s : K) ^ (j : ℕ) = z • (s : K) ^ k := by
  rw [Finset.sum_eq_single (⟨k % M, Nat.mod_lt _ hM⟩ : Fin M)]
  · rw [if_pos rfl]
    congr 1
    conv_rhs => rw [← Nat.mod_add_div k M, pow_add, pow_mul, hs, one_pow, mul_one]
  · intro j _ hj
    rw [if_neg fun h => hj (Fin.ext h), zero_zsmul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The coefficients of `(m - m') * s ^ a * δ ^ E`.** -/
theorem sum_rootCoeff (hM : 0 < M) (hs : (s : K) ^ M = 1) (q : ℕ)
    (hq : (q : K) = (-(s : K) - ((s⁻¹ : Kˣ) : K)) ^ 2) (m m' a E : ℕ) :
    ∑ j : Fin M, ((rootCoeff M q m m' a E j : ℤ) - (rootCoeff M q m' m a E j : ℤ)) •
        (s : K) ^ (j : ℕ) =
      (((m : ℤ) - (m' : ℤ) : ℤ) : K) * (s : K) ^ a * (-(s : K) - ((s⁻¹ : Kˣ) : K)) ^ E := by
  have hinv : ((s⁻¹ : Kˣ) : K) = (s : K) ^ (M - 1) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [← pow_succ', Nat.sub_add_cancel hM, hs]
  rcases Nat.mod_two_eq_zero_or_one E with hE | hE
  · have e₁ : ∀ j : Fin M, ((rootCoeff M q m m' a E j : ℤ) - (rootCoeff M q m' m a E j : ℤ)) =
        if (j : ℕ) = a % M then ((m : ℤ) - m') * (q : ℤ) ^ (E / 2) else 0 := by
      intro j
      unfold rootCoeff
      rw [if_pos hE, if_pos hE]
      split_ifs
      · push_cast
        ring
      · simp
    simp_rw [e₁]
    rw [sum_ite_eq_mod_zsmul_pow s hM hs]
    conv_rhs => rw [← Nat.mod_add_div E 2, hE, zero_add, pow_mul, ← hq]
    rw [zsmul_eq_mul]
    push_cast
    ring
  · have e₁ : ∀ j : Fin M, ((rootCoeff M q m m' a E j : ℤ) - (rootCoeff M q m' m a E j : ℤ)) =
        (if (j : ℕ) = (a + 1) % M then -(((m : ℤ) - m') * (q : ℤ) ^ (E / 2)) else 0) +
          if (j : ℕ) = (a + (M - 1)) % M then -(((m : ℤ) - m') * (q : ℤ) ^ (E / 2)) else 0 := by
      intro j
      unfold rootCoeff
      have hE' : ¬E % 2 = 0 := by omega
      rw [if_neg hE', if_neg hE']
      split_ifs <;> push_cast <;> ring
    simp_rw [e₁, add_zsmul]
    rw [Finset.sum_add_distrib, sum_ite_eq_mod_zsmul_pow s hM hs,
      sum_ite_eq_mod_zsmul_pow s hM hs]
    conv_rhs => rw [← Nat.mod_add_div E 2, hE, pow_add, pow_one, pow_mul, ← hq, hinv]
    simp only [zsmul_eq_mul]
    push_cast
    ring

end Value

/-- **Integer combinations of the powers of a root of unity in polynomial time.** Let `s` be a
unit of a commutative ring with `s ^ M = 1`, `M > 0`, and `(-s - s⁻¹) ^ 2 = q`. If the natural
numbers `mp`, `mq`, `a` are computed in polynomial time and `E` is computed in unary in
polynomial time, then `(mp - mq) * s ^ a * (-s - s⁻¹) ^ E` is a combination of the powers of `s`
below `M` whose coefficients are differences of two natural numbers computed in polynomial
time. -/
theorem exists_polyTime_rootCoeff {K : Type*} [CommRing K] (s : Kˣ) {M : ℕ} (hM : 0 < M)
    (hs : (s : K) ^ M = 1) (q : ℕ) (hq : (q : K) = (-(s : K) - ((s⁻¹ : Kˣ) : K)) ^ 2)
    {γ : Type} [PCode γ] {mp mq a E : γ → ℕ} (hmp : PolyTime mp) (hmq : PolyTime mq)
    (ha : PolyTime a) (hE : PolyTime fun c => List.replicate (E c) ()) :
    ∃ P Q : γ → Fin M → ℕ, PolyTime P ∧ PolyTime Q ∧ ∀ c,
      (((mp c : ℤ) - (mq c : ℤ) : ℤ) : K) * (s : K) ^ a c *
          (-(s : K) - ((s⁻¹ : Kˣ) : K)) ^ E c =
        ∑ j : Fin M, ((P c j : ℤ) - (Q c j : ℤ)) • (s : K) ^ (j : ℕ) := by
  have hE' : PolyTime E := PolyTime.of_unary hE
  have hhalf : PolyTime fun c => List.replicate (E c / 2) () :=
    (polyTime_unary_half.comp hE).congr fun c => by simp
  have hpow : PolyTime fun c => q ^ (E c / 2) := PolyTime.natPow (polyTime_const q) hhalf
  have key : ∀ {m m' : γ → ℕ}, PolyTime m → PolyTime m' →
      PolyTime fun c (j : Fin M) => rootCoeff M q (m c) (m' c) (a c) (E c) j := by
    intro m m' hm hm'
    refine PolyTime.pi fun j => ?_
    unfold rootCoeff
    fun_prop
  exact ⟨_, _, key hmp hmq, key hmq hmp, fun c => (sum_rootCoeff s hM hs q hq _ _ _ _).symm⟩

end JonesCounting
