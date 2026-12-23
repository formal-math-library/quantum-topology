import Canon.Lemmas.Homfly.SymmetricColoured.ColourDimension
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# Quantum integers in the invariants coloured by symmetric powers

The proofs on invariants coloured by symmetric powers work with the quotient
`[m] = (v ^ m - v ^ (-m)) / (v - v⁻¹)` in a field and with the bracket
`(a v ^ c - a⁻¹ v ^ (-c)) / (v - v⁻¹)` of a second parameter `a`. This file proves that the first is
the official quantum integer whenever `v` is not its own inverse, and that the second interpolates
the official quantum integers: it is `[N + c]` at `a = v ^ N`, and it is the only Laurent polynomial
in `a` with these values.
-/

namespace Published2.Links.SymColour

variable {K : Type*} [Field K] {v : Kˣ}

/-- The quantum integers of the proofs are the official ones, for every parameter other than `1` and
`-1`. -/
theorem qInt_eq_qInt (hv : (v : K) - (v : K)⁻¹ ≠ 0) (m : ℤ) :
    Homfly.SymColour.qInt v m = QuantumGroup.qInt v m := by
  rw [QuantumGroup.qInt_eq_div v hv, Homfly.SymColour.qInt]
  push_cast
  rfl

/-- The bracket with two parameters of the proofs is the official quantum integer of `N + c` when
the second parameter is the power `v ^ N`, for every `v` other than `1` and `-1`. -/
theorem shiftedQInt_zpow_eq_qInt (hv : (v : K) - (v : K)⁻¹ ≠ 0) (N c : ℤ) :
    Homfly.SymColour.shiftedQInt v (v ^ N) c = QuantumGroup.qInt v (N + c) := by
  rw [Homfly.SymColour.shiftedQInt_zpow, qInt_eq_qInt hv]

/-- The Laurent polynomial in the second parameter whose values are the brackets of the proofs. -/
theorem eval_shiftedQInt (a : Kˣ) (c : ℤ) :
    LaurentPolynomial.eval₂ (RingHom.id K) a
        (LaurentPolynomial.C ((v : K) ^ c / ((v : K) - (v : K)⁻¹)) * LaurentPolynomial.T 1 -
          LaurentPolynomial.C ((v : K) ^ (-c) / ((v : K) - (v : K)⁻¹)) * LaurentPolynomial.T (-1)) =
      Homfly.SymColour.shiftedQInt v a c := by
  simp only [map_sub, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
    Homfly.SymColour.shiftedQInt, RingHom.id_apply]
  push_cast
  rw [zpow_one, zpow_neg_one]
  ring

/-- Two Laurent polynomials over a field that agree at all powers of an element of infinite order
with natural exponents are equal. -/
theorem laurentPolynomial_ext_of_eval (hv : ¬ IsOfFinOrder v) {P Q : LaurentPolynomial K}
    (h : ∀ N : ℕ, P.eval₂ (RingHom.id K) (v ^ N) = Q.eval₂ (RingHom.id K) (v ^ N)) : P = Q := by
  obtain ⟨m, f, hf⟩ := (P - Q).exists_T_pow
  have hroot (N : ℕ) : f.IsRoot (((v ^ N : Kˣ) : K)) := by
    have e := congrArg (LaurentPolynomial.eval₂ (RingHom.id K) (v ^ N)) hf
    rw [LaurentPolynomial.eval₂_toLaurent, map_mul, map_sub, h, sub_self, zero_mul,
      Polynomial.eval₂_id] at e
    exact e
  have hf0 : f = 0 := Polynomial.eq_zero_of_infinite_isRoot f
    (Set.infinite_of_injective_forall_mem (f := fun N : ℕ => ((v ^ N : Kˣ) : K))
      (fun a b hab => injective_pow_iff_not_isOfFinOrder.2 hv (Units.ext hab)) hroot)
  rw [hf0, map_zero] at hf
  exact sub_eq_zero.1 (((LaurentPolynomial.isUnit_T (m : ℤ)).mul_left_eq_zero).1 hf.symm)

/-- The bracket with two parameters of the proofs is the only Laurent polynomial in the second
parameter `a` that has the official quantum integer of `N + c` as its value at `a = v ^ N` for every
natural number `N`; here `v` is not a root of unity. -/
theorem eval_eq_shiftedQInt (hv : ¬ IsOfFinOrder v) {c : ℤ} {P : LaurentPolynomial K}
    (hP : ∀ N : ℕ, P.eval₂ (RingHom.id K) (v ^ N) = QuantumGroup.qInt v (N + c)) (a : Kˣ) :
    P.eval₂ (RingHom.id K) a = Homfly.SymColour.shiftedQInt v a c := by
  have hv' : (v : K) - (v : K)⁻¹ ≠ 0 := by
    simpa using Homfly.SymColour.sub_inv_ne_zero hv
  rw [← eval_shiftedQInt]
  congr 1
  refine laurentPolynomial_ext_of_eval hv fun N => ?_
  rw [hP, eval_shiftedQInt, ← zpow_natCast, shiftedQInt_zpow_eq_qInt hv']

end Published2.Links.SymColour
