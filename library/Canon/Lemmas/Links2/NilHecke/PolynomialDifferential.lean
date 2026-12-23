import Canon.Lemmas.NilHecke.AugmentationHomotopy
import Canon.Lemmas.NilHecke.DotSquare
import Canon.Published2.NilHecke.PolynomialDifferential

/-!
# The differentials of the polynomial modules in characteristic `p`

The `p`-th iterate of the differential of `P_n(α)` is zero when the `α_i` lie in the prime field.
-/

namespace Published2.NilHecke

open MvPolynomial

variable {k : Type*} [CommRing k] {n : ℕ}

theorem squareDerivation_X {σ : Type*} (i : σ) : squareDerivation k σ (X i) = X i ^ 2 :=
  mkDerivation_X k _ i

theorem twistedDifferential_mul (α : Fin n → k) (f g : MvPolynomial (Fin n) k) :
    twistedDifferential α (f * g) =
      squareDerivation k (Fin n) f * g + f * twistedDifferential α g := by
  simp only [twistedDifferential, LinearMap.add_apply, Derivation.coeFn_coe, Derivation.leibniz,
    smul_eq_mul, LinearMap.mul_apply']
  ring

theorem twistedDifferential_one (α : Fin n → k) :
    twistedDifferential α 1 = ∑ i, α i • X i := by
  simp [twistedDifferential]

/-- The `p`-th iterate is linear over the polynomials. -/
theorem twistedDifferential_pow_char_apply (p : ℕ) [Fact p.Prime] [CharP k p] (α : Fin n → k)
    (f : MvPolynomial (Fin n) k) :
    (twistedDifferential α ^ p) f = f * (twistedDifferential α ^ p) 1 := by
  have : CharP (Module.End k (MvPolynomial (Fin n) k)) p :=
    charP_of_injective_algebraMap (R := k) (fun r s h => by
      simpa [Algebra.smul_def] using LinearMap.congr_fun h (1 : MvPolynomial (Fin n) k)) p
  have h (i : Fin n) : Commute (twistedDifferential α ^ p) (LinearMap.mulLeft k (X i)) :=
    commute_pow_char_of_sq p <| LinearMap.ext fun P => by
      simp [twistedDifferential_mul, squareDerivation_X, pow_two, mul_assoc]
  induction f using MvPolynomial.induction_on with
  | C r => rw [← mul_one (C r), ← smul_eq_C_mul, map_smul, smul_mul_assoc, one_mul]
  | add f g hf hg => rw [map_add, hf, hg, add_mul]
  | mul_X f i hf =>
    have := LinearMap.congr_fun (h i).eq f
    rw [Module.End.mul_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
      LinearMap.mulLeft_apply, hf] at this
    rw [mul_comm f, this, mul_assoc]

/-- In characteristic `p` the `p`-th iterate of the differential of `P_n(α)` is zero for `α` in the
prime field. -/
theorem twistedDifferential_pow_char (p : ℕ) [Fact p.Prime] [CharP k p] (a : Fin n → ℕ) :
    twistedDifferential (fun i => (a i : k)) ^ p = 0 := by
  set e := twistedDifferential fun i => (a i : k) with he
  have h0 : (twistedDifferential (0 : Fin n → k) ^ p) 1 = 0 := by
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
    rw [hq, pow_succ, Module.End.mul_apply, twistedDifferential_one]
    simp
  let M : MvPolynomial (Fin n) k := monomial (Finsupp.equivFunOnFinite.symm a) 1
  have hM : squareDerivation k (Fin n) M = M * ∑ i, (a i : k) • X i := by
    rw [derivation_monomial_of_sq squareDerivation_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [monomial_add_single, pow_one, mul_smul_comm, Nat.cast_smul_eq_nsmul]
    rfl
  have hconj (m : ℕ) : M * (e ^ m) 1 = (twistedDifferential (0 : Fin n → k) ^ m) M := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih,
        twistedDifferential_mul, hM, ← mul_one ((e ^ m) 1), he, twistedDifferential_mul,
        twistedDifferential_mul, twistedDifferential_one, twistedDifferential_one]
      simp
      ring
  have h1 : (e ^ p) 1 = 0 := by
    have h := hconj p
    rw [twistedDifferential_pow_char_apply p 0 M, h0, mul_zero] at h
    exact (isRegular_one.monomial (m := Finsupp.equivFunOnFinite.symm a)).left
      |>.mul_left_eq_zero_iff.1 h
  refine LinearMap.ext fun f => ?_
  rw [he, twistedDifferential_pow_char_apply, ← he, h1, mul_zero, LinearMap.zero_apply]

end Published2.NilHecke
