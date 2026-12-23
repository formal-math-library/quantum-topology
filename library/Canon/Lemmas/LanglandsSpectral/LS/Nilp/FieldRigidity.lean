import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Endomorphisms of a field that extend to its rational functions

An endomorphism of a field of characteristic zero with an extension to the rational functions in
one variable that commutes with all their endomorphisms over the field is the identity.

## Main results

* `LanglandsSpectral.eq_const_of_shift_eq`: rational functions of period one are constant.
* `LanglandsSpectral.apply_eq_self_of_commutes_ratFunc`
-/

noncomputable section

open Polynomial

namespace LanglandsSpectral

variable {K : Type*} [Field K]

/-- The translation `X ↦ X + a` of rational functions. -/
def shiftRatFunc (a : K) : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.mapAlgHom (algEquivAevalXAddC a).toAlgHom
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (algEquivAevalXAddC a).injective)

/-- The translation moves the variable. -/
theorem shiftRatFunc_X (a : K) : shiftRatFunc a RatFunc.X = RatFunc.X + RatFunc.C a := by
  rw [shiftRatFunc, RatFunc.coe_mapAlgHom_eq_coe_map, ← RatFunc.algebraMap_X,
    ← div_one (algebraMap K[X] (RatFunc K) X), ← map_one (algebraMap K[X] (RatFunc K)),
    RatFunc.map_apply_div]
  simp [algEquivAevalXAddC, algEquivOfCompEqX]

variable [CharZero K]

/-- **Rational functions of period one are constant.** -/
theorem eq_const_of_shift_eq {q : RatFunc K} (h : shiftRatFunc 1 q = q) :
    ∃ c, q = RatFunc.C c := by
  let f := q.num
  let g := q.denom
  have hg : g ≠ 0 := q.denom_ne_zero
  have hne : (algEquivAevalXAddC (1 : K)) g ≠ 0 :=
    (map_ne_zero_iff _ (algEquivAevalXAddC (1 : K)).injective).2 hg
  have h' : (algEquivAevalXAddC (1 : K)) f * g = f * (algEquivAevalXAddC (1 : K)) g := by
    rw [shiftRatFunc, RatFunc.coe_mapAlgHom_eq_coe_map, RatFunc.map_apply] at h
    conv_rhs at h => rw [← q.num_div_denom]
    have e := (div_eq_div_iff (RatFunc.algebraMap_ne_zero hne) (RatFunc.algebraMap_ne_zero hg)).1 h
    exact RatFunc.algebraMap_injective K ((map_mul _ _ _).trans (e.trans (map_mul _ _ _).symm))
  have hev : ∀ (p : K[X]) (n : ℕ),
      ((algEquivAevalXAddC (1 : K)) p).eval (n : K) = p.eval ((n + 1 : ℕ) : K) := fun p n => by
    simp [algEquivAevalXAddC, algEquivOfCompEqX, ← comp_eq_aeval, eval_comp]
  have hfin : {n : ℕ | g.eval (n : K) = 0}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hg).preimage Nat.cast_injective.injOn
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, g.eval (n : K) ≠ 0 := by
    obtain ⟨N, hN⟩ := hfin.bddAbove
    exact ⟨N + 1, fun n hn h0 => by have := hN h0; omega⟩
  let c := f.eval (N : K) / g.eval (N : K)
  have key : ∀ n ≥ N, f.eval (n : K) = c * g.eval (n : K) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact (div_mul_cancel₀ _ (hN N le_rfl)).symm
    | succ n hn ih =>
      have e := congrArg (Polynomial.eval (n : K)) h'
      rw [eval_mul, eval_mul, hev, hev, ih, mul_right_comm] at e
      exact mul_right_cancel₀ (hN n hn) e
  have hfg : f = C c * g := by
    refine eq_of_infinite_eval_eq f (C c * g) (Set.Infinite.mono ?_
      ((Set.Ici_infinite N).image (Nat.cast_injective (R := K)).injOn))
    rintro _ ⟨n, hn, rfl⟩
    simpa using key n hn
  refine ⟨c, ?_⟩
  rw [← q.num_div_denom, show q.num = C c * q.denom from hfg, map_mul,
    mul_div_assoc, div_self (RatFunc.algebraMap_ne_zero hg), mul_one, RatFunc.algebraMap_C]

/-- **An endomorphism with an extension commuting with the endomorphisms over the field is the
identity.** -/
theorem apply_eq_self_of_commutes_ratFunc (θ : K →+* K) (θ' : RatFunc K →+* RatFunc K)
    (hθ : ∀ a, θ' (RatFunc.C a) = RatFunc.C (θ a))
    (hs : ∀ (s : RatFunc K →ₐ[K] RatFunc K) z, θ' (s z) = s (θ' z)) (a : K) : θ a = a := by
  have hC : ∀ (s : RatFunc K →ₐ[K] RatFunc K) b, s (RatFunc.C b) = RatFunc.C b := fun s b => by
    rw [← RatFunc.algebraMap_eq_C, AlgHom.commutes]
  have hX : ∀ b, shiftRatFunc b (θ' RatFunc.X) = θ' RatFunc.X + RatFunc.C (θ b) := fun b => by
    rw [← hs, shiftRatFunc_X, map_add, hθ]
  obtain ⟨c, hc⟩ := eq_const_of_shift_eq (q := θ' RatFunc.X - RatFunc.X) (by
    rw [map_sub, hX, shiftRatFunc_X, map_one]
    ring)
  have h := hX a
  rw [sub_eq_iff_eq_add'.1 hc, map_add, shiftRatFunc_X, hC] at h
  exact RatFunc.C_injective (add_left_cancel (a := RatFunc.X + RatFunc.C c)
    (Eq.trans h.symm (add_right_comm _ _ _)))

end LanglandsSpectral

end
