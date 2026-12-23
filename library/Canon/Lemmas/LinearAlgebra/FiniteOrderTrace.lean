/-
A complex endomorphism of finite order whose trace is the dimension is the identity.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Trace

/-!
# Finite order and maximal trace

* `Module.End.eq_one_of_pow_eq_one_of_trace_eq_finrank`: a complex endomorphism `T` with
  `T ^ N = 1`, `N > 0`, and `tr T = dim` is the identity.
* `Module.End.mul_eq_self_of_pow_eq_one_of_trace_mul_eq`: relative to a commuting idempotent.
* `Module.End.exists_trace_eq_natCast_of_isIdempotentElem`: idempotents have natural trace.
-/

namespace Module.End

open Polynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- A complex endomorphism of finite order with trace the dimension is the identity. -/
theorem eq_one_of_pow_eq_one_of_trace_eq_finrank {T : Module.End ℂ V} {N : ℕ} (hN : 0 < N)
    (hT : T ^ N = 1) (ht : LinearMap.trace ℂ V T = (finrank ℂ V : ℂ)) : T = 1 := by
  have hsplit : T.charpoly.Splits := IsAlgClosed.splits _
  have hcard : T.charpoly.roots.card = finrank ℂ V := by
    rw [splits_iff_card_roots.mp hsplit, LinearMap.charpoly_natDegree]
  have hnorm : ∀ μ ∈ T.charpoly.roots, ‖μ‖ = 1 := by
    intro μ hμ
    have hroot : T.charpoly.IsRoot μ := (mem_roots'.mp hμ).2
    obtain ⟨v, hv⟩ := ((hasEigenvalue_iff_isRoot_charpoly T μ).mpr hroot).exists_hasEigenvector
    have h1 : (T ^ N) v = μ ^ N • v := hv.pow_apply N
    rw [hT, one_apply] at h1
    have h2 : μ ^ N = 1 := smul_left_injective ℂ hv.2 (by simpa using h1.symm)
    exact Complex.norm_eq_one_of_pow_eq_one h2 hN.ne'
  have hre : (T.charpoly.roots.map fun μ : ℂ => 1 - μ.re).sum = 0 := by
    have h0 := congrArg Complex.re ((trace_eq_sum_roots_charpoly_of_splits hsplit).symm.trans ht)
    rw [← Complex.coe_reAddGroupHom, map_multiset_sum, Complex.coe_reAddGroupHom,
      Complex.natCast_re, ← hcard] at h0
    simp only [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul,
      mul_one]
    rw [← h0]
    simp
  have hone : ∀ μ ∈ T.charpoly.roots, μ = 1 := by
    intro μ hμ
    have h0 : ∀ x ∈ T.charpoly.roots.map fun μ : ℂ => 1 - μ.re, 0 ≤ x := by
      intro x hx
      obtain ⟨ν, hν, rfl⟩ := Multiset.mem_map.mp hx
      linarith [(Complex.re_le_norm ν).trans_eq (hnorm ν hν)]
    have hμre : μ.re = 1 := by
      linarith [Multiset.all_zero_of_le_zero_le_of_sum_eq_zero h0 hre
        (1 - μ.re) (Multiset.mem_map_of_mem _ hμ)]
    have hμim : μ.im = 0 := by
      have := congrArg (· ^ 2) (hnorm μ hμ)
      simp only [Complex.sq_norm, Complex.normSq_apply, hμre, one_pow] at this
      exact mul_self_eq_zero.mp (by linarith)
    exact Complex.ext hμre hμim
  have hchar : T.charpoly = (X - C 1) ^ finrank ℂ V := by
    conv_lhs => rw [hsplit.eq_prod_roots_of_monic T.charpoly_monic]
    rw [Multiset.map_congr rfl fun μ hμ => congrArg (fun a => X - C a) (hone μ hμ),
      Multiset.map_const',
      Multiset.prod_replicate, hcard]
  rcases Nat.eq_zero_or_pos (finrank ℂ V) with h0 | hpos
  · have := finrank_zero_iff.mp h0
    exact Subsingleton.elim _ _
  have hsq : Squarefree (minpoly ℂ T) := by
    refine Squarefree.squarefree_of_dvd (minpoly.dvd ℂ T (p := X ^ N - C (1 : ℂ)) ?_)
      (separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr hN.ne') one_ne_zero).squarefree
    simp [hT]
  have hdvd : minpoly ℂ T ∣ (X - C 1) :=
    (hsq.dvd_pow_iff_dvd hpos.ne').mp (hchar ▸ LinearMap.minpoly_dvd_charpoly T)
  obtain ⟨q, hq⟩ := hdvd
  have h := congrArg (aeval T) hq
  simpa [map_mul, minpoly.aeval, sub_eq_zero] using h

/-- If `X` has finite order, commutes with an idempotent `E`, and `tr (X E) = tr E`, then
`X E = E`. -/
theorem mul_eq_self_of_pow_eq_one_of_trace_mul_eq {X E : Module.End ℂ V} {N : ℕ} (hN : 0 < N)
    (hX : X ^ N = 1) (hE : IsIdempotentElem E) (hc : Commute X E)
    (ht : LinearMap.trace ℂ V (X * E) = LinearMap.trace ℂ V E) : X * E = E := by
  have hp : ∀ m : ℕ, (X * E + (1 - E)) ^ m = X ^ m * E + (1 - E) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : X ^ m * E * (X * E) = X ^ (m + 1) * E := by
        rw [mul_assoc, ← mul_assoc E, ← hc.eq, mul_assoc X, hE.eq, ← mul_assoc, ← pow_succ]
      have h2 : X ^ m * E * (1 - E) = 0 := by
        rw [mul_assoc, hE.mul_one_sub_self, mul_zero]
      have h3 : (1 - E) * (X * E) = 0 := by
        rw [hc.eq, ← mul_assoc, hE.one_sub_mul_self, zero_mul]
      rw [pow_succ, ih, mul_add, add_mul, add_mul, h1, h2, h3, hE.one_sub.eq]
      simp
  have h1 : X * E + (1 - E) = 1 := eq_one_of_pow_eq_one_of_trace_eq_finrank hN
    (by rw [hp N, hX]; simp)
    (by rw [map_add, map_sub, ht, LinearMap.trace_one]; ring)
  exact add_right_cancel (b := 1 - E) (by rw [h1, add_sub_cancel])

/-- An idempotent endomorphism has natural trace, which is `0` only for the zero map. -/
theorem exists_trace_eq_natCast_of_isIdempotentElem {E : Module.End ℂ V}
    (hE : IsIdempotentElem E) : ∃ t : ℕ, LinearMap.trace ℂ V E = t ∧ (E ≠ 0 → t ≠ 0) :=
  ⟨_, (LinearMap.IsIdempotentElem.isProj_range E hE).trace, fun hne h0 => hne <|
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0)⟩

end Module.End
