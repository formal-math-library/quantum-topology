/-
Two algebraically independent elements of a field and their powers.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Algebraically independent parameters

The monomials in two algebraically independent elements of a field are linearly independent, also
those with negative exponents, so non-zero powers stay algebraically independent, and so do roots.

## Main results

* `FurtherTheory.linearIndependent_zpow_mul_zpow`: the monomials are linearly independent.
* `FurtherTheory.algebraicIndependent_zpow`: non-zero powers are algebraically independent.
* `FurtherTheory.algebraicIndependent_of_pow`: roots are algebraically independent.
* `FurtherTheory.eq_zero_of_zpow_mul_zpow_eq_one`: no monomial but the trivial one is `1`.
* `FurtherTheory.pow_ne_one_of_algebraicIndependent`: they are neither `0` nor roots of unity.
* `FurtherTheory.algebraicIndependent_variables`: the images of the variables of `ℚ(x, y)`.
-/

open MvPolynomial

namespace FurtherTheory

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {q t : K}

/-- The monomials in algebraically independent elements are linearly independent. -/
theorem linearIndependent_zpow_mul_zpow (h : AlgebraicIndependent F ![q, t]) :
    LinearIndependent F fun p : ℤ × ℤ => q ^ p.1 * t ^ p.2 := by
  have hq : q ≠ 0 := h.ne_zero 0
  have ht : t ≠ 0 := h.ne_zero 1
  rw [linearIndependent_iff']
  intro s g hg p hp
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ p ∈ s, 0 ≤ p.1 + N ∧ 0 ≤ p.2 + N := by
    refine ⟨∑ p ∈ s, (p.1.natAbs + p.2.natAbs), fun p hp => ?_⟩
    have : p.1.natAbs + p.2.natAbs ≤ ∑ p ∈ s, (p.1.natAbs + p.2.natAbs) :=
      Finset.single_le_sum (f := fun p : ℤ × ℤ => p.1.natAbs + p.2.natAbs)
        (fun _ _ => Nat.zero_le _) hp
    omega
  set d : ℤ × ℤ → Fin 2 →₀ ℕ := fun p =>
    Finsupp.equivFunOnFinite.symm ![(p.1 + N).toNat, (p.2 + N).toNat]
  have hd : ∀ p ∈ s, ∀ p' ∈ s, d p = d p' → p = p' := fun p hp p' hp' e => by
    have h0 := DFunLike.congr_fun e 0
    have h1 := DFunLike.congr_fun e 1
    simp only [d, Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    have := hN p hp
    have := hN p' hp'
    exact Prod.ext (by omega) (by omega)
  have hP : ∑ p ∈ s, monomial (d p) (g p) = 0 := by
    refine h.eq_zero_of_aeval_eq_zero _ ?_
    have e : ∀ p ∈ s, aeval ![q, t] (monomial (d p) (g p)) =
        q ^ N * t ^ N * (g p • (q ^ p.1 * t ^ p.2)) := fun p hp => by
      obtain ⟨h1, h2⟩ := hN p hp
      rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two,
        Algebra.smul_def]
      simp only [d, Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [← zpow_natCast q (Int.toNat _), ← zpow_natCast t (Int.toNat _), Int.toNat_of_nonneg h1,
        Int.toNat_of_nonneg h2, zpow_add₀ hq, zpow_add₀ ht, zpow_natCast, zpow_natCast]
      ring
    rw [map_sum, Finset.sum_congr rfl e, ← Finset.mul_sum, hg, mul_zero]
  have hc := congrArg (coeff (d p)) hP
  rw [coeff_sum, Finset.sum_eq_single p (fun p' hp' hne => by
    rw [coeff_monomial, if_neg fun e => hne (hd p' hp' p hp e)]) (fun hn => absurd hp hn),
    coeff_monomial, if_pos rfl, coeff_zero] at hc
  exact hc

/-- Elements with linearly independent monomials are algebraically independent. -/
theorem algebraicIndependent_of_linearIndependent
    (h : LinearIndependent F fun p : ℕ × ℕ => q ^ p.1 * t ^ p.2) :
    AlgebraicIndependent F ![q, t] := by
  rw [algebraicIndependent_iff]
  intro P hP
  have hinj : Function.Injective fun d : Fin 2 →₀ ℕ => (d 0, d 1) := fun d d' e => by
    ext i
    fin_cases i
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  have h' := linearIndependent_iff'.1 (h.comp _ hinj) P.support (fun d => coeff d P) (by
    rw [aeval_def, eval₂_eq'] at hP
    refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) hP
    simp [Fin.prod_univ_two, Algebra.smul_def])
  ext d
  rw [coeff_zero]
  by_contra hd
  exact hd (h' d (mem_support_iff.2 hd))

/-- Non-zero powers of algebraically independent elements are algebraically independent. -/
theorem algebraicIndependent_zpow (h : AlgebraicIndependent F ![q, t]) {a b : ℤ} (ha : a ≠ 0)
    (hb : b ≠ 0) : AlgebraicIndependent F ![q ^ a, t ^ b] := by
  refine algebraicIndependent_of_linearIndependent ?_
  have hinj : Function.Injective fun p : ℕ × ℕ => (a * p.1, b * p.2) := fun p p' e => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext (by exact_mod_cast mul_left_cancel₀ ha e1)
      (by exact_mod_cast mul_left_cancel₀ hb e2)
  convert (linearIndependent_zpow_mul_zpow h).comp _ hinj using 2 with p
  simp [zpow_mul]

/-- Algebraically independent elements stay so if the first is inverted. -/
theorem algebraicIndependent_inv_left (h : AlgebraicIndependent F ![q, t]) :
    AlgebraicIndependent F ![q⁻¹, t] := by
  simpa using algebraicIndependent_zpow h (neg_ne_zero.2 one_ne_zero) one_ne_zero

/-- Algebraically independent elements stay so if the second is inverted. -/
theorem algebraicIndependent_inv_right (h : AlgebraicIndependent F ![q, t]) :
    AlgebraicIndependent F ![q, t⁻¹] := by
  simpa using algebraicIndependent_zpow h one_ne_zero (neg_ne_zero.2 one_ne_zero)

/-- Elements with algebraically independent powers are algebraically independent. -/
theorem algebraicIndependent_of_pow {a b : ℕ} (h : AlgebraicIndependent F ![q ^ a, t ^ b]) :
    AlgebraicIndependent F ![q, t] := by
  set S := Algebra.adjoin F {q, t}
  have hq : q ∈ S := Algebra.subset_adjoin (by simp)
  have ht : t ∈ S := Algebra.subset_adjoin (by simp)
  set x : Fin 2 → S := ![⟨q, hq⟩, ⟨t, ht⟩]
  have hx : S.val ∘ x = ![q, t] := by
    funext i
    fin_cases i <;> rfl
  have htop : Algebra.adjoin F (Set.range x) = ⊤ := by
    refine Subalgebra.map_injective (f := S.val) Subtype.val_injective ?_
    rw [AlgHom.map_adjoin, ← Set.range_comp, hx, Matrix.range_cons, Matrix.range_cons,
      Matrix.range_empty, Set.union_empty, Algebra.map_top, Subalgebra.range_val]
    rfl
  have : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range x)) S :=
    ⟨fun s => isAlgebraic_algebraMap (⟨s, htop ▸ Algebra.mem_top⟩ : Algebra.adjoin F (Set.range x))⟩
  have hS : AlgebraicIndependent F ![x 0 ^ a, x 1 ^ b] := by
    refine AlgebraicIndependent.of_comp S.val ?_
    convert h using 1
    funext i
    fin_cases i <;> rfl
  have hx' := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite F x
    hS.lift_cardinalMk_le_trdeg
  rw [← hx]
  exact hx'.1.map' Subtype.val_injective

/-- No monomial but the trivial one is `1`. -/
theorem eq_zero_of_zpow_mul_zpow_eq_one (h : AlgebraicIndependent F ![q, t]) {a b : ℤ}
    (e : q ^ a * t ^ b = 1) : a = 0 ∧ b = 0 :=
  Prod.ext_iff.1 ((linearIndependent_zpow_mul_zpow h).injective (a₁ := (a, b)) (a₂ := (0, 0))
    (by simpa using e))

/-- Algebraically independent elements are neither `0` nor roots of unity. -/
theorem pow_ne_one_of_algebraicIndependent (h : AlgebraicIndependent F ![q, t]) :
    q ≠ 0 ∧ t ≠ 0 ∧ ∀ k : ℕ, 0 < k → q ^ k ≠ 1 ∧ t ^ k ≠ 1 := by
  refine ⟨h.ne_zero 0, h.ne_zero 1, fun k hk => ⟨fun e => hk.ne' ?_, fun e => hk.ne' ?_⟩⟩
  · exact_mod_cast (eq_zero_of_zpow_mul_zpow_eq_one h (a := k) (b := 0) (by simpa)).1
  · exact_mod_cast (eq_zero_of_zpow_mul_zpow_eq_one h (a := 0) (b := k) (by simpa)).2

/-- The images of the two variables of `ℚ(x, y)` in a field are algebraically independent. -/
theorem algebraicIndependent_variables {K : Type*} [Field K] [CharZero K]
    (f : FractionRing (MvPolynomial (Fin 2) ℚ) →+* K) :
    AlgebraicIndependent ℚ ![f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0)),
      f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1))] := by
  rw [algebraicIndependent_iff_injective_aeval]
  have h : (aeval ![f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0)),
      f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1))]).toRingHom =
      f.comp (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))) :=
    MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by fin_cases i <;> simp
  have hinj : Function.Injective (f.comp
      (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ)))) :=
    f.injective.comp (IsFractionRing.injective _ _)
  rw [← h] at hinj
  exact hinj

end FurtherTheory
