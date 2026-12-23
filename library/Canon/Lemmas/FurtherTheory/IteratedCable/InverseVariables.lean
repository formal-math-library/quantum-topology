/-
The inverses of the variables of a field of rational functions.
-/
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Inverse variables

The inverses of the variables of a field of rational functions are again algebraically
independent, so the fields `ℚ(r, v)` and `ℚ(σ, σ̄, w)` can be read in inverted parameters.

## Main results

* `FurtherTheory.IteratedCable.injective_aeval_inv`: the independence.
* `FurtherTheory.IteratedCable.exists_ringHom_inv`: `ℚ(r, v)` maps to itself by `r ↦ r⁻¹`,
  `v ↦ v⁻¹`, followed by any homomorphism.
-/

noncomputable section

namespace FurtherTheory.IteratedCable

open MvPolynomial

variable {ι : Type*} [Fintype ι] {k : Type*} [CommRing k] [IsDomain k] {L : Type*} [Field L]
  [Algebra k L] [Algebra (MvPolynomial ι k) L] [IsScalarTower k (MvPolynomial ι k) L]
  [IsFractionRing (MvPolynomial ι k) L]

/-- No polynomial vanishes at the inverses of the variables. -/
theorem injective_aeval_inv :
    Function.Injective (aeval (R := k) fun i : ι => (algebraMap (MvPolynomial ι k) L (X i))⁻¹) := by
  classical
  set a : ι → L := fun i => algebraMap (MvPolynomial ι k) L (X i)
  have ha : ∀ i, a i ≠ 0 := fun i =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero i)
  refine (injective_iff_map_eq_zero _).2 fun P hP => ?_
  -- the reversed exponents of a polynomial of total degree `N`
  set N := P.totalDegree
  let rev : (ι →₀ ℕ) → (ι →₀ ℕ) := fun e => Finsupp.equivFunOnFinite.symm fun i => N - e i
  have hle : ∀ e ∈ P.support, ∀ i, e i ≤ N := fun e he i => by
    refine le_trans ?_ (le_totalDegree he)
    rcases eq_or_ne (e i) 0 with h | h
    · omega
    · exact Finset.single_le_sum (f := fun j => e j) (fun j _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.2 h)
  have hinj : Set.InjOn rev P.support := fun e he e' he' h => by
    refine Finsupp.ext fun i => ?_
    have hi := DFunLike.congr_fun h i
    simp only [rev, Finsupp.equivFunOnFinite_symm_apply_apply] at hi
    have := hle e he i
    have := hle e' he' i
    omega
  have key : algebraMap (MvPolynomial ι k) L
      (∑ e ∈ P.support, monomial (rev e) (P.coeff e)) = 0 := by
    have h := congrArg (fun y => (∏ i, a i ^ N) * y) hP
    simp only [mul_zero] at h
    rw [← h, aeval_def, eval₂_eq', map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [monomial_eq, map_mul, Finsupp.prod_fintype _ _ fun i => pow_zero _, map_prod,
      mul_left_comm, ← Finset.prod_mul_distrib,
      show algebraMap (MvPolynomial ι k) L (C (P.coeff e)) = algebraMap k L (P.coeff e) from
        (IsScalarTower.algebraMap_apply k (MvPolynomial ι k) L _).symm]
    refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
    show algebraMap (MvPolynomial ι k) L (X i ^ rev e i) = a i ^ N * (a i)⁻¹ ^ e i
    rw [map_pow, inv_pow, ← pow_sub₀ _ (ha i) (hle e he i)]
    simp [rev, a]
  have hsum := (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial ι k) L)).1 key
  refine MvPolynomial.ext _ _ fun e => ?_
  by_cases he : e ∈ P.support
  · have h := congrArg (coeff (rev e)) hsum
    rw [coeff_sum, Finset.sum_eq_single e (fun e' he' hne => ?_) (fun h => (h he).elim),
      coeff_monomial, if_pos rfl] at h
    · exact h
    · rw [coeff_monomial, if_neg fun e'' => hne (hinj he' he e'')]
  · rw [notMem_support_iff.1 he, coeff_zero]

/-- A homomorphism of `ℚ(r, v)` followed by the inversion of both variables. -/
theorem exists_ringHom_inv {K : Type*} [Field K]
    (f : FractionRing (MvPolynomial (Fin 2) ℚ) →+* K) :
    ∃ f' : FractionRing (MvPolynomial (Fin 2) ℚ) →+* K, ∀ i : Fin 2,
      f' (algebraMap (MvPolynomial (Fin 2) ℚ) _ (X i)) =
        (f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (X i)))⁻¹ := by
  have hg : Function.Injective (aeval (R := ℚ) fun i : Fin 2 =>
      (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ)) (X i))⁻¹) :=
    injective_aeval_inv
  refine ⟨f.comp (IsFractionRing.lift (g := (aeval (R := ℚ) fun i : Fin 2 =>
      (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
        (X i))⁻¹).toRingHom) hg), fun i => ?_⟩
  rw [RingHom.comp_apply, IsFractionRing.lift_algebraMap]
  show f (aeval _ (X i)) = _
  rw [aeval_X, map_inv₀]

end FurtherTheory.IteratedCable

end
