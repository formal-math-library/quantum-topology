/-
Surjective graded endomorphisms of polynomial rings.
-/
import Mathlib.Data.Finset.Finsupp
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Surjective graded endomorphisms of polynomial rings in countably many variables

Let the variable `X j` have the weight `j + 1`.  If `q j` is homogeneous of weight `j + 1` and the
substitution `X j ↦ q j` is surjective, it is injective: in each degree it is a surjective
endomorphism of a finitely generated module.

## Main results

* `MvPolynomial.fg_weightedHomogeneousSubmodule_succ`: each degree is finitely generated.
* `MvPolynomial.aeval_injective_of_surjective`.
-/

namespace MvPolynomial

variable {R : Type*} [CommRing R]

/-- The exponents of one weight, `X j` having the weight `j + 1`, are finitely many. -/
theorem finite_setOf_weight_succ_eq (n : ℕ) :
    {d : ℕ →₀ ℕ | Finsupp.weight (fun j => j + 1) d = n}.Finite := by
  refine ((Finset.range n).finsupp fun _ => Finset.range (n + 1)).finite_toSet.subset fun d hd => ?_
  have h : ∀ i ∈ d.support, d i * (i + 1) ≤ n := by
    intro i hi
    rw [← hd, Finsupp.weight_apply, Finsupp.sum]
    exact le_of_eq_of_le (by simp)
      (Finset.single_le_sum (f := fun j => d j • (j + 1)) (fun j _ => Nat.zero_le _) hi)
  rw [Finset.mem_coe, Finset.mem_finsupp_iff]
  refine ⟨fun i hi => Finset.mem_range.2 ?_, fun i hi => Finset.mem_range.2 ?_⟩
  · have h1 := h i hi
    have h2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi)
    nlinarith
  · by_cases hi' : i ∈ d.support
    · have h1 := h i hi'
      nlinarith
    · rw [Finsupp.notMem_support_iff.1 hi']
      exact Nat.succ_pos n

/-- Each degree is finitely generated. -/
theorem fg_weightedHomogeneousSubmodule_succ (n : ℕ) :
    (weightedHomogeneousSubmodule R (fun j : ℕ => j + 1) n).FG := by
  classical
  refine ⟨(finite_setOf_weight_succ_eq n).toFinset.image fun d => monomial d 1,
    le_antisymm (Submodule.span_le.2 fun P hP => ?_) fun P hP => ?_⟩
  · rw [Finset.coe_image] at hP
    obtain ⟨d, hd, rfl⟩ := hP
    exact isWeightedHomogeneous_monomial _ _ _ ((finite_setOf_weight_succ_eq n).mem_toFinset.1 hd)
  · rw [P.as_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    rw [← mul_one (coeff d P), ← smul_eq_mul, ← smul_monomial]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [Finset.coe_image]
    exact ⟨d, (finite_setOf_weight_succ_eq n).mem_toFinset.2 (hP (mem_support_iff.1 hd)), rfl⟩

variable {q : ℕ → MvPolynomial ℕ R}
  (hq : ∀ j, IsWeightedHomogeneous (fun i : ℕ => i + 1) (q j) (j + 1))

include hq in
/-- The substitution keeps the degrees. -/
theorem isWeightedHomogeneous_aeval {P : MvPolynomial ℕ R} {n : ℕ}
    (hP : IsWeightedHomogeneous (fun i : ℕ => i + 1) P n) :
    IsWeightedHomogeneous (fun i : ℕ => i + 1) (aeval q P) n := by
  rw [P.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ n fun d hd => ?_
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  have h : IsWeightedHomogeneous (fun i : ℕ => i + 1) (∏ i ∈ d.support, q i ^ d i)
      (∑ i ∈ d.support, d i • (i + 1)) :=
    IsWeightedHomogeneous.prod _ _ _ fun i _ => (hq i).pow (d i)
  have e : (∑ i ∈ d.support, d i • (i + 1)) = n := by
    rw [← hP (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum]
  rw [← zero_add n, ← e]
  exact (isWeightedHomogeneous_C _ _).mul h

include hq in
/-- The substitution commutes with the projections on the degrees. -/
theorem weightedHomogeneousComponent_aeval (P : MvPolynomial ℕ R) (n : ℕ) :
    weightedHomogeneousComponent (fun i : ℕ => i + 1) n (aeval q P) =
      aeval q (weightedHomogeneousComponent (fun i : ℕ => i + 1) n P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d a =>
    have hd := isWeightedHomogeneous_monomial (fun i : ℕ => i + 1) d a rfl
    rcases eq_or_ne n (Finsupp.weight (fun i : ℕ => i + 1) d) with rfl | hne
    · rw [hd.weightedHomogeneousComponent_same,
        (isWeightedHomogeneous_aeval hq hd).weightedHomogeneousComponent_same]
    · rw [hd.weightedHomogeneousComponent_ne n hne,
        (isWeightedHomogeneous_aeval hq hd).weightedHomogeneousComponent_ne n hne, map_zero]
  | add P Q hP hQ => simp only [map_add, hP, hQ]

include hq in
/-- **A surjective graded substitution is injective.** -/
theorem aeval_injective_of_surjective (hs : Function.Surjective (aeval q : _ →ₐ[R] _)) :
    Function.Injective (aeval q : MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  have hz : ∀ n, weightedHomogeneousComponent (fun i : ℕ => i + 1) n P = 0 := by
    intro n
    set V := weightedHomogeneousSubmodule R (fun i : ℕ => i + 1) n
    have : Module.Finite R V := Module.Finite.iff_fg.2 (fg_weightedHomogeneousSubmodule_succ n)
    let E : V →ₗ[R] V := ((aeval q : _ →ₐ[R] _).toLinearMap.domRestrict V).codRestrict V
      fun y => isWeightedHomogeneous_aeval hq y.2
    have hE : Function.Surjective E := by
      rintro ⟨y, hy⟩
      obtain ⟨y', rfl⟩ := hs y
      refine ⟨⟨weightedHomogeneousComponent _ n y',
        weightedHomogeneousComponent_isWeightedHomogeneous n y'⟩, Subtype.ext ?_⟩
      show aeval q (weightedHomogeneousComponent (fun i : ℕ => i + 1) n y') = aeval q y'
      rw [← weightedHomogeneousComponent_aeval hq]
      exact IsWeightedHomogeneous.weightedHomogeneousComponent_same hy
    have h0 : E ⟨weightedHomogeneousComponent _ n P,
        weightedHomogeneousComponent_isWeightedHomogeneous n P⟩ = 0 := by
      refine Subtype.ext ?_
      show aeval q (weightedHomogeneousComponent (fun i : ℕ => i + 1) n P) = 0
      rw [← weightedHomogeneousComponent_aeval hq, hP, map_zero]
    exact congrArg Subtype.val
      (OrzechProperty.injective_of_surjective_endomorphism E hE (h0.trans (map_zero E).symm))
  refine MvPolynomial.ext _ _ fun d => ?_
  have h := congrArg (coeff d) (hz (Finsupp.weight (fun i : ℕ => i + 1) d))
  rwa [coeff_weightedHomogeneousComponent, if_pos rfl] at h

end MvPolynomial
