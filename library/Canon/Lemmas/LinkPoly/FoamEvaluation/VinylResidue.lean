/-
Sums over maps into the variables of the values of a polynomial over products of differences.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.RegularAlongDiagonal
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Residues at the points of a finite set of variables

The sum over the maps `c` from `ι` to the variables `σ` of `P (x ∘ c)` divided by
`∏ᵢ ∏_{j ≠ c i} (x_{c i} - x_j)` is the value of a closed circle web with decoration `P`.  It is a
symmetric polynomial, lower in degree by `|ι| (|σ| - 1)`, and its constant term is the coefficient
of `P` at `∏ᵢ Xᵢ ^ (|σ| - 1)`.

* `GlFoam.Vinyl.pointResidue`: the sum.
* `GlFoam.Vinyl.exists_isSymmetric_powerResidue`: one point.
* `GlFoam.Vinyl.exists_isSymmetric_pointResidue`: the symmetric polynomial, its degree and its
  constant term.
-/

namespace GlFoam

namespace Vinyl

open MvPolynomial LinkPoly.FoamEvaluation
open Finset (univ)

variable {σ ι R : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [CommRing R]

/-- The sum of `P (x ∘ c) / ∏ᵢ ∏_{j ≠ c i} (x_{c i} - x_j)` over the maps `c`. -/
noncomputable def pointResidue [IsDomain R] (P : MvPolynomial ι R) : RatFun σ R :=
  haveI := Classical.decEq ι
  ∑ c : ι → σ, algebraMap (MvPolynomial σ R) (RatFun σ R) (rename c P) *
    ∏ i, (∏ j ∈ univ.erase (c i), diagonal R (c i) j)⁻¹

/-- The coefficient `cₖ` of `∏ⱼ (X - xⱼ)`. -/
noncomputable def rootCoeff (σ R : Type*) [Fintype σ] [CommRing R] (k : ℕ) : MvPolynomial σ R :=
  (-1) ^ (Fintype.card σ - k) * esymm σ R (Fintype.card σ - k)

omit [DecidableEq σ] in
/-- The coefficients of `∏ⱼ (X - xⱼ)` are symmetric. -/
theorem isSymmetric_rootCoeff (k : ℕ) : (rootCoeff σ R k).IsSymmetric := fun e => by
  simp [rootCoeff, esymm_isSymmetric σ R _ e]

omit [DecidableEq σ] in
/-- The coefficient `cₖ` has degree `|σ| - k`. -/
theorem isHomogeneous_rootCoeff (k : ℕ) :
    (rootCoeff σ R k).IsHomogeneous (Fintype.card σ - k) := by
  rw [rootCoeff, esymm, show ((-1 : MvPolynomial σ R) ^ (Fintype.card σ - k)) =
    C ((-1) ^ (Fintype.card σ - k)) by simp]
  refine (IsHomogeneous.sum _ _ _ fun t ht => ?_).C_mul _
  have := IsHomogeneous.prod t (fun i => (X i : MvPolynomial σ R)) (fun _ => 1)
    fun i _ => isHomogeneous_X R i
  rwa [Finset.sum_const, (Finset.mem_powersetCard.1 ht).2, smul_eq_mul, mul_one] at this

omit [DecidableEq σ] in
/-- Every variable is a root of `∏ⱼ (X - xⱼ)`. -/
theorem X_pow_card_eq (a : σ) :
    (X a : MvPolynomial σ R) ^ Fintype.card σ =
      -∑ k ∈ Finset.range (Fintype.card σ), rootCoeff σ R k * X a ^ k := by
  set p : Polynomial (MvPolynomial σ R) :=
    ((univ.val.map fun j : σ => (X j : MvPolynomial σ R)).map fun t =>
      Polynomial.X - Polynomial.C t).prod
  have hcoeff : ∀ k ≤ Fintype.card σ, p.coeff k = rootCoeff σ R k := fun k hk => by
    have h := Multiset.prod_X_sub_C_coeff (univ.val.map fun j : σ => (X j : MvPolynomial σ R))
      (k := k) (by simpa using hk)
    rw [Multiset.card_map, ← esymm_eq_multiset_esymm] at h
    exact h
  have hdeg : p.natDegree < Fintype.card σ + 1 := by
    refine Nat.lt_succ_of_le ((Polynomial.natDegree_multiset_prod_le _).trans ?_)
    rw [Multiset.map_map, Multiset.map_map]
    refine (Multiset.sum_map_le_sum_map _ (fun _ => 1) fun j _ => ?_).trans (by simp)
    exact Polynomial.natDegree_X_sub_C_le _
  have hroot : p.eval (X a) = 0 := by
    rw [Polynomial.eval_multiset_prod]
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨Polynomial.X - Polynomial.C (X a),
      Multiset.mem_map.2 ⟨X a, Multiset.mem_map.2 ⟨a, Finset.mem_univ a, rfl⟩, rfl⟩, by simp⟩)
  rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range_succ, hcoeff _ le_rfl,
    Finset.sum_congr rfl fun k hk => by rw [hcoeff k (Finset.mem_range.1 hk).le]] at hroot
  have h1 : rootCoeff σ R (Fintype.card σ) = 1 := by simp [rootCoeff]
  rw [h1, one_mul] at hroot
  exact eq_neg_of_add_eq_zero_right hroot

variable [IsDomain R]

/-- The sum of `x_a ^ d / ∏_{j ≠ a} (x_a - x_j)` over the variables. -/
noncomputable def powerResidue (σ R : Type*) [Fintype σ] [DecidableEq σ] [CommRing R] [IsDomain R]
    (d : ℕ) : RatFun σ R :=
  ∑ a : σ, algebraMap (MvPolynomial σ R) (RatFun σ R) (X a) ^ d *
    (∏ j ∈ univ.erase a, diagonal R a j)⁻¹

/-- Below the number of variables there are only the zeros and the one at the top. -/
theorem powerResidue_of_lt {d : ℕ} (hd : d < Fintype.card σ) :
    powerResidue σ R d = if d + 1 = Fintype.card σ then 1 else 0 := by
  have hinj : Function.Injective fun a : σ => algebraMap (MvPolynomial σ R) (RatFun σ R) (X a) :=
    fun a b h => X_injective (IsFractionRing.injective (MvPolynomial σ R) (RatFun σ R) h)
  have h := Lagrange.coeff_eq_sum (F := RatFun σ R) (s := (univ : Finset σ))
    (v := fun a : σ => algebraMap (MvPolynomial σ R) (RatFun σ R) (X a)) hinj.injOn
    (P := Polynomial.X ^ d) (by rw [Polynomial.degree_X_pow, Finset.card_univ]; exact_mod_cast hd)
  rw [Polynomial.coeff_X_pow, Finset.card_univ] at h
  rw [powerResidue, show (if d + 1 = Fintype.card σ then (1 : RatFun σ R) else 0) =
    if Fintype.card σ - 1 = d then 1 else 0 from if_congr (by omega) rfl rfl, h]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [div_eq_mul_inv, diagonal]

/-- The sums satisfy the recursion of the roots of `∏ⱼ (X - xⱼ)`. -/
theorem powerResidue_add_card (d : ℕ) :
    powerResidue σ R (d + Fintype.card σ) =
      -∑ k ∈ Finset.range (Fintype.card σ),
        algebraMap (MvPolynomial σ R) (RatFun σ R) (rootCoeff σ R k) *
          powerResidue σ R (d + k) := by
  simp only [powerResidue, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pow_add, ← map_pow _ _ (Fintype.card σ), X_pow_card_eq, map_neg, map_sum, mul_neg, neg_mul,
    Finset.mul_sum, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [map_mul, map_pow, pow_add]
  ring

/-- **One point**: the sum is a symmetric polynomial, with the constant term `1` at the top. -/
theorem exists_isSymmetric_powerResidue (d : ℕ) :
    ∃ q : MvPolynomial σ R, q.IsSymmetric ∧ q.IsHomogeneous (d - (Fintype.card σ - 1)) ∧
      (d + 1 < Fintype.card σ → q = 0) ∧
      constantCoeff q = (if d + 1 = Fintype.card σ then 1 else 0) ∧
      algebraMap (MvPolynomial σ R) (RatFun σ R) q = powerResidue σ R d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases isEmpty_or_nonempty σ with hσ | hσ
    · exact ⟨0, .zero, isHomogeneous_zero _ _ _, fun _ => rfl, by simp, by simp [powerResidue]⟩
    by_cases hd : d < Fintype.card σ
    · rw [powerResidue_of_lt hd]
      split_ifs with h
      · exact ⟨1, .one, by simpa [show d - (Fintype.card σ - 1) = 0 by omega] using
          isHomogeneous_one σ R, fun h' => absurd h h'.ne, map_one _, map_one _⟩
      · exact ⟨0, .zero, isHomogeneous_zero _ _ _, fun _ => rfl, map_zero _, map_zero _⟩
    · obtain ⟨e, rfl⟩ : ∃ e, d = e + Fintype.card σ := ⟨d - Fintype.card σ, by omega⟩
      choose q hs hh hz _ hval using fun k : Fin (Fintype.card σ) =>
        ih (e + k) (by have := k.isLt; omega)
      have hpos : 0 < Fintype.card σ := Fintype.card_pos
      refine ⟨-∑ k : Fin (Fintype.card σ), rootCoeff σ R k * q k, ?_, ?_, fun h => by omega, ?_, ?_⟩
      · intro π
        simp [isSymmetric_rootCoeff _ π, hs _ π]
      · refine (IsHomogeneous.sum _ _ _ fun k _ => ?_).neg
        by_cases hk : e + k + 1 < Fintype.card σ
        · rw [hz k hk, mul_zero]
          exact isHomogeneous_zero _ _ _
        · have := k.isLt
          rw [show e + Fintype.card σ - (Fintype.card σ - 1) =
            (Fintype.card σ - k) + (e + k - (Fintype.card σ - 1)) by omega]
          exact (isHomogeneous_rootCoeff _).mul (hh k)
      · rw [if_neg (by omega), map_neg, map_sum, neg_eq_zero]
        refine Finset.sum_eq_zero fun k _ => ?_
        have := k.isLt
        rw [map_mul, show constantCoeff (rootCoeff σ R k) = 0 from
          (isHomogeneous_rootCoeff _).coeff_eq_zero (by simp; omega), zero_mul]
      · rw [powerResidue_add_card, map_neg, map_sum, ← Fin.sum_univ_eq_sum_range fun k =>
          algebraMap (MvPolynomial σ R) (RatFun σ R) (rootCoeff σ R k) * powerResidue σ R (e + k)]
        simp only [map_mul, hval]

/-- The sum of a monomial is a product of sums of one point. -/
theorem pointResidue_monomial (d : ι →₀ ℕ) (r : R) :
    pointResidue (monomial d r) =
      algebraMap (MvPolynomial σ R) (RatFun σ R) (C r) * ∏ i, powerResidue σ R (d i) := by
  classical
  simp only [pointResidue, powerResidue]
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_mul, rename_C, map_prod,
    map_mul, map_prod, Finset.prod_mul_distrib, mul_assoc]
  simp only [map_pow, rename_X]

/-- **Residues at several points**: a symmetric polynomial, lower in degree by `|ι| (|σ| - 1)`,
whose constant term is the coefficient at the top exponents. -/
theorem exists_isSymmetric_pointResidue [Nonempty σ] (P : MvPolynomial ι R) :
    ∃ q : MvPolynomial σ R, q.IsSymmetric ∧
      algebraMap (MvPolynomial σ R) (RatFun σ R) q = pointResidue P ∧
      constantCoeff q =
        coeff (Finsupp.equivFunOnFinite.symm fun _ => Fintype.card σ - 1) P ∧
      ∀ p, P.IsHomogeneous p →
        q.IsHomogeneous (p - Fintype.card ι * (Fintype.card σ - 1)) ∧
          (p < Fintype.card ι * (Fintype.card σ - 1) → q = 0) := by
  classical
  choose q hs hh hz hc hval using exists_isSymmetric_powerResidue (σ := σ) (R := R)
  set T : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => Fintype.card σ - 1
  have hpos : 0 < Fintype.card σ := Fintype.card_pos
  refine ⟨∑ d ∈ P.support, C (coeff d P) * ∏ i, q (d i), ?_, ?_, ?_, fun p hp => ?_⟩
  · intro π
    simp [hs _ π]
  · conv_rhs => rw [← P.support_sum_monomial_coeff]
    simp only [map_sum, map_mul, map_prod, hval, ← pointResidue_monomial]
    simp only [pointResidue, map_sum, Finset.sum_mul]
    exact Finset.sum_comm
  · rw [map_sum, Finset.sum_eq_single T]
    · rw [map_mul, constantCoeff_C, map_prod,
        Finset.prod_eq_one fun i _ => by rw [hc, if_pos (by simp [T]; omega)], mul_one]
    · intro d _ hd
      obtain ⟨i, hi⟩ : ∃ i, d i ≠ T i := by
        by_contra h
        exact hd (Finsupp.ext (by simpa using h))
      simp only [T, Finsupp.coe_equivFunOnFinite_symm] at hi
      rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [hc, if_neg (by omega)]), mul_zero]
    · intro hT
      rw [notMem_support_iff.1 hT, map_zero, zero_mul, map_zero]
  · have key : ∀ d ∈ P.support, (∀ i, ¬ d i + 1 < Fintype.card σ) →
        Fintype.card ι * (Fintype.card σ - 1) ≤ p ∧
          ∑ i, (d i - (Fintype.card σ - 1)) = p - Fintype.card ι * (Fintype.card σ - 1) := by
      intro d hd hall
      have hdeg : ∑ i, d i = p := by
        by_contra hne
        exact mem_support_iff.1 hd (hp.coeff_eq_zero (by rwa [Finsupp.degree_eq_sum]))
      have h1 : ∑ i, (d i - (Fintype.card σ - 1)) + Fintype.card ι * (Fintype.card σ - 1) = p := by
        rw [show Fintype.card ι * (Fintype.card σ - 1) = ∑ _i : ι, (Fintype.card σ - 1) by simp,
          ← Finset.sum_add_distrib, ← hdeg]
        exact Finset.sum_congr rfl fun i _ => by have := hall i; omega
      omega
    refine ⟨IsHomogeneous.sum _ _ _ fun d hd => ?_, fun hlt => Finset.sum_eq_zero fun d hd => ?_⟩
    · by_cases hall : ∀ i, ¬ d i + 1 < Fintype.card σ
      · rw [← zero_add (p - _), ← (key d hd hall).2]
        exact (isHomogeneous_C _ _).mul (IsHomogeneous.prod _ _ _ fun i _ => hh (d i))
      · obtain ⟨i, hi⟩ := not_forall_not.1 hall
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (hz _ hi), mul_zero]
        exact isHomogeneous_zero _ _ _
    · by_cases hall : ∀ i, ¬ d i + 1 < Fintype.card σ
      · have := (key d hd hall).1
        omega
      · obtain ⟨i, hi⟩ := not_forall_not.1 hall
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (hz _ hi), mul_zero]

end Vinyl

end GlFoam
