/-
Eigenvalue series of the rank-one modules and ℓ-weights.
-/
import Canon.Lemmas.QuantumAffine.RankOne.Monomials
import Canon.QuantumGroup.QuantumAffineQCharacter

/-!
# The eigenvalue series of the rank-one modules and the official ℓ-weights

A rank-one module with the points `x r` has one vector for each subset `T`. The proofs write the
eigenvalues of the Cartan currents on it as two power series. They are the official eigenvalues of a
monomial in the variables `Y`, at any node of any Cartan datum.

## Main statements

* `Published2.Links.QuantumAffine.coeff_plusSeries_eq`: the series of `φ⁺`.
* `Published2.Links.QuantumAffine.coeff_minusSeries_eq`: the series of `φ⁻`.
-/

open QuantumAffine QuantumAffine.RankOne QuantumGroup QuantumGroup.QuantumAffine

namespace Published2.Links.QuantumAffine

variable {I ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The monomial of the subset `T` at the node `i`: the variable `Y_{i, x r / q_i}` for each `r`
outside `T` and the inverse of `Y_{i, x r q_i}` for each `r` in `T`. -/
noncomputable def subsetMonomial (C : CartanDatum I) (q : ℂˣ) (i : I) (x : ι → ℂˣ) (T : Finset ι) :
    I × ℂˣ →₀ ℤ :=
  ∑ r, if r ∈ T then -Finsupp.single (i, x r * qPow C q i) 1
    else Finsupp.single (i, x r * (qPow C q i)⁻¹) 1

/-- The series of a monomial in the variables at one node depend on this node only. -/
theorem monomialSeries_mapDomain (r : I → ℂˣ) (i : I) (m : Unit × ℂˣ →₀ ℤ) :
    monomialSeries r i (m.mapDomain fun a => (i, a.2)) = monomialSeries (fun _ => r i) () m := by
  classical
  refine DFunLike.congr_fun (f := (monomialSeries r i).comp
    (Finsupp.mapDomain.addMonoidHom fun a : Unit × ℂˣ => (i, a.2)))
    (g := monomialSeries (fun _ => r i) ()) (Finsupp.addHom_ext fun a n => ?_) m
  rw [AddMonoidHom.comp_apply, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single,
    monomialSeries_single, monomialSeries_single, if_pos rfl, if_pos rfl]

variable (C : CartanDatum I) (q : ℂˣ) (i : I) (x : ι → ℂˣ) (T : Finset ι)

/-- The monomial of a subset at the node `i` in terms of that of the proofs, which has one node. -/
theorem subsetMonomial_eq : subsetMonomial C q i x T =
    (subsetExponent (qPow C q i) (fun r => x r * (qPow C q i)⁻¹) T).mapDomain
      fun a => (i, a.2) := by
  rw [subsetExponent, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · rw [← Finsupp.mapDomain.addMonoidHom_apply, map_neg, Finsupp.mapDomain.addMonoidHom_apply,
      Finsupp.mapDomain_single, pow_two, mul_assoc, inv_mul_cancel_left]
  · rw [Finsupp.mapDomain_single]

/-- The series of `φ⁺` on a vector of a rank-one module consists of the official eigenvalues of its
monomial. -/
theorem coeff_plusSeries_eq (n : ℕ) :
    PowerSeries.coeff n (plusSeries (fun r => (x r : ℂ)) (qPow C q i : ℂ) T) =
      lWeightEigenvalue C q (subsetMonomial C q i x T) 1 i n := by
  rw [lWeightEigenvalue, if_pos rfl, subsetMonomial_eq, monomialSeries_mapDomain,
    monomialSeries_subsetExponent]
  simp only [inv_mul_cancel_right]

/-- The series of `φ⁻` on a vector of a rank-one module consists of the official eigenvalues of its
monomial. -/
theorem coeff_minusSeries_eq (n : ℕ) :
    PowerSeries.coeff n (minusSeries (fun r => (x r : ℂ)) (qPow C q i : ℂ) T) =
      lWeightEigenvalue C q (subsetMonomial C q i x T) (-1) i n := by
  have h : ∀ m : Unit × ℂˣ →₀ ℤ, invertPoints (m.mapDomain fun a => (i, a.2)) =
      (invertPoints m).mapDomain fun a => (i, a.2) := fun m => by
    simp only [invertPoints, Finsupp.mapDomain.addMonoidHom_apply, ← Finsupp.mapDomain_comp]
    rfl
  rw [lWeightEigenvalue, if_neg (by decide), subsetMonomial_eq, monomialSeriesInfty,
    AddMonoidHom.comp_apply, h, monomialSeries_mapDomain, invertPoints_subsetExponent,
    monomialSeries_subsetExponent, minusSeries_eq_plusSeries]
  simp

end Published2.Links.QuantumAffine
