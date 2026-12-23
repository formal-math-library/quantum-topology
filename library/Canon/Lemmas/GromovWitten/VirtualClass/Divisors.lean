/-
The space of effective divisors on the sphere consists of the multisets of points.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.BinaryForm
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Effective divisors are multisets of points

The polynomials of degree at most `r`, up to a factor, are determined by their zeros, with `∞` for
the missing degree, and any `r` points of the sphere occur.

## Main results

* `GromovWitten.FormSpace.bijective_ofPoints`
* `GromovWitten.FormSpace.t2Space`: the space is Hausdorff.
-/

open Function OnePoint Polynomial

noncomputable section

namespace GromovWitten

open scoped Classical in
/-- The multiplicity of a finite point is that of the zero. -/
theorem rootMultiplicity_rootPolynomial (B : Multiset (OnePoint ℂ)) (z : ℂ) :
    (rootPolynomial B).rootMultiplicity z = B.count (z : OnePoint ℂ) := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons b B ih =>
    have h : (rootFactor b).rootMultiplicity z = if (z : OnePoint ℂ) = b then 1 else 0 := by
      induction b using OnePoint.rec with
      | infty => simp
      | coe w =>
        rw [rootFactor_coe, rootMultiplicity_X_sub_C]
        simp
    rw [rootPolynomial_cons, rootMultiplicity_mul
      ((monic_rootFactor b).mul (monic_rootPolynomial B)).ne_zero, ih, h, Multiset.count_cons,
      add_comm]

namespace FormSpace

variable {r : ℕ}

/-- **The divisors are the multisets of `r` points.** -/
theorem bijective_ofPoints : Bijective (ofPoints : Sym (OnePoint ℂ) r → FormSpace r) := by
  classical
  constructor
  · intro B D h
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ (coeffs B).2 (coeffs D).2).1 h
    have hP : C c * rootPolynomial D.1 = rootPolynomial B.1 := by
      ext j
      rw [coeff_C_mul]
      by_cases hj : j < r + 1
      · exact congrFun hc ⟨j, hj⟩
      · have h1 (S : Sym (OnePoint ℂ) r) : (rootPolynomial S.1).coeff j = 0 :=
          coeff_eq_zero_of_natDegree_lt ((natDegree_rootPolynomial_le S.1).trans_lt (by
            rw [S.2]
            omega))
        rw [h1, h1, mul_zero]
    obtain rfl : c = 1 := by
      have h1 := congrArg leadingCoeff hP
      rwa [leadingCoeff_mul, leadingCoeff_C, (monic_rootPolynomial _).leadingCoeff,
        (monic_rootPolynomial _).leadingCoeff, mul_one] at h1
    rw [C_1, one_mul] at hP
    have hfin (z : ℂ) : B.1.count (z : OnePoint ℂ) = D.1.count (z : OnePoint ℂ) := by
      rw [← rootMultiplicity_rootPolynomial, ← rootMultiplicity_rootPolynomial, hP]
    have hne : B.1.filter (¬ ∞ = ·) = D.1.filter (¬ ∞ = ·) := Multiset.ext' fun b => by
      induction b using OnePoint.rec with
      | infty => simp
      | coe z => simpa using hfin z
    refine Subtype.ext (Multiset.ext' fun b => ?_)
    induction b using OnePoint.rec with
    | infty =>
      have h1 (S : Sym (OnePoint ℂ) r) :
          S.1.count ∞ + Multiset.card (S.1.filter (¬ ∞ = ·)) = r := by
        rw [Multiset.count_eq_card_filter_eq, ← Multiset.card_add, Multiset.filter_add_not]
        exact S.2
      have h2 := h1 B
      rw [hne] at h2
      exact Nat.add_right_cancel (h2.trans (h1 D).symm)
    | coe z => exact hfin z
  · intro x
    obtain ⟨a, rfl⟩ := isOpenQuotientMap_mk.surjective x
    set P := ofFn (r + 1) a.1
    have hPr : Multiset.card P.roots ≤ r :=
      P.card_roots'.trans (Nat.lt_succ_iff.1 (ofFn_natDegree_lt (Nat.le_add_left 1 r) a.1))
    refine ⟨⟨P.roots.map (↑) + .replicate (r - Multiset.card P.roots) ∞, ?_⟩,
      (mk_eq_mk_of_smul (c := P.leadingCoeff) (funext fun j => ?_)).symm⟩
    · rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
      omega
    · have h1 := (IsAlgClosed.splits P).eq_prod_roots
      have h2 := congrArg (fun Q : ℂ[X] => Q.coeff j) h1
      simp only [coeff_C_mul] at h2
      rw [show P.coeff j = a.1 j from ofFn_coeff_eq_val_of_lt a.1 j.2] at h2
      refine h2.trans (congrArg (P.leadingCoeff * ·) ?_)
      simp [coeffs, rootPolynomial, Function.comp_def]

/-- Two polynomials have the same zeros when their coefficients are proportional. -/
theorem mk_eq_mk_iff_mul_eq {a b : NonzeroForm r} :
    mk a = mk b ↔ ∀ i j, a.1 i * b.1 j = a.1 j * b.1 i := by
  constructor
  · intro h i j
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ a.2 b.2).1 h
    rw [← hc]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro h
    obtain ⟨j, hj⟩ := Function.ne_iff.1 b.2
    refine mk_eq_mk_of_smul (c := a.1 j / b.1 j) (funext fun i => ?_)
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, h]

/-- The space of divisors is Hausdorff. -/
instance t2Space : T2Space (FormSpace r) := by
  refine (t2Space_iff_of_isOpenQuotientMap isOpenQuotientMap_mk).2 ?_
  have h (i : Fin (r + 1)) : Continuous fun a : NonzeroForm r => a.1 i :=
    (continuous_apply i).comp continuous_subtype_val
  simp only [mk_eq_mk_iff_mul_eq, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq
    (((h i).comp continuous_fst).mul ((h j).comp continuous_snd))
    (((h j).comp continuous_fst).mul ((h i).comp continuous_snd))

end FormSpace

end GromovWitten
