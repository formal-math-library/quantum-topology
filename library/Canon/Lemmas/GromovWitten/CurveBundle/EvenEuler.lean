/-
The equivariant Euler classes of curve bundles in the commutative ring of the even classes.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.EulerLaws

/-!
# Euler classes with even coefficients

The coefficients of the equivariant Euler class of a curve bundle are even classes.  So it is a
polynomial over a commutative ring, where it may be evaluated.

## Main definitions

* `GromovWitten.CurveBundle.evenEuler`: the equivariant Euler class over the even classes.

## Main results

* `GromovWitten.CurveBundle.evenEuler_sum`, `GromovWitten.CurveBundle.evenEuler_pi`,
  `GromovWitten.CurveBundle.evenEuler_trivial`, `GromovWitten.CurveBundle.evenEuler_power`.
-/

open Finset Polynomial StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten.CurveBundle

open StableNodalCurve (Moduli)

variable {g n : ℕ} {ι ι' : Type} [Fintype ι] [Fintype ι'] {w : ι → ℕ} {w' : ι' → ℕ}
  (V : CurveBundle g n w) (V' : CurveBundle g n w')

/-- The **equivariant Euler class** of a curve bundle with positive weights, as a polynomial over
the ring of the even classes. -/
def evenEuler (hw : ∀ i, 0 < w i) (hg : 2 < 2 * g + n) : (evenRing (Moduli g n))[X] :=
  ∑ j ∈ range (Fintype.card ι + 1), monomial j ⟨(V.eulerPolynomial hw hg).coeff j,
    isEvenClass_of_isPureDegree (even_two_mul _) (V.isPureDegree_coeff_eulerPolynomial hw hg j)⟩

variable (hg : 2 < 2 * g + n)

/-- The coefficients as classes. -/
theorem coe_coeff_evenEuler (hw : ∀ i, 0 < w i) (j : ℕ) :
    ((V.evenEuler hw hg).coeff j : ComplexCohomology (Moduli g n)) =
      (V.eulerPolynomial hw hg).coeff j := by
  simp only [evenEuler, finsetSum_coeff, coeff_monomial]
  rw [sum_ite_eq' (range _) j]
  split_ifs with hj
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt ((V.natDegree_eulerPolynomial_le hw hg).trans_lt
      (by simpa using hj))]
    rfl

/-- The equivariant Euler class over all classes. -/
theorem map_evenEuler (hw : ∀ i, 0 < w i) :
    (V.evenEuler hw hg).map (evenRing (Moduli g n)).val.toRingHom = V.eulerPolynomial hw hg :=
  Polynomial.ext fun j => (coeff_map _ _).trans (V.coe_coeff_evenEuler hg hw j)

/-- A polynomial over the even classes that is the Euler class. -/
theorem evenEuler_eq_iff {hw : ∀ i, 0 < w i} {p : (evenRing (Moduli g n))[X]} :
    V.evenEuler hw hg = p ↔
      V.eulerPolynomial hw hg = p.map (evenRing (Moduli g n)).val.toRingHom := by
  rw [← map_evenEuler, (map_injective _ Subtype.val_injective).eq_iff]

/-- **The Euler class of a sum.** -/
theorem evenEuler_sum (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i) (h : ∀ i, 0 < Sum.elim w w' i) :
    (V.sum V').evenEuler h hg = V.evenEuler hw hg * V'.evenEuler hw' hg := by
  rw [evenEuler_eq_iff, V.eulerPolynomial_sum V' hw hw', Polynomial.map_mul, map_evenEuler,
    map_evenEuler]

/-- **The Euler class of a sum of several bundles.** -/
theorem evenEuler_pi {N : ℕ} {θ : Fin N → Type} [∀ k, Fintype (θ k)] {u : ∀ k, θ k → ℕ}
    (W : ∀ k, CurveBundle g n (u k)) (hw : ∀ i : Σ k, θ k, 0 < u i.1 i.2) :
    (pi W).evenEuler hw hg = ∏ k, (W k).evenEuler (fun i => hw ⟨k, i⟩) hg := by
  induction N with
  | zero =>
    rw [evenEuler_eq_iff, eulerPolynomial_of_isEmpty, Fin.prod_univ_zero, Polynomial.map_one]
  | succ N ih =>
    rw [Fin.prod_univ_succ, ← ih (fun k => W k.succ) fun i => hw ⟨i.1.succ, i.2⟩, evenEuler_eq_iff,
      eulerPolynomial_pi_succ, Polynomial.map_mul, map_evenEuler, map_evenEuler]

/-- **The Euler class of a trivial bundle.** -/
theorem evenEuler_trivial (hw : ∀ i, 0 < w i) :
    (trivial g n w).evenEuler hw hg = ∏ i, C (algebraMap ℂ _ (w i)) * X := by
  rw [evenEuler_eq_iff, eulerPolynomial_trivial, prod_mul_distrib, prod_const, Finset.card_univ,
    ← map_prod, ← map_prod, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
    ← Algebra.algebraMap_eq_smul_one]
  rfl

/-- **The Euler class after passing to powers.** -/
theorem evenEuler_power (hw : ∀ i, 0 < w i) {k : ℕ} (hk : 0 < k) (h : ∀ i, 0 < k * w i) :
    (V.power k).evenEuler h hg = (V.evenEuler hw hg).comp (C (algebraMap ℂ _ k) * X) := by
  refine Polynomial.ext fun j => Subtype.ext ?_
  rw [coe_coeff_evenEuler, coeff_eulerPolynomial_power _ _ hw hk, comp_C_mul_X_coeff,
    ← coe_coeff_evenEuler, ← map_pow, mul_comm, ← Algebra.smul_def]
  rfl

end GromovWitten.CurveBundle
