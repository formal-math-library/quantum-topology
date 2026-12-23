/-
Pull-backs of the Chern classes of the Hodge bundle.
-/
import Canon.Lemmas.GromovWitten.Hodge.ChernClass

/-!
# Pull-backs of the Chern classes of the Hodge bundle

What becomes of the equivariant Euler class of the Hodge bundle under a pull-back says what becomes
of its Chern classes.

## Main results

* `GromovWitten.evenPullback_hodgeClass`: they are pulled back when the bundle becomes a sum of the
  Hodge bundle and a trivial one.
* `GromovWitten.evenPullback_hodgeClass_prod`: they are sums of products when it becomes an external
  sum of Hodge bundles.
-/

open StableMappingClass.Moduli StableMappingClass.Recon Polynomial Finset

noncomputable section

namespace GromovWitten

open StableNodalCurve (Moduli)

variable {g n g₁ n₁ g₂ n₂ : ℕ} {hg : 2 < 2 * g + n} {hg₁ : 2 < 2 * g₁ + n₁}

/-- The Chern classes as coefficients of the reflected Euler class. -/
theorem coeff_reflect_eulerPolynomial (hg : 2 < 2 * g + n) (j : ℕ) :
    (((hodgeBundle g n).eulerPolynomial (fun _ => one_pos) hg).reflect g).coeff j =
      (hodgeClass g n j : ComplexCohomology (Moduli g n)) := by
  rw [coeff_reflect]
  rcases le_or_gt j g with hj | hj
  · rw [revAt_le hj, coe_hodgeClass hg hj]
  · rw [revAt_eq_self_of_lt hj, hodgeClass_eq_zero hj]
    refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hj)
    exact ((hodgeBundle g n).natDegree_eulerPolynomial_le _ hg).trans (Fintype.card_fin g).le

/-- The degree of the pulled back Euler class is at most the genus. -/
private theorem natDegree_map_eulerPolynomial_le {R : Type*} [Semiring R]
    (φ : ComplexCohomology (Moduli g n) →+* R) :
    (((hodgeBundle g n).eulerPolynomial (fun _ => one_pos) hg).map φ).natDegree ≤ g :=
  natDegree_map_le.trans
    (((hodgeBundle g n).natDegree_eulerPolynomial_le _ hg).trans (Fintype.card_fin g).le)

/-- **The Chern classes are pulled back** when the Hodge bundle becomes the sum of the Hodge bundle
and a trivial one. -/
theorem evenPullback_hodgeClass {k : ℕ} (hk : g₁ + k = g) {f : C(Moduli g₁ n₁, Moduli g n)}
    (h : ((hodgeBundle g n).eulerPolynomial (fun _ => one_pos) hg).map
      (ComplexCohomology.pullback f).toRingHom =
        (hodgeBundle g₁ n₁).eulerPolynomial (fun _ => one_pos) hg₁ * X ^ k) (j : ℕ) :
    evenPullback f (hodgeClass g n j) = hodgeClass g₁ n₁ j := by
  subst hk
  have hd := natDegree_map_eulerPolynomial_le (hg := hg₁) (RingHom.id _)
  rw [Polynomial.map_id] at hd
  replace h := congrArg (fun p => (p.reflect (g₁ + k)).coeff j) h
  simp only [reflect_mul _ _ hd (natDegree_X_pow_le k), reflect_monomial, revAt_le le_rfl,
    Nat.sub_self, pow_zero, mul_one, reflect_map, coeff_map, coeff_reflect_eulerPolynomial] at h
  exact Subtype.ext h

/-- **The Chern classes are sums of products** when the Hodge bundle becomes an external sum of
Hodge bundles. -/
theorem evenPullback_hodgeClass_prod {hg₂ : 2 < 2 * g₂ + n₂} (hs : g₁ + g₂ = g)
    {f : C(Moduli g₁ n₁ × Moduli g₂ n₂, Moduli g n)}
    (h : ((hodgeBundle g n).eulerPolynomial (fun _ => one_pos) hg).map
      (ComplexCohomology.pullback f).toRingHom =
        ((hodgeBundle g₁ n₁).eulerPolynomial (fun _ => one_pos) hg₁).map pullFst.toRingHom *
          ((hodgeBundle g₂ n₂).eulerPolynomial (fun _ => one_pos) hg₂).map pullSnd.toRingHom)
    (j : ℕ) : evenPullback f (hodgeClass g n j) =
      ∑ a ∈ antidiagonal j, evenFst (hodgeClass g₁ n₁ a.1) * evenSnd (hodgeClass g₂ n₂ a.2) := by
  subst hs
  replace h := congrArg (fun p => (p.reflect (g₁ + g₂)).coeff j) h
  simp only [reflect_mul _ _ (natDegree_map_eulerPolynomial_le _)
    (natDegree_map_eulerPolynomial_le _), coeff_mul, reflect_map, coeff_map,
    coeff_reflect_eulerPolynomial] at h
  refine Subtype.ext (h.trans ?_)
  rw [AddSubmonoidClass.coe_finsetSum]
  rfl

end GromovWitten
