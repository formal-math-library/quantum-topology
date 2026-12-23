/-
The virtual class of the space of stable maps of genus one and degree one.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.Basic
import Canon.Lemmas.GromovWitten.VirtualClass.Examples.LineEuler
import Canon.Lemmas.GromovWitten.VirtualClass.Examples.TailValue

/-!
# The virtual class in genus one and degree one

The stable maps of genus one and degree one to the sphere form the product of the moduli space of
elliptic curves with the sphere.  It has the dimension of the virtual class, which is the ordinary
fundamental class: the integral along the sphere is the difference of the values at `0` and at `∞`,
over the parameter.

## Main results

* `GromovWitten.FixedMaps.isVirtualClass_one_one`
-/

open AlgebraicTopology FurtherTheory Polynomial StableMappingClass.Moduli StableMappingClass.Recon
open LaurentPolynomial (T)
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten.FixedMaps

/-- The integral over the maps with a fixed branch divisor, in genus one and degree one. -/
theorem localForm_one_one (j : ℕ) (a : MapCohomology 1 1) : localForm one_pos j a =
    ∑ p : Fin 2, if branchNumber (lineGraph p) (.inl 0) = j then
      C (if p = 0 then -2 else 2) * X *
        coeffForm (DeligneMumford.integral 1 1) (tailValue (p = 0) a) else 0 := by
  refine eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (fun t (ht : t ≠ 0) => ?_)
    (Set.finite_singleton (0 : ℂ)).infinite_compl)
  change eval t _ = eval t _
  rw [eval_localForm, sumFixedGraph_degree_one, eval_finsetSum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fin.sum_univ_one, Fin.prod_univ_one, apply_ite (eval t), eval_zero]
  refine if_congr Iff.rfl ?_ rfl
  have h1 : ((lineGraph (g := 1) p).degree 0 : ℂ) = 1 := Nat.cast_one
  have h2 : (graphPullback one_pos (lineGraph p) a).eval (algebraMap ℂ _ t) =
      ComplexCohomology.pullback (attachedCurve p)
        ((tailValue (p = 0) a).eval (algebraMap ℂ _ t)) := by
    rw [graphPullback_lineGraph, ← (ComplexCohomology.pullback (attachedCurve p)).commutes]
    exact eval_map_apply (ComplexCohomology.pullback (attachedCurve p)).toRingHom _
  rw [eval_graphEuler_lineGraph p ht, h1, div_one, h2, eval_mul, eval_mul, eval_C, eval_X,
    eval_coeffForm]
  refine (congrArg (graphIntegral _ _) ((Algebra.commutes _ _).symm.trans
    (Algebra.smul_def _ _).symm)).trans ((map_smul _ _ _).trans ?_)
  rw [graphIntegral_lineGraph, smul_eq_mul]
  split_ifs <;> rfl

/-- **The virtual class is the fundamental class** for the stable maps of genus one and degree one
to the sphere, the pairs of an elliptic curve and a point of the sphere: the value at a class, times
the parameter, is the difference of the integrals over the elliptic curves at `0` and at `∞`. -/
theorem isVirtualClass_one_one {c : MapCohomology 1 1 →ₗ[ℂ] ℂ[T;T⁻¹]} :
    IsVirtualClass one_pos c ↔ ∀ a, T 1 * c a = (coeffForm (DeligneMumford.integral 1 1)
      (tailValue false a - tailValue true a)).toLaurent := by
  have h {c : MapCohomology 1 1 →ₗ[ℂ] ℂ[T;T⁻¹]} (hc : IsVirtualClass one_pos c) (a) :
      T 1 * c a = (coeffForm (DeligneMumford.integral 1 1)
        (tailValue false a - tailValue true a)).toLaurent := by
    have h0 : localForm one_pos 0 a =
        C (-2) * X * coeffForm (DeligneMumford.integral 1 1) (tailValue true a) :=
      (localForm_one_one 0 a).trans ((Fin.sum_univ_two _).trans
        ((congrArg₂ (· + ·) (if_pos rfl) (if_neg (by decide))).trans (add_zero _)))
    have h1 : localForm one_pos 1 a = 0 :=
      (localForm_one_one 1 a).trans ((Fin.sum_univ_two _).trans
        ((congrArg₂ (· + ·) (if_neg (by decide)) (if_neg (by decide))).trans (add_zero _)))
    have h2 : localForm one_pos 2 a =
        C 2 * X * coeffForm (DeligneMumford.integral 1 1) (tailValue false a) :=
      (localForm_one_one 2 a).trans ((Fin.sum_univ_two _).trans
        ((congrArg₂ (· + ·) (if_neg (by decide)) (if_pos rfl)).trans (zero_add _)))
    have h3 := ((isVirtualClass_iff_hasLocalForms one_pos (by rfl)).1 hc).T_mul_eq_sum a
    simp only [prod_erase_sub_eq] at h3
    rw [Fin.sum_univ_three] at h3
    refine (LaurentPolynomial.isUnit_T 1).mul_left_cancel (Eq.trans ?_ (h3.trans
      ((congrArg toLaurent ?_).trans ((map_mul _ X _).trans (congrArg (· * _) toLaurent_X)))))
    · rw [← mul_assoc, ← LaurentPolynomial.T_add]
      rfl
    · refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (_ • ·) h0) (congrArg (_ • ·) h1))
        (congrArg (_ • ·) h2)).trans ?_
      rw [map_sub]
      simp [smul_eq_C_mul, ← mul_assoc, ← C_mul]
      ring
  refine ⟨h, fun hc => ?_⟩
  obtain ⟨c', hc', -⟩ := existsUnique_isVirtualClass (g := 1) one_pos
  convert hc'
  exact LinearMap.ext fun a => (LaurentPolynomial.isUnit_T 1).mul_left_cancel
    ((hc a).trans (h hc' a).symm)

end GromovWitten.FixedMaps
