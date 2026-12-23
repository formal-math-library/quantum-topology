/-
The Chern class of the Hodge bundle on the space of elliptic curves.
-/
import Canon.Lemmas.GromovWitten.ELSV.Geometry
import Canon.Lemmas.GromovWitten.EllipticPsi.PsiNumber
import Canon.Lemmas.GromovWitten.Main
import Canon.Lemmas.FurtherNotions.FixedLocus.Vertex
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Connected
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.ProductAtlas

/-!
# The Hodge line of an elliptic curve

A regular differential on an elliptic curve has no zeros, so the Hodge line is the cotangent line at
the marked point.  We compare their Chern classes by their integrals over the moduli space.

## Main results

* `GromovWitten.eq_of_integral_eq`: a class of the top degree is determined by its integral.
* `GromovWitten.hodgeClass_one_one`: the two Chern classes agree.
-/

open FurtherTheory FurtherNotions StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten

open StableNodalCurve (Moduli)

/-- **A class of the top degree is determined by its integral.** -/
theorem eq_of_integral_eq {g n : ℕ} (hg : 2 < 2 * g + n) {x y : ComplexCohomology (Moduli g n)}
    (hx : IsPureDegree (2 * (3 * g + n - 3)) x) (hy : IsPureDegree (2 * (3 * g + n - 3)) y)
    (h : DeligneMumford.integral g n x = DeligneMumford.integral g n y) : x = y := by
  have hI := (DeligneMumford.existsUnique_integral g n).choose_spec.1
  refine (DeligneMumford.existsUnique_dual hI
    (DeligneMumford.integral g n ∘ₗ LinearMap.mulLeft ℂ y)).unique (fun γ => ?_) fun γ => rfl
  have := connectedSpace_moduli hg
  have := t2Space g n
  have := compactSpace_moduli g n
  obtain ⟨_, _, hatlas, -⟩ := DeligneMumford.exists_isOrbifoldAtlas_integral g n
  change DeligneMumford.integral g n (x * γ) = DeligneMumford.integral g n (y * γ)
  induction γ using DirectSum.induction_on with
  | zero => rw [mul_zero, mul_zero]
  | add a b ha hb => rw [mul_add, mul_add, map_add, map_add, ha, hb]
  | of k a =>
    rcases eq_or_ne k 0 with rfl | hk
    · obtain ⟨r, hr⟩ := hatlas.exists_eq_smul_one a
      rw [ComplexCohomology.of, DirectSum.lof_eq_of] at hr
      rw [hr, mul_smul_one, mul_smul_one, map_smul, map_smul, h]
    · have h0 {z : ComplexCohomology (Moduli g n)} (hz : IsPureDegree (2 * (3 * g + n - 3)) z) :
          DeligneMumford.integral g n (z * DirectSum.of _ k a) = 0 := by
        obtain ⟨c, hc⟩ := hz.mul ⟨a, rfl⟩
        exact (congrArg _ hc).trans (hI.1 _ c (by omega))
      rw [h0 hx, h0 hy]

/-- **The Hodge line of an elliptic curve** has the Chern class of the cotangent line at the marked
point. -/
theorem hodgeClass_one_one : hodgeClass 1 1 1 = cotangentClass (g := 1) (0 : Fin 1) := by
  refine Subtype.ext (eq_of_integral_eq (by norm_num) (isPureDegree_hodgeClass (by norm_num) 1)
    (DeligneMumford.exists_of_two_eq_psi 0) ?_)
  refine (integral_lambda_one_one DeligneMumford.isDeligneMumford_data isHodgeFamily_hodgeClass
    satisfiesElsv_hodgeClass).trans (Eq.symm ?_)
  have h := integral_psiClass_of_isDeligneMumford DeligneMumford.isDeligneMumford_data
  rwa [DeligneMumford.psiClass_data] at h

/-- The Euler class of the dual of the Hodge line of an elliptic curve, with the weight `w`. -/
theorem dualHodgeClass_one_one (w : ℂ) :
    dualHodgeClass 1 1 w = algebraMap ℂ _ w - cotangentClass 0 := by
  rw [← hodgeClass_one_one, FixedLocus.dualHodgeClass_eq, dualHodgePolynomial]
  simp [Finset.sum_range_succ, hodgeClass_zero (g := 1) (n := 1) (by norm_num), sub_eq_add_neg]

end GromovWitten
