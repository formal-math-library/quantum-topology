import Canon.Lemmas.ClassicalLanglands.CurveBridge.LineClass

/-!
# The degree of a rational section and its divisor

On a smooth projective connected curve over an algebraically closed field all non-zero rational
sections of a line bundle have one degree, that of the divisor of any of them.

## Main results

* `FurtherNotions.sectionDegree_eq_degree`
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet ClassicalLanglands ClassicalLanglands.CurveBridge

namespace FurtherNotions

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [AlgebraicGeometry.IsIntegral X] [IsSmoothProjectiveCurve f] [IsLocallyNoetherian X]

/-- If some rational section of a line bundle has the divisor `D`, then every non-zero one has the
degree of `D`. -/
theorem sectionDegree_eq_degree {L : X.Modules} (hL : HasLineFrames L)
    {D : letI := functionFieldAlgebra f; Place k X.functionField →₀ ℤ} {v : GenericFibre L}
    (hv : v ≠ 0) (hD : IsDivisorOf f L v D) {U : X.Opens} {s : Γ(L, U)} (hs : s ≠ 0) :
    letI := functionFieldAlgebra f
    L.sectionDegree f s = CurveField.degree D := by
  let _ := functionFieldAlgebra f
  have := isCurveField f
  have hU : Nonempty U := by
    by_contra h
    exact hs (TopCat.Presheaf.section_ext ⟨L.presheaf, L.isSheaf⟩ U s 0
      fun x hx ↦ (h ⟨⟨x, hx⟩⟩).elim)
  have hs' : toFibre L U s ≠ 0 := fun h ↦
    hs (toFibre_injective hL.hasFrames U (h.trans (map_zero _).symm))
  obtain ⟨h, hh⟩ := (finrank_eq_one_iff_of_nonzero' v hv).1 hL.finrank_eq_one (toFibre L U s)
  have hh0 : h ≠ 0 := fun h0 ↦ hs' (by rw [← hh, h0, zero_smul])
  have hE := hD.smul hL hv hh0
  rw [hh] at hE
  have key : ∀ P, L.orderAt s ((placeEquiv f).symm P : X) =
      CurveField.ord P h + D P := fun P ↦ by
    obtain ⟨y, rfl⟩ := (placeEquiv f).surjective P
    rw [Equiv.symm_apply_apply]
    obtain ⟨V, hy, t, ht⟩ := hL y.1
    have : Nonempty V := ⟨⟨_, hy⟩⟩
    obtain ⟨a, ha, hsa⟩ := exists_eq_smul_toFibre ht hs'
    rw [orderAt_eq_ord hL.hasFrames ht.isTrivializingSection_single hy ha hsa]
    exact (ord_toPlace f y a).trans (hE.ord_eq ht y hy ha hsa)
  rw [sectionDegree_eq_finsum_place f, finsum_congr key,
    finsum_add_distrib (CurveField.finite_setOf_ord_ne_zero h) D.hasFiniteSupport,
    CurveField.finsum_ord_eq_zero k h, zero_add]
  exact finsum_eq_sum_of_support_subset _ fun P hP ↦ by simpa using hP

end FurtherNotions
