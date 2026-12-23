/-
The derivative of the density of homogeneous coordinates in the complex structure.
-/
import Canon.Lemmas.Manifold.Divergence.Determinant
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConeMap

/-!
# The derivative of the density in the complex structure

The symplectic form of the cone over the moduli space does not depend on the complex structure.  So
the density of homogeneous coordinates changes by the Jacobian determinants of the maps between the
coordinates, and its derivative is the divergence of the velocity of the coordinates.

## Main results

* `FurtherNotions.HitchinOperator.exists_hasFDerivAt_det`: the derivative of Jacobian determinants.
* `FurtherNotions.HitchinOperator.hasFDerivAt_coneDensity`: the derivative of the density.
-/

open FurtherTheory.Faithful Filter QuantumRep.SUn
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.HitchinOperator

section Jacobian

variable {T E : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The Jacobian determinants of a family of maps that contains the identity: their derivative is
the trace of the derivative of the velocity of the family. -/
theorem exists_hasFDerivAt_det [FiniteDimensional ℝ E] {F : T × E → E} {y : T} {z : E}
    (hF : ContDiffAt ℝ 2 F (y, z)) (h1 : (fun w => F (y, w)) =ᶠ[𝓝 z] id) : ∃ L : T →L[ℝ] ℝ,
      HasFDerivAt (fun y' => (fderiv ℝ (fun w => F (y', w)) z).det) L y ∧
        ∀ e, L e = LinearMap.trace ℝ E (fderiv ℝ (fun w => fderiv ℝ F (y, w) (e, 0)) z) := by
  set b := Module.finBasis ℝ E
  have hF' : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (y, z)) (y, z) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  set B := fderiv ℝ (fderiv ℝ F) (y, z)
  have hB : ∀ x x', B x x' = B x' x := hF.isSymmSndFDerivAt (by simp)
  have h2 : ∀ᶠ y' in 𝓝 y, DifferentiableAt ℝ F (y', z) :=
    (Continuous.prodMk_left z).continuousAt.eventually
      ((hF.eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp))
  have h3 := Manifold.hasFDerivAt_det_of_eq_one (y₀ := y)
    (A := fun y' => LinearMap.toMatrix b b (fderiv ℝ (fun w => F (y', w)) z).toLinearMap)
    (A' := fun i j => (b.coord i).toContinuousLinearMap.comp
      ((ContinuousLinearMap.apply ℝ E ((0, b j) : T × E)).comp
        (B.comp (ContinuousLinearMap.inl ℝ T E))))
    (fun i j => by
      refine ((b.coord i).toContinuousLinearMap.hasFDerivAt.comp y
        ((ContinuousLinearMap.apply ℝ E ((0, b j) : T × E)).hasFDerivAt.comp y
          (hF'.comp y (hasFDerivAt_prodMk_left y z)))).congr_of_eventuallyEq ?_
      filter_upwards [h2] with y' hy'
      rw [LinearMap.toMatrix_apply, HasFDerivAt.fderiv (f := fun w => F (y', w))
        (hy'.hasFDerivAt.comp z (hasFDerivAt_prodMk_right y' z))]
      rfl)
    (by
      rw [h1.fderiv_eq, fderiv_id]
      exact LinearMap.toMatrix_id b)
  refine ⟨_, h3.congr_of_eventuallyEq (.of_forall fun y' => (LinearMap.det_toMatrix b _).symm),
    fun e => ?_⟩
  have h4 : HasFDerivAt (fun w => fderiv ℝ F (y, w) (e, 0))
      ((ContinuousLinearMap.apply ℝ E ((e, 0) : T × E)).comp
        (B.comp (ContinuousLinearMap.inr ℝ T E))) z :=
    (ContinuousLinearMap.apply ℝ E ((e, 0) : T × E)).hasFDerivAt.comp z
      (hF'.comp z (hasFDerivAt_prodMk_right y z))
  rw [h4.fderiv, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  exact congrArg (fun u => b.repr u i) (hB _ _)

/-- The trace of the derivative of a vector field on `ℂ ^ m`. -/
theorem trace_fderiv_eq {m : ℕ} {W : (Fin m → ℂ) → Fin m → ℂ} {z : Fin m → ℂ}
    (hW : DifferentiableAt ℝ W z) : LinearMap.trace ℝ (Fin m → ℂ) (fderiv ℝ W z) =
      2 * (∑ a, dHol (Pi.single a 1) (fun w => W w a) z).re := by
  have h1 : ∀ a v, fderiv ℝ (fun w => W w a) z v = fderiv ℝ W z v a := fun a v => by
    rw [fderiv_apply hW]
    rfl
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basis fun _ : Fin m => Complex.basisOneI), Matrix.trace,
    Fintype.sum_sigma, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 : Complex.I • (Pi.single a 1 : Fin m → ℂ) = Pi.single a Complex.I := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  simp [LinearMap.toMatrix_apply, dHol, wirtinger, h1, h2]

end Jacobian

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {V : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}

/-- **The derivative of the density in the complex structure** is the divergence of the velocity of
the coordinates. -/
theorem hasFDerivAt_coneDensity (hF : IsHitchinFrame Q C V Z q) {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ V) (hm : moduliDim g n + 2 = 2 * m) (p : IrrTotal Q) :
    HasFDerivAt (fun y => coneDensity Z y (Q.projIrr p)) (∑ i, (2 * (∑ a, dHol (Pi.single a 1)
      (coneVelocity Z y i a) (Z y p.1)).re) • (EuclideanSpace.proj i : _ →L[ℝ] ℝ)) y := by
  have hFd : ContDiffAt ℝ ∞ (coneMap Z y) (y, Z y p.1) := by
    simpa using contDiffAt_coneMap hF hy hy one_ne_zero hm p
  have hFy : (fun w => coneMap Z y (y, w)) =ᶠ[𝓝 (Z y p.1)] id :=
    hF.eventually_frame hy hm (.of_forall fun p' a ha => coneMap_smul_frame hF hy hy ha p')
  have hD1 : (fderiv ℝ (fun w => coneMap Z y (y, w)) (Z y p.1)).det = 1 := by
    rw [hFy.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  obtain ⟨L, hL, hLe⟩ := exists_hasFDerivAt_det (hFd.of_le ENat.LEInfty.out) hFy
  have h1 : HasFDerivAt (fun y => coneDensity Z y (Q.projIrr p)) L y := by
    have h2 := (hL.log (by rw [hD1]; exact one_ne_zero)).const_add (coneDensity Z y (Q.projIrr p))
    rw [hD1, inv_one, one_smul] at h2
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hF.isOpen.mem_nhds hy] with y' hy'
    rw [← Real.log_abs, abs_det_fderiv_coneMap hF hy hy' hm, Real.log_exp, add_sub_cancel]
  -- the velocity of the maps between the coordinates
  have h2 : ∀ i, (fun w => fderiv ℝ (coneMap Z y) (y, w) (EuclideanSpace.single i 1, 0)) =ᶠ[𝓝
      (Z y p.1)] fun w a => coneVelocity Z y i a w := fun i => by
    refine hF.eventually_frame hy hm (.of_forall fun p' b hb => funext fun a => ?_)
    have h3 := ((contDiffAt_coneMap hF hy hy hb hm p').differentiableAt (by simp)).hasFDerivAt
    have h4 : HasFDerivAt (fun y' => coneMap Z y (y', b • Z y p'.1) a)
        (b • fderiv ℝ (fun y => Z y p'.1 a) y) y :=
      ((hF.hasFDerivAt_frame hy p' a).const_smul b).congr_of_eventuallyEq (eventually_of_mem
        (hF.isOpen.mem_nhds hy) fun y' hy' => congrFun (coneMap_smul_frame hF hy hy' hb p') a)
    have h5 := (hasFDerivAt_pi'.1 (HasFDerivAt.comp (f := fun y' => (y', b • Z y p'.1)) y h3
      (hasFDerivAt_prodMk_left y _)) a).unique h4
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ => L (EuclideanSpace.single i 1))
      h5).trans ?_
    beta_reduce
    rw [coneVelocity_smul hF hy hm i a hb, coneVelocity_frame hF hy hm, hF.frameVelocity_apply hy]
    rfl
  refine h1.congr_fderiv (ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (Fin N) ℝ).toBasis.ext fun i => ?_))
  have h3 := hLe (EuclideanSpace.single i 1)
  rw [(h2 i).fderiv_eq, trace_fderiv_eq (differentiableAt_pi.2 fun a =>
    differentiableAt_coneVelocity hF hy hm i a p)] at h3
  simp [h3]

end FurtherNotions.HitchinOperator

end
