/-
Changes of coordinates of a thickened disc, and where they have bijective differential.
-/
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.ThickDisc

/-!
# Changes of coordinates of a thickened disc

Radial changes of the first coordinate, changes of the second coordinate by a factor depending on
the first, the cone over a tube, and the inversion of four-space, are smooth off the axis and
have bijective differentials.

## Main results

* `Kirby.ExoticTrace.bijective_fderiv_radial`: a radial profile with non-zero derivative.
* `Kirby.ExoticTrace.bijective_fderiv_fibre`: a change in the fibres.
* `Kirby.ExoticTrace.bijective_fderiv_radialTube`: the cone over a tube.
* `Kirby.ExoticTrace.bijective_fderiv_inversion`: the inversion.
-/

open Set Metric Function Filter
open scoped Topology ContDiff Manifold InnerProductSpace

noncomputable section

namespace Kirby.ExoticTrace

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- An endomorphism of a finite-dimensional space with trivial kernel is bijective. -/
theorem bijective_of_forall_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [FiniteDimensional ℝ E] {L : E →L[ℝ] E} (h : ∀ v, L v = 0 → v = 0) :
    Bijective L :=
  have hi : Injective L.toLinearMap := (injective_iff_map_eq_zero _).2 h
  ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

/-- **A radial change of the first coordinate.**  It moves the point at radius `r` to radius
`h (r, b)`, where `b` is the second coordinate. -/
theorem bijective_fderiv_radial {h : ℝ × ℂ → ℝ} {q : ℂ × ℂ} (hq : q.1 ≠ 0)
    (hh : DifferentiableAt ℝ h (‖q.1‖, q.2)) (h0 : h (‖q.1‖, q.2) ≠ 0) {h' : ℝ}
    (hd : HasDerivAt (fun t => h (t, q.2)) h' ‖q.1‖) (hd0 : h' ≠ 0) :
    Bijective (fderiv ℝ (fun p : ℂ × ℂ => ((h (‖p.1‖, p.2) / ‖p.1‖) • p.1, p.2)) q) := by
  have hr : 0 < ‖q.1‖ := norm_pos_iff.2 hq
  set φ : ℂ × ℂ → ℝ := fun p => h (‖p.1‖, p.2) / ‖p.1‖
  have hn : DifferentiableAt ℝ (fun p : ℂ × ℂ => ‖p.1‖) q :=
    differentiableAt_fst.norm ℝ hq
  have hφ : DifferentiableAt ℝ φ q := by
    simp only [φ, div_eq_mul_inv]
    exact (DifferentiableAt.comp (g := h) (f := fun p : ℂ × ℂ => (‖p.1‖, p.2)) q hh
      (hn.prodMk differentiableAt_snd)).mul (hn.inv hr.ne')
  set D := fderiv ℝ φ q
  have hF : HasFDerivAt (fun p : ℂ × ℂ => (φ p • p.1, p.2))
      ((φ q • ContinuousLinearMap.fst ℝ ℂ ℂ + D.smulRight q.1).prod
        (ContinuousLinearMap.snd ℝ ℂ ℂ)) q :=
    ((hφ.hasFDerivAt.smul hasFDerivAt_fst).congr_fderiv rfl).prodMk hasFDerivAt_snd
  rw [hF.fderiv]
  have hray : φ q + D (q.1, 0) = h' := by
    have h1 : HasDerivAt (fun t : ℝ => t * φ (t • q.1, q.2)) (φ q + D (q.1, 0)) 1 := by
      have h2 : HasDerivAt (fun t : ℝ => φ (t • q.1, q.2)) (D (q.1, 0)) 1 :=
        hφ.hasFDerivAt.comp_hasDerivAt_of_eq 1 (by
          simpa using ((hasDerivAt_id (1 : ℝ)).smul_const q.1).prodMk
            (hasDerivAt_const (1 : ℝ) q.2)) (by simp)
      exact ((hasDerivAt_id (1 : ℝ)).mul h2).congr_deriv (by simp)
    refine h1.unique ?_
    have h3 : HasDerivAt (fun t : ℝ => h (t * ‖q.1‖, q.2) / ‖q.1‖) h' 1 := by
      simpa [mul_div_assoc, hr.ne'] using
        ((show HasDerivAt (fun t => h (t, q.2)) h' (1 * ‖q.1‖) by simpa using hd).comp (1 : ℝ)
          ((hasDerivAt_id (1 : ℝ)).mul_const ‖q.1‖)).div_const ‖q.1‖
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with t ht
    simp only [φ, norm_smul, Real.norm_of_nonneg ht.le]
    field_simp
  refine bijective_of_forall_eq_zero fun v hv => ?_
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.smulRight_apply, Prod.mk_eq_zero] at hv
  obtain ⟨hv1, hv2⟩ := hv
  have hφ0 : φ q ≠ 0 := div_ne_zero h0 hr.ne'
  set k := -(D v) / φ q with hk
  have hv1' : v.1 = k • q.1 := by
    rw [hk, neg_div, neg_smul, div_eq_inv_mul, ← smul_smul, ← smul_neg,
      show -(D v • q.1) = φ q • v.1 from (eq_neg_of_add_eq_zero_left hv1).symm,
      inv_smul_smul₀ hφ0]
  have hv' : v = k • (q.1, (0 : ℂ)) := Prod.ext (by simpa using hv1') (by simpa using hv2)
  have hk0 : k * (φ q + D (q.1, 0)) = 0 := by
    have e : D v = k * D (q.1, 0) := by rw [hv', map_smul, smul_eq_mul]
    have : k * φ q = -(D v) := by rw [hk]; field_simp
    linarith [mul_add k (φ q) (D (q.1, 0))]
  rw [hray, mul_eq_zero, or_iff_left hd0] at hk0
  rw [hv', hk0, zero_smul]

/-- **A change in the fibres**: the second coordinate is multiplied by a function of the first. -/
theorem bijective_fderiv_fibre {ν : ℂ → ℂ} {q : ℂ × ℂ} (hν : DifferentiableAt ℝ ν q.1)
    (h0 : ν q.1 ≠ 0) :
    Bijective (fderiv ℝ (fun p : ℂ × ℂ => (p.1, ν p.1 * p.2)) q) := by
  have hc : DifferentiableAt ℝ (fun p : ℂ × ℂ => ν p.1) q := hν.comp q differentiableAt_fst
  have hF : HasFDerivAt (fun p : ℂ × ℂ => (p.1, ν p.1 * p.2))
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod (ν q.1 • ContinuousLinearMap.snd ℝ ℂ ℂ +
        q.2 • (fderiv ℝ ν q.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) q :=
    hasFDerivAt_fst.prodMk ((hν.hasFDerivAt.comp q hasFDerivAt_fst).mul hasFDerivAt_snd)
  rw [hF.fderiv]
  refine bijective_of_forall_eq_zero fun v hv => ?_
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp,
    comp_apply, Prod.mk_eq_zero] at hv
  obtain ⟨hv1, hv2⟩ := hv
  rw [hv1, map_zero, smul_zero, add_zero, smul_eq_zero, or_iff_right h0] at hv2
  exact Prod.ext hv1 hv2

/-- The cone over a tube has bijective differential off the axis. -/
theorem bijective_fderiv_radialTube (T : Knot.Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) {q : ℂ × ℂ} (hq : q.1 ≠ 0) :
    Bijective (fderiv ℝ (radialTube T) q) := by
  set u : EuclideanSpace ℝ (Fin 4) := !₂[‖q.1‖, Complex.arg q.1, q.2.re, q.2.im] with hu
  set P : EuclideanSpace ℝ (Fin 4) → ℂ × ℂ :=
    fun v => (v 0 • Complex.exp ((v 1 : ℂ) * Complex.I), ⟨v 2, v 3⟩) with hP
  have hPu : P u = q := by
    refine Prod.ext ?_ (Complex.ext (by simp [hP, hu]) (by simp [hP, hu]))
    simp [hP, hu, Complex.norm_mul_exp_arg_mul_I]
  have hPd : DifferentiableAt ℝ P u := by
    have h2 : (fun v : EuclideanSpace ℝ (Fin 4) => (⟨v 2, v 3⟩ : ℂ)) =
        fun v => (toR4.symm v).2 := rfl
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).differentiableAt (x := u)
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).differentiableAt (x := u)
    have h01 := h0.smul ((Complex.ofRealCLM.differentiableAt.comp u h1).mul_const Complex.I).cexp
    refine h01.prodMk ?_
    rw [h2]
    exact toR4.symm.differentiableAt.snd
  have hd : DifferentiableAt ℝ (radialTube T) (P u) := by
    rw [hPu]
    exact (contDiffAt_radialTube T hq).differentiableAt (by simp)
  have hpos : 0 < u 0 := by simpa [hu] using hq
  have hcomp : T.cone 0 =ᶠ[𝓝 u] radialTube T ∘ P := by
    filter_upwards [(isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).mem_nhds hpos] with v hv
    change 0 < v 0 at hv
    show _ = radialTube T (v 0 • Complex.exp ((v 1 : ℂ) * Complex.I), _)
    rw [← Circle.coe_exp, radialTube_smul T hv, Knot.Tube.cone, tubePoint]
    congr 2
    exact tube_eq_of_circleExp_eq T (Circle.exp_arg _).symm _
  set A := (fderiv ℝ (radialTube T) q).comp (fderiv ℝ P u)
  have hA : HasFDerivAt (T.cone 0) A u := by
    have h := (hd.hasFDerivAt.comp u hPd.hasFDerivAt).congr_of_eventuallyEq hcomp
    simpa only [hPu] using h
  have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (A : _ →ₗ[ℝ] _) = T.coneJacobian 0 u := by
    ext i k
    have h := DFunLike.congr_fun
      (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp u hA).unique
        (T.hasFDerivAt_cone_apply 0 u i)) (EuclideanSpace.single k (1 : ℝ))
    simpa [LinearMap.toMatrix_apply, Pi.single_apply, Finset.sum_ite_eq'] using h
  have hdet : IsUnit (LinearMap.det (A : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _)) := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, hmat,
      T.det_coneJacobian, isUnit_iff_ne_zero]
    exact (mul_pos (pow_pos hpos 3)
      ((Knot.Tube.preservesOrientation_sphere_iff T).1 hT 0 _)).ne'
  have hs : Surjective (fderiv ℝ (radialTube T) q) := fun y => by
    obtain ⟨x, hx⟩ := (LinearMap.equivOfDetNeZero _ hdet.ne_zero).surjective y
    exact ⟨fderiv ℝ P u x, hx⟩
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2
    (show Surjective (fderiv ℝ (radialTube T) q).toLinearMap from hs), hs⟩
  exact toR4.toLinearEquiv.finrank_eq

/-- The inversion of four-space, followed by a homothety of ratio `s`. -/
def inversion (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (s / ‖x‖ ^ 2) • x

/-- The inversion of a multiple of a unit vector. -/
theorem inversion_smul (s : ℝ) {r : ℝ} {u : EuclideanSpace ℝ (Fin 4)} (hu : ‖u‖ = 1) :
    inversion s (r • u) = (s / r) • u := by
  rw [inversion, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, smul_smul]
  congr 1
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · field_simp

/-- The norm of an inverted vector. -/
theorem norm_inversion {s : ℝ} (hs : 0 ≤ s) (x : EuclideanSpace ℝ (Fin 4)) :
    ‖inversion s x‖ = s / ‖x‖ := by
  rw [inversion, norm_smul, Real.norm_of_nonneg (by positivity)]
  rcases eq_or_ne ‖x‖ 0 with h | h
  · simp [h]
  · field_simp

/-- The inversion is an involution. -/
theorem inversion_inversion {s : ℝ} (hs : 0 < s) (x : EuclideanSpace ℝ (Fin 4)) :
    inversion s (inversion s x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [inversion]
  · have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h := norm_inversion hs.le x
    rw [inversion, h, inversion, smul_smul]
    conv_rhs => rw [← one_smul ℝ x]
    congr 1
    field_simp

/-- The inversion is smooth off the origin. -/
theorem contDiffAt_inversion (s : ℝ) {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (inversion s) x := by
  have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  exact (contDiffAt_const.div (contDiff_norm_sq ℝ).contDiffAt hn).smul contDiffAt_id

/-- The inversion has bijective differential off the origin. -/
theorem bijective_fderiv_inversion {s : ℝ} (hs : 0 < s) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ≠ 0) : Bijective (fderiv ℝ (inversion s) x) := by
  have hy : inversion s x ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_inversion hs.le]
    exact div_ne_zero hs.ne' (norm_ne_zero_iff.2 hx)
  have h : fderiv ℝ (inversion s ∘ inversion s) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [show inversion s ∘ inversion s = id from funext (inversion_inversion hs), fderiv_id]
  rw [fderiv_comp x ((contDiffAt_inversion s hy).differentiableAt (by simp))
    ((contDiffAt_inversion s hx).differentiableAt (by simp))] at h
  have hi : Injective (fderiv ℝ (inversion s) x).toLinearMap :=
    LeftInverse.injective (g := fderiv ℝ (inversion s) (inversion s x)) fun v =>
      DFunLike.congr_fun h v
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

end Kirby.ExoticTrace

end
