/-
The chart of the circle times the sphere by the angle and the central projection.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.FibreDegree.Concentration
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# A chart of the circle times the sphere

The angle and the central projection of the sphere from its centre are coordinates of the circle
times the sphere near a point, in which the product of the form of the circle and the area form of
the sphere is the volume form times the cube of the height.

## Main results

* `FurtherProofs.ContactClass.integral_box_bump`: the mass of a bump in the coordinates.
* `FurtherProofs.ContactClass.det_frameDeriv_circleSphereChart`: the Jacobian of the coordinates
  of a map to the circle and a map to the sphere.
-/

open scoped Manifold ContDiff Topology Matrix Real
open Set Filter Manifold Matrix MeasureTheory Module SeibergWitten

noncomputable section

namespace FurtherProofs.ContactClass

/-- The derivative of a step from `0` to `1` integrates to one. -/
theorem integral_deriv_step {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) {δ : ℝ}
    (hS0 : ∀ t ≤ -δ, S t = 0) (hS1 : ∀ t, δ ≤ t → S t = 1) : ∫ t, deriv S t = 1 := by
  have hsupp : HasCompactSupport (deriv S) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -δ) (b := δ)) fun t ht => ?_
    rcases not_and_or.1 ht with h | h
    · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)), deriv_const]
      exact (gt_mem_nhds (not_le.1 h)).mono fun z hz => hS0 z hz.le
    · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)), deriv_const]
      exact (lt_mem_nhds (not_le.1 h)).mono fun z hz => hS1 z hz.le
  rw [integral_of_hasDerivAt_of_tendsto
    (fun t => (hS.differentiable (by simp) t).hasDerivAt)
    ((hS.continuous_deriv (by simp)).integrable_of_hasCompactSupport hsupp)
    (tendsto_const_nhds.congr' (EventuallyEq.symm
      ((eventually_le_atBot (-δ)).mono fun t ht => hS0 t ht)))
    (tendsto_const_nhds.congr' (EventuallyEq.symm
      ((eventually_ge_atTop δ).mono fun t ht => hS1 t ht))), sub_zero]

/-- The height over the centre of a point of the upper half sphere, from its central projection. -/
def centralHeight (s : ℝ) : ℝ := (√(1 + s))⁻¹

/-- A bump `G'` of the height, of total mass `G 1`, over the plane of the central projection. -/
theorem integral_radial {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) {z₀ : ℝ} (hz₀ : 0 < z₀)
    (hG0 : ∀ z ≤ z₀, G z = 0) :
    ∫ v : ℝ × ℝ, deriv G (centralHeight (v.1 ^ 2 + v.2 ^ 2)) *
      centralHeight (v.1 ^ 2 + v.2 ^ 2) ^ 3 = 2 * π * G 1 := by
  have hpos : ∀ r : ℝ, 0 < √(1 + r ^ 2) := fun r => Real.sqrt_pos.2 (by positivity)
  set q : ℝ → ℝ := fun r => r * (deriv G (centralHeight (r ^ 2)) * centralHeight (r ^ 2) ^ 3)
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun r => -G (centralHeight (r ^ 2))) (q r) r := by
    intro r _
    have h1 := (((hasDerivAt_pow 2 r).const_add 1).sqrt (by positivity)).inv (hpos r).ne'
    refine ((hG.differentiable (by simp) _).hasDerivAt.comp r h1).neg.congr_deriv ?_
    simp only [q, centralHeight, Pi.inv_apply]
    have := (hpos r).ne'
    have h2 := Real.sq_sqrt (show 0 ≤ 1 + r ^ 2 by positivity)
    field_simp
    push_cast
    ring
  have hlow : ∀ r : ℝ, z₀⁻¹ ≤ |r| → centralHeight (r ^ 2) < z₀ := fun r hr => by
    refine inv_lt_of_inv_lt₀ hz₀ (hr.trans_lt ?_)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg r) (by linarith)
  have hbig : ∀ r : ℝ, z₀⁻¹ ≤ |r| → q r = 0 ∧ -G (centralHeight (r ^ 2)) = 0 := fun r hr => by
    refine ⟨?_, by rw [hG0 _ (hlow r hr).le, neg_zero]⟩
    simp only [q]
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ))
      ((gt_mem_nhds (hlow r hr)).mono fun z hz => hG0 z hz.le), deriv_const, zero_mul, mul_zero]
  have hc : Continuous fun r : ℝ => centralHeight (r ^ 2) :=
    (by fun_prop : Continuous fun r : ℝ => √(1 + r ^ 2)).inv₀ fun r => (hpos r).ne'
  have hqc : Continuous q := continuous_id.mul
    (((hG.continuous_deriv (by simp)).comp hc).mul (hc.pow 3))
  have hline : ∫ r in Ioi 0, q r = 0 - -G (centralHeight (0 ^ 2)) :=
    integral_Ioi_of_hasDerivAt_of_tendsto (hG.continuous.comp hc).neg.continuousWithinAt hderiv
    (hqc.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc (a := -z₀⁻¹)
      (b := z₀⁻¹)) fun r hr => (hbig r (by
        rw [mem_Icc, ← abs_le, not_le] at hr
        exact hr.le)).1)).integrableOn
    (tendsto_const_nhds.congr' (EventuallyEq.symm ((eventually_ge_atTop z₀⁻¹).mono fun r hr =>
      (hbig r (hr.trans (le_abs_self r))).2)))
  have h1 : centralHeight ((0 : ℝ) ^ 2) = 1 := by simp [centralHeight]
  rw [← integral_comp_polarCoord_symm fun v : ℝ × ℝ => deriv G (centralHeight (v.1 ^ 2 + v.2 ^ 2)) *
    centralHeight (v.1 ^ 2 + v.2 ^ 2) ^ 3]
  have hpt : ∀ p : ℝ × ℝ, p.1 • (fun v : ℝ × ℝ => deriv G (centralHeight (v.1 ^ 2 + v.2 ^ 2)) *
      centralHeight (v.1 ^ 2 + v.2 ^ 2) ^ 3) (polarCoord.symm p) =
        q p.1 * (fun _ : ℝ => (1 : ℝ)) p.2 := fun p => by
    have h : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      linear_combination (p.1 ^ 2) * Real.cos_sq_add_sin_sq p.2
    simp only [polarCoord_symm_apply, smul_eq_mul, mul_one, h, q]
  simp only [hpt, polarCoord_target]
  rw [Measure.volume_eq_prod, setIntegral_prod_mul q (fun _ => (1 : ℝ)), hline, h1,
    setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]), smul_eq_mul]
  ring

/-- The bump of the circle times the sphere integrates to `4π` over space. -/
theorem integral_box_bump {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) {δ : ℝ}
    (hS0 : ∀ t ≤ -δ, S t = 0) (hS1 : ∀ t, δ ≤ t → S t = 1) {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    {z₀ : ℝ} (hz₀ : 0 < z₀) (hG0 : ∀ z ≤ z₀, G z = 0) :
    ∫ u : EuclideanSpace ℝ (Fin 3), deriv S (u 0) *
        (deriv G (centralHeight (u 1 ^ 2 + u 2 ^ 2)) * centralHeight (u 1 ^ 2 + u 2 ^ 2) ^ 3) =
      2 * π * G 1 := by
  set P : ℝ × ℝ → ℝ := fun v => deriv G (centralHeight (v.1 ^ 2 + v.2 ^ 2)) *
    centralHeight (v.1 ^ 2 + v.2 ^ 2) ^ 3
  have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp'
    (fun v : Fin 3 → ℝ => deriv S (v 0) * P (v 1, v 2))
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).integral_comp'
    (fun z : ℝ × (Fin 2 → ℝ) => deriv S z.1 * P (z.2 0, z.2 1))
  have h3 := (volume_preserving_finTwoArrow ℝ).integral_comp' (fun v : ℝ × ℝ => P v)
  simp only [MeasurableEquiv.finTwoArrow_apply] at h3
  refine h1.trans (h2.trans ?_)
  rw [Measure.volume_eq_prod, integral_prod_mul (deriv S) fun w : Fin 2 → ℝ => P (w 0, w 1),
    integral_deriv_step hS hS0 hS1, h3, integral_radial hG hz₀ hG0, one_mul]

/-! ### The chart -/

/-- In an orthonormal basis `a`, `p × a`, `p` the triple product of three vectors is the determinant
of their coordinates. -/
theorem det_coordinates {p a : Fin 3 → ℝ} (hp : p ⬝ᵥ p = 1) (ha : a ⬝ᵥ a = 1) (hpa : p ⬝ᵥ a = 0)
    (n X Y : Fin 3 → ℝ) :
    ((n ⬝ᵥ p) * (X ⬝ᵥ a) - (n ⬝ᵥ a) * (X ⬝ᵥ p)) * ((n ⬝ᵥ p) * (Y ⬝ᵥ (p ⨯₃ a)) -
        (n ⬝ᵥ (p ⨯₃ a)) * (Y ⬝ᵥ p)) - ((n ⬝ᵥ p) * (Y ⬝ᵥ a) - (n ⬝ᵥ a) * (Y ⬝ᵥ p)) *
      ((n ⬝ᵥ p) * (X ⬝ᵥ (p ⨯₃ a)) - (n ⬝ᵥ (p ⨯₃ a)) * (X ⬝ᵥ p)) =
    (n ⬝ᵥ p) * (n ⬝ᵥ (X ⨯₃ Y)) := by
  have h : (n ⬝ᵥ a) * ((X ⬝ᵥ (p ⨯₃ a)) * (Y ⬝ᵥ p) - (X ⬝ᵥ p) * (Y ⬝ᵥ (p ⨯₃ a))) +
      (n ⬝ᵥ (p ⨯₃ a)) * ((X ⬝ᵥ p) * (Y ⬝ᵥ a) - (X ⬝ᵥ a) * (Y ⬝ᵥ p)) +
      (n ⬝ᵥ p) * ((X ⬝ᵥ a) * (Y ⬝ᵥ (p ⨯₃ a)) - (X ⬝ᵥ (p ⨯₃ a)) * (Y ⬝ᵥ a)) =
        (n ⬝ᵥ (X ⨯₃ Y)) * ((p ⬝ᵥ p) * (a ⬝ᵥ a) - (p ⬝ᵥ a) ^ 2) := by
    simp [dotProduct, Fin.sum_univ_three, cross_apply]
    ring
  rw [hp, ha, hpa] at h
  linear_combination (n ⬝ᵥ p) * h

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The chart of the circle times the sphere by the angle and the central projection from the line
of `p`. -/
def circleSphereChart (w : M → ℂ) (n : M → Fin 3 → ℝ) (p a : Fin 3 → ℝ) (y : M) :
    EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![(w y).arg / (2 * π), (n y ⬝ᵥ a) * (n y ⬝ᵥ p)⁻¹,
    (n y ⬝ᵥ (p ⨯₃ a)) * (n y ⬝ᵥ p)⁻¹]

/-- The chart map is smooth off the cut and the equator, and its Jacobian along the frame is the
pairing divided by the cube of the height. -/
theorem det_frameDeriv_circleSphereChart {w : M → ℂ} (hw : ContMDiff I 𝓘(ℝ, ℂ) ∞ w)
    (hw1 : ∀ x, ‖w x‖ = 1) {n : M → Fin 3 → ℝ} (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    {p a : Fin 3 → ℝ} (hp : p ⬝ᵥ p = 1) (ha : a ⬝ᵥ a = 1) (hpa : p ⬝ᵥ a = 0) {x : M}
    (hx : w x ∈ Complex.slitPlane) (hz : n x ⬝ᵥ p ≠ 0) :
    ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (circleSphereChart w n p a) x ∧
      (n x ⬝ᵥ p) ^ 3 * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
          (fun i => frameDeriv e i (circleSphereChart w n p a) x) =
        ∑ k, angularForm I w x (fun _ => e k x) * areaComponent e n (k + 1) (k + 2) x := by
  obtain ⟨hs, hd⟩ := frameDeriv_arg (e := e) hw hw1 hx
  have hzp := contMDiff_dotProduct hn (contMDiff_const (c := p))
  have hzs : ∀ v : Fin 3 → ℝ, ContMDiffAt I 𝓘(ℝ) ∞ (fun y => (n y ⬝ᵥ v) * (n y ⬝ᵥ p)⁻¹) x :=
    fun v => (contMDiff_dotProduct hn contMDiff_const x).mul ((hzp x).inv₀ hz)
  have hFs : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (circleSphereChart w n p a) x := by
    refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contDiffAt).comp_contMDiffAt
      (contMDiffAt_pi_space.2 fun j => ?_)
    fin_cases j
    · exact hs
    · exact hzs a
    · exact hzs (p ⨯₃ a)
  refine ⟨hFs, ?_⟩
  have hnd : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) n x := (hn x).mdifferentiableAt (by simp)
  -- the derivatives of the coordinates
  have hdot : ∀ (v : Fin 3 → ℝ) i,
      frameDeriv e i (fun y => n y ⬝ᵥ v) x = frameDeriv e i n x ⬝ᵥ v := fun v i => by
    rw [frameDeriv_fun_dotProduct e i hnd (contMDiff_const.mdifferentiableAt (n := ∞) (by simp)),
      frameDeriv_fun_const, dotProduct_zero, zero_add]
  have hq : ∀ (v : Fin 3 → ℝ) i, (n x ⬝ᵥ p) ^ 2 *
      frameDeriv e i (fun y => (n y ⬝ᵥ v) * (n y ⬝ᵥ p)⁻¹) x =
        (n x ⬝ᵥ p) * (frameDeriv e i n x ⬝ᵥ v) - (n x ⬝ᵥ v) * (frameDeriv e i n x ⬝ᵥ p) :=
    fun v i => by
      have h := frameDeriv_fun_mul e i ((hzs v).mdifferentiableAt (by simp))
        ((hzp x).mdifferentiableAt (by simp))
      have hev : (fun y => (n y ⬝ᵥ v) * (n y ⬝ᵥ p)⁻¹ * (n y ⬝ᵥ p)) =ᶠ[𝓝 x] fun y => n y ⬝ᵥ v := by
        filter_upwards [hzp.continuous.continuousAt.eventually_ne hz] with y hy
        rw [inv_mul_cancel_right₀ hy]
      have h' : frameDeriv e i (fun y => (n y ⬝ᵥ v) * (n y ⬝ᵥ p)⁻¹ * (n y ⬝ᵥ p)) x =
          frameDeriv e i (fun y => n y ⬝ᵥ v) x :=
        congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) hev.mfderiv_eq
      rw [h', hdot, hdot] at h
      rw [h]
      field_simp
      ring
  have hcomp : ∀ i j, (frameDeriv e i (circleSphereChart w n p a) x) j =
      frameDeriv e i (fun y => circleSphereChart w n p a y j) x := fun i j =>
    (frameDeriv_clm_apply e i (EuclideanSpace.proj (𝕜 := ℝ) j)
      (hFs.mdifferentiableAt (by simp))).symm
  have hr0 : ∀ i, (frameDeriv e i (circleSphereChart w n p a) x) 0 =
      angularForm I w x (fun _ => e i x) := fun i => (hcomp i 0).trans (hd i)
  have hr1 := fun i => (congrArg ((n x ⬝ᵥ p) ^ 2 * ·) (hcomp i 1)).trans (hq a i)
  have hr2 := fun i => (congrArg ((n x ⬝ᵥ p) ^ 2 * ·) (hcomp i 2)).trans (hq (p ⨯₃ a) i)
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, hr0]
  simp only at hr1 hr2
  have h0 := det_coordinates hp ha hpa (n x) (frameDeriv e 1 n x) (frameDeriv e 2 n x)
  have h1 := det_coordinates hp ha hpa (n x) (frameDeriv e 2 n x) (frameDeriv e 0 n x)
  have h2 := det_coordinates hp ha hpa (n x) (frameDeriv e 0 n x) (frameDeriv e 1 n x)
  simp only [← hr1, ← hr2] at h0 h1 h2
  refine mul_left_cancel₀ hz ?_
  rw [Fin.sum_univ_three]
  change _ = (n x ⬝ᵥ p) * (_ * (n x ⬝ᵥ (frameDeriv e 1 n x ⨯₃ frameDeriv e 2 n x)) +
    _ * (n x ⬝ᵥ (frameDeriv e 2 n x ⨯₃ frameDeriv e 0 n x)) +
    _ * (n x ⬝ᵥ (frameDeriv e 0 n x ⨯₃ frameDeriv e 1 n x)))
  linear_combination angularForm I w x (fun _ => e 0 x) * h0 +
    angularForm I w x (fun _ => e 1 x) * h1 + angularForm I w x (fun _ => e 2 x) * h2

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The height over `p` from the chart. -/
theorem centralHeight_circleSphereChart {w : M → ℂ} {n : M → Fin 3 → ℝ} {x : M}
    (hn : n x ⬝ᵥ n x = 1) {p a : Fin 3 → ℝ} (hp : p ⬝ᵥ p = 1) (ha : a ⬝ᵥ a = 1)
    (hpa : p ⬝ᵥ a = 0) (hz : 0 < n x ⬝ᵥ p) :
    centralHeight (circleSphereChart w n p a x 1 ^ 2 + circleSphereChart w n p a x 2 ^ 2) =
      n x ⬝ᵥ p := by
  have h : (n x ⬝ᵥ a) ^ 2 + (n x ⬝ᵥ (p ⨯₃ a)) ^ 2 + (n x ⬝ᵥ p) ^ 2 = 1 := by
    linear_combination (norm := (simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring))
      hn + ((n x ⬝ᵥ n x) * (a ⬝ᵥ a) - (n x ⬝ᵥ a) ^ 2) * hp +
        ((n x ⬝ᵥ n x) - (n x ⬝ᵥ p) ^ 2) * ha +
        (2 * (n x ⬝ᵥ p) * (n x ⬝ᵥ a) - (n x ⬝ᵥ n x) * (p ⬝ᵥ a)) * hpa
  have h1 : 1 + (circleSphereChart w n p a x 1 ^ 2 + circleSphereChart w n p a x 2 ^ 2) =
      (n x ⬝ᵥ p)⁻¹ ^ 2 := by
    show 1 + (((n x ⬝ᵥ a) * (n x ⬝ᵥ p)⁻¹) ^ 2 + ((n x ⬝ᵥ (p ⨯₃ a)) * (n x ⬝ᵥ p)⁻¹) ^ 2) = _
    have := hz.ne'
    field_simp
    linarith
  rw [centralHeight, h1, Real.sqrt_sq (inv_pos.2 hz).le, inv_inv]

end FurtherProofs.ContactClass
