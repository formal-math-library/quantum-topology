/-
Functions on the cylinder at another time and in a frame that turns.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.FramedLoop
import Canon.Lemmas.FloerApplications.Taubes.Systems.CylinderFunctions
import Canon.Lemmas.FloerApplications.Taubes.Systems.LineSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Isometries
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Functions on the cylinder in a turning frame

A function `k` of `s` and `t` with period one in `t` is read at another time `t` and in a frame that
turns. This is an isometry of the square integrable functions on the cylinder, and an isomorphism of
the functions of class `L²_1`.

## Main definitions

* `FarFloer.Taubes.turned θ u f`: the function `f` at another time and in a frame that turns.
* `FarFloer.Taubes.IsTurn θ u a b`: the isomorphisms `a` and `b` are this map.

## Main results

* `FarFloer.Taubes.exists_isTurn`: **the isomorphisms**.
* `FarFloer.Taubes.IsTurn.inner_eq`, `FarFloer.Taubes.IsTurn.apply_cylinderVector`,
  `FarFloer.Taubes.IsTurn.apply_jetsI`: their properties.
-/

open Complex EmbeddedContact EmbeddedContact.Ends Function Manifold MeasureTheory
open FurtherProofs.InstantonKnot
open scoped ComplexConjugate ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

theorem exists_exp_eq (w : Circle) : ∃ θ : ℝ, Circle.exp (2 * Real.pi * θ) = w := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
  exact ⟨θ / (2 * Real.pi), congrArg _ (mul_div_cancel₀ _ Real.two_pi_pos.ne')⟩

/-- Periodic functions at another time have the same integral over a period. -/
theorem integral_comp_add {f : ℝ → ℝ} (hf : Periodic f 1) (θ : ℝ) :
    ∫ t in (0 : ℝ)..1, f (t + θ) = ∫ t in (0 : ℝ)..1, f t := by
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm 1 θ,
    hf.intervalIntegral_add_eq θ 0, zero_add]

/-- Rotations keep the measure of the circle. -/
private theorem measurePreserving_mul (w : Circle) :
    MeasurePreserving (fun z => z * w) circleMetric.volume circleMetric.volume := by
  have hc : Continuous fun z : Circle => z * w := continuous_mul_const w
  refine ⟨hc.measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  obtain ⟨θ, rfl⟩ := exists_exp_eq w
  have h1 : Periodic (fun t : ℝ => f (Circle.exp (2 * Real.pi * t))) 1 := fun t => by
    simp only [mul_add, mul_one]
    rw [Circle.periodic_exp]
  rw [integral_map hc.aemeasurable f.continuous.aestronglyMeasurable,
    integral_circleMetric (f := fun z => f (z * _)) (f.continuous.comp hc),
    integral_circleMetric f.continuous, ← integral_comp_add h1 θ]
  simp only [← Circle.exp_add, ← mul_add]

/-- A point of the cylinder at another time. -/
private def turnPoint (w : Circle) (p : ℝ × Circle) : ℝ × Circle := (p.1, p.2 * w)

private theorem measurePreserving_turnPoint (w : Circle) : MeasurePreserving (turnPoint w)
    circleMetric.cylinder.volume circleMetric.cylinder.volume := by
  rw [circleMetric.volume_cylinder]
  exact (MeasurePreserving.id volume).prod (measurePreserving_mul w)

/-- The function `f` on the cylinder at another time and in a frame that turns. -/
def turned (θ : ℝ) (u : ℝ → ℂ) (f : ℝ × Circle → ℂ) (p : ℝ × Circle) : ℂ :=
  conj (u (arg p.2 / (2 * Real.pi))) * f (p.1, p.2 * Circle.exp (2 * Real.pi * θ))

variable {θ : ℝ} {u : ℝ → ℂ}

theorem turned_exp (hup : Periodic u 1) (f : ℝ × Circle → ℂ) (s t : ℝ) :
    turned θ u f (s, Circle.exp (2 * Real.pi * t)) =
      conj (u t) * f (s, Circle.exp (2 * Real.pi * (t + θ))) := by
  rw [turned, ← Circle.exp_add, ← mul_add]
  exact congrArg (conj · * _) (onCylinder_exp (f := fun q => u q.2) (fun _ => hup) s t)

theorem turned_ae_eq {f g : ℝ × Circle → ℂ} (h : f =ᵐ[circleMetric.cylinder.volume] g) :
    turned θ u f =ᵐ[circleMetric.cylinder.volume] turned θ u g :=
  ((measurePreserving_turnPoint _).quasiMeasurePreserving.ae_eq_comp h).mono fun _ hp =>
    congrArg (_ * ·) hp

private theorem turned_onCylinder {g : ℝ × ℝ → ℂ} (hup : Periodic u 1)
    (hg : ∀ s t, g (s, t + 1) = g (s, t)) :
    turned θ u (onCylinder g) = onCylinder fun q => conj (u q.2) * g (q.1, q.2 + θ) := by
  funext ⟨s, z⟩
  obtain ⟨t, rfl⟩ := exists_exp_eq z
  rw [turned_exp hup, onCylinder_exp hg, onCylinder_exp]
  intro s t
  simp only [hup t, add_right_comm t 1, hg]

/-- Smooth functions stay smooth. -/
theorem contMDiff_turned (hu : ContDiff ℝ ∞ u) (hup : Periodic u 1) {w : ℝ × Circle → ℂ}
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ w) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (turned θ u w) := by
  let g (q : ℝ × ℝ) : ℂ := w (q.1, Circle.exp (2 * Real.pi * q.2))
  have hg : ContDiff ℝ ∞ g := (isPeriodicField_comp_exp hw).smooth
  have hgp : ∀ s t, g (s, t + 1) = g (s, t) := (isPeriodicField_comp_exp hw).periodic
  have h2 : w = onCylinder g := by
    funext ⟨s, z⟩
    obtain ⟨t, rfl⟩ := exists_exp_eq z
    exact (onCylinder_exp hgp s t).symm
  rw [h2, turned_onCylinder hup hgp]
  refine contMDiff_onCylinder ((conjCLE.contDiff.comp (hu.comp contDiff_snd)).mul (hg.comp
    (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)))) fun s t => ?_
  simp only [hup t, add_right_comm t 1, hgp]

/-- The operator `∂/∂s + i ∂/∂t + A` on smooth functions. -/
private def smoothOperator (A : ℝ → ℂ →L[ℝ] ℂ) (w : ℝ × Circle → ℂ) (p : ℝ × Circle) : ℂ :=
  frameDeriv circleMetric.cylinder.frame 0 w p + I * frameDeriv circleMetric.cylinder.frame 1 w p +
    onCylinder (fun q => A q.2) p (w p)

private theorem smoothOperator_turned (hu : ContDiff ℝ ∞ u) (hup : Periodic u 1)
    (hu1 : ∀ t, ‖u t‖ = 1) {A : ℝ → ℂ →L[ℝ] ℂ} (hA : Periodic A 1) {w : ℝ × Circle → ℂ}
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ w) :
    smoothOperator (framedLoop 1 θ u A) (turned θ u w) = turned θ u (smoothOperator A w) := by
  funext ⟨s, z⟩
  obtain ⟨t, rfl⟩ := exists_exp_eq z
  rw [turned_exp hup, smoothOperator, smoothOperator,
    ← cylinderOperator_comp_exp (a := fun q => framedLoop 1 θ u A q.2)
      (contMDiff_turned hu hup hw) fun _ => periodic_framedLoop hup hA θ,
    ← cylinderOperator_comp_exp (a := fun q => A q.2) hw fun _ => hA]
  have h1 := (isPeriodicField_comp_exp hw).smooth
  simp only [turned_exp hup]
  set f := fun s t => w (s, Circle.exp (2 * Real.pi * t))
  have h2 : HasDerivAt (fun s => conj (u t) * f s (t + θ))
      (conj (u t) * deriv (fun s => f s (t + θ)) s) s :=
    ((h1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s).hasDerivAt.const_mul
      _
  have h3 := I_mul_deriv_add_framedLoop (hu.differentiable (by simp)) hu1 (f := f s)
    ((h1.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) A θ t
  change deriv (fun s => conj (u t) * f s (t + θ)) s + _ + _ = _
  rw [h2.deriv, add_assoc]
  refine (congrArg (_ + ·) h3).trans ?_
  rw [← mul_add, ← add_assoc]
  rfl

variable (θ u) in
/-- The isomorphisms `a` of the functions of class `L²_1` and `b` of the square integrable functions
read functions at another time and in a frame that turns. -/
structure IsTurn (a : CylinderSobolev ≃L[ℝ] CylinderSobolev)
    (b : CylinderSquare ≃L[ℝ] CylinderSquare) : Prop where
  jetValue_eq (K : CylinderSobolev) :
    (MetricBundle.trivial circleMetric.cylinder ℂ).jetValue (a K) =
      b ((MetricBundle.trivial circleMetric.cylinder ℂ).jetValue K)
  ae_eq (f : CylinderSquare) : b f =ᵐ[circleMetric.cylinder.volume] turned θ u f

/-- The isomorphism of the square integrable functions. -/
private theorem exists_turnLp (hu : Continuous u) (hu1 : ∀ t, ‖u t‖ = 1) (θ : ℝ) :
    ∃ b : CylinderSquare ≃L[ℝ] CylinderSquare,
      ∀ f, b f =ᵐ[circleMetric.cylinder.volume] turned θ u f := by
  let R (w : Circle) : CylinderSquare →ₗᵢ[ℝ] CylinderSquare :=
    Lp.compMeasurePreservingₗᵢ ℝ (turnPoint w) (measurePreserving_turnPoint w)
  have hR (w : Circle) (f : CylinderSquare) :
      R w f =ᵐ[circleMetric.cylinder.volume] fun p => f (turnPoint w p) :=
    Lp.coeFn_compMeasurePreserving f (measurePreserving_turnPoint w)
  have hR' {w w' : Circle} (h : w * w' = 1) (f : CylinderSquare) : R w (R w' f) = f := by
    refine Lp.ext ?_
    filter_upwards [hR w (R w' f),
      (measurePreserving_turnPoint w).quasiMeasurePreserving.ae (hR w' f)] with p h1 h2
    rw [h1, h2, turnPoint, turnPoint, mul_assoc, h, mul_one]
  obtain ⟨Φ, hΦ⟩ := exists_lpEquiv_of_isometry (U := fun p : ℝ × Circle => rotation
    ⟨conj (u (arg p.2 / (2 * Real.pi))), mem_sphere_zero_iff_norm.2 (by simp [hu1])⟩)
      circleMetric.cylinder.volume fun p => by
        have h1 : Continuous fun z : Circle => (z : ℂ) := continuous_induced_dom
        exact (((continuous_conj.comp hu).measurable.comp ((measurable_arg.comp
          (h1.measurable.comp measurable_snd)).div_const _)).mul_const p).stronglyMeasurable
  set w := Circle.exp (2 * Real.pi * θ) with hw
  refine ⟨(ContinuousLinearEquiv.equivOfInverse (R w).toContinuousLinearMap
    (R w⁻¹).toContinuousLinearMap (hR' (inv_mul_cancel w)) (hR' (mul_inv_cancel w))).trans Φ,
      fun f => ?_⟩
  filter_upwards [hΦ (R w f), hR w f] with p h1 h2
  exact h1.trans (congrArg (_ * ·) h2)

private theorem memLp_loop {A : ℝ → ℂ →L[ℝ] ℂ} (hA : IsSymmetricLoop A) :
    MemLp (onCylinder fun q => A q.2) ∞ circleMetric.cylinder.volume := by
  have h1 : Continuous fun p : ℝ × ℝ => A p.2 := hA.contDiff.continuous.comp continuous_snd
  obtain ⟨C, hC⟩ := exists_forall_norm_le_of_ends (R := 0) h1 (fun _ => hA.periodic)
    (fun _ _ _ => rfl) fun _ _ _ => rfl
  exact memLp_top_of_bound (aestronglyMeasurable_onCylinder h1) C (.of_forall fun _ => hC _)

/-- The operator on smooth functions of class `L²_1`. -/
private theorem periodicMap_ae_eq {A : ℝ → ℂ →L[ℝ] ℂ} (hA : IsSymmetricLoop A)
    {K : CylinderSobolev} {w : ℝ × Circle → ℂ}
    (hK : (MetricBundle.trivial circleMetric.cylinder ℂ).IsJet K.1 w) :
    periodicMap (fun q => A q.2) K =ᵐ[circleMetric.cylinder.volume] smoothOperator A w := by
  filter_upwards [coeFn_periodicMap (memLp_loop hA) K, hK.coeFn_diracOperator ![.id ℝ ℂ, mulI],
    hK.fst_ae_eq] with p h6 h7 h8
  rw [h6, h7, Fin.sum_univ_two, MetricBundle.deriv_trivial, MetricBundle.deriv_trivial]
  exact congrArg (fun z => _ + onCylinder (fun q => A q.2) p z) h8

/-- **The isomorphisms** which read functions at another time and in a frame that turns. -/
theorem exists_isTurn (hu : ContDiff ℝ ∞ u) (hup : Periodic u 1) (hu1 : ∀ t, ‖u t‖ = 1) (θ : ℝ)
    {A : ℝ → ℂ →L[ℝ] ℂ} (hA : IsSymmetricLoop A) (hA' : IsSymmetricLoop (framedLoop 1 θ u A))
    (hi : (periodicMap fun p => A p.2).IsInvertible)
    (hi' : (periodicMap fun p => framedLoop 1 θ u A p.2).IsInvertible) :
    ∃ a b, IsTurn θ u a b ∧ ∀ K,
      periodicMap (fun p => framedLoop 1 θ u A p.2) (a K) = b (periodicMap (fun p => A p.2) K) := by
  obtain ⟨b, hb⟩ := exists_turnLp hu.continuous hu1 θ
  obtain ⟨e, he⟩ := hi
  obtain ⟨e', he'⟩ := hi'
  rw [← he, ← he']
  refine ⟨e.trans (b.trans e'.symm), b, ⟨MetricBundle.jets_induction (isClosed_eq (by fun_prop)
    (by fun_prop)) fun K w _ hK => ?_, hb⟩, fun K => e'.apply_symm_apply _⟩
  have hw := MetricBundle.isSmooth_trivial.1 hK.isSmooth
  have h1 : e K =ᵐ[circleMetric.cylinder.volume] smoothOperator A w := by
    have h1 : e K = periodicMap (fun p => A p.2) K := DFunLike.congr_fun he K
    exact h1 ▸ periodicMap_ae_eq hA hK
  have h2 := (hb _).trans (turned_ae_eq hK.fst_ae_eq)
  have h3 := (hb _).trans (turned_ae_eq h1)
  obtain ⟨K', h5, h6⟩ := exists_periodicMap_eq (contMDiff_turned hu hup hw) (memLp_loop hA')
    ((Lp.memLp _).ae_eq h2) ((Lp.memLp _).ae_eq h3)
      (congrFun (smoothOperator_turned hu hup hu1 hA.periodic hw))
  have h7 : e' K' = b (e K) := (DFunLike.congr_fun he' K').trans (h6.trans
    (Lp.ext ((MemLp.coeFn_toLp _).trans h3.symm)))
  have h8 : e'.symm (b (e K)) = K' := e'.symm_apply_eq.2 h7.symm
  exact (congrArg _ h8).trans (h5.trans (Lp.ext ((MemLp.coeFn_toLp _).trans h2.symm)))

/-- Functions are determined by these images. -/
private theorem ae_eq_of_turned_ae_eq (hu1 : ∀ t, ‖u t‖ = 1) {f g : ℝ × Circle → ℂ}
    (h : turned θ u f =ᵐ[circleMetric.cylinder.volume] turned θ u g) :
    f =ᵐ[circleMetric.cylinder.volume] g := by
  set w := Circle.exp (2 * Real.pi * θ) with hw
  filter_upwards [(measurePreserving_turnPoint w⁻¹).quasiMeasurePreserving.ae h] with p hp
  rw [turned, turned, ← hw, turnPoint, inv_mul_cancel_right] at hp
  exact mul_left_cancel₀ (norm_ne_zero_iff.1 (by simp [hu1])) hp

namespace IsTurn

variable {a : CylinderSobolev ≃L[ℝ] CylinderSobolev} {b : CylinderSquare ≃L[ℝ] CylinderSquare}
  (h : IsTurn θ u a b)

include h

theorem apply_cylinderVector (hup : Periodic u 1) (hu1 : ∀ t, ‖u t‖ = 1) {f : ℝ × ℝ → ℂ}
    (hf : ∀ s t, f (s, t + 1) = f (s, t)) :
    b (cylinderVector f) = cylinderVector fun p => conj (u p.2) * f (p.1, p.2 + θ) := by
  have h1 := turned_onCylinder (θ := θ) hup hf
  by_cases hm : MemLp (onCylinder f) 2 circleMetric.cylinder.volume
  · have h2 := (h.ae_eq hm.toLp).trans (turned_ae_eq hm.coeFn_toLp)
    rw [h1] at h2
    rw [cylinderVector, cylinderVector, dif_pos hm, dif_pos ((Lp.memLp _).ae_eq h2)]
    exact Lp.ext (h2.trans (MemLp.coeFn_toLp _).symm)
  · have h' : ¬MemLp (onCylinder fun p => conj (u p.2) * f (p.1, p.2 + θ)) 2
        circleMetric.cylinder.volume := fun h' => hm ((Lp.memLp (b.symm h'.toLp)).ae_eq
      (ae_eq_of_turned_ae_eq hu1 ((h.ae_eq _).symm.trans (by
        rw [b.apply_symm_apply, h1]
        exact h'.coeFn_toLp))))
    rw [cylinderVector, cylinderVector, dif_neg hm, dif_neg h', map_zero]

/-- Inner products are kept. -/
theorem inner_eq (hu1 : ∀ t, ‖u t‖ = 1) (f g : CylinderSquare) : ⟪b f, b g⟫ = ⟪f, g⟫ := by
  set w := Circle.exp (2 * Real.pi * θ) with hw
  have h1 : MeasurableEmbedding (turnPoint w) :=
    ((Homeomorph.refl ℝ).prodCongr (Homeomorph.mulRight w)).measurableEmbedding
  rw [L2.inner_def, L2.inner_def,
    ← (measurePreserving_turnPoint w).integral_comp h1 fun p => ⟪f p, g p⟫]
  refine integral_congr_ae ?_
  filter_upwards [h.ae_eq f, h.ae_eq g] with p h2 h3
  have h4 (z x y : ℂ) (hz : ‖z‖ = 1) : ⟪z * x, z * y⟫ = ⟪x, y⟫ := by
    have h5 : z * conj z = 1 := by simp [mul_conj', hz]
    rw [Complex.inner, Complex.inner, map_mul]
    congr 1
    linear_combination y * conj x * h5
  rw [h2, h3]
  exact h4 _ _ _ (by simp [hu1])

/-- Multiplication by `i` is kept. -/
theorem apply_squareI (f : CylinderSquare) : b (squareI circleMetric.cylinder f) =
    squareI circleMetric.cylinder (b f) := by
  refine Lp.ext ?_
  filter_upwards [(h.ae_eq _).trans (turned_ae_eq (squareI_apply f)), h.ae_eq f,
    squareI_apply (b f)] with p h1 h2 h3
  rw [h1, h3, h2]
  exact mul_left_comm _ _ _

theorem apply_jetsI (K : CylinderSobolev) :
    a (jetsI circleMetric.cylinder K) = jetsI circleMetric.cylinder (a K) := by
  refine (MetricBundle.trivial circleMetric.cylinder ℂ).injective_jetValue ?_
  rw [h.jetValue_eq, jetValue_jetsI, jetValue_jetsI, h.jetValue_eq, h.apply_squareI]

/-- The isomorphisms do not depend on the time `s`. -/
theorem isCarriedAlong : IsCarriedAlong a b
    (fun p => (p.1, p.2 * Circle.exp (2 * Real.pi * θ)))
    (fun p => conj (u (arg p.2 / (2 * Real.pi))) • ContinuousLinearMap.id ℝ ℂ)
    fun p => conj (u (arg p.2 / (2 * Real.pi))) • ContinuousLinearMap.id ℝ ℂ :=
  ⟨(measurePreserving_turnPoint _).quasiMeasurePreserving.tendsto_ae, fun K =>
    h.jetValue_eq K ▸ h.ae_eq _, h.ae_eq⟩

end IsTurn

end FarFloer.Taubes
