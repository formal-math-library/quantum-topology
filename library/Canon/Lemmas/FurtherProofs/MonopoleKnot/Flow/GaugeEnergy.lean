/-
The Chern-Simons-Dirac functional under gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Functional

/-!
# The functional and gauge transformations

A gauge transformation `g` of a closed three-manifold changes the Chern-Simons-Dirac functional by
half of the integral of `g⁻¹ dg ∧ F`, with `F` the curvature of the base connection on the
determinant line: the term of the spinor and the curvature are unchanged, and the closed form
`g⁻¹ dg` pairs with the curvatures of all connections in one way.

## Main results

* `FurtherProofs.MonopoleKnot.chernSimonsDirac_gaugeField`: the functional of the transform.
-/

open Set MeasureTheory Manifold MonopoleFloer SeibergWitten
open scoped Manifold ContDiff RealInnerProductSpace Quaternion ComplexConjugate

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) {x : MonopoleFloer.Field Y}

/-- The density of the Chern-Simons-Dirac functional at the pair `(a, Φ)`. -/
def functionalDensity (x : MonopoleFloer.Field Y) (y : Y) : ℝ :=
  1 / 2 * ⟪x.2 y, diracOperator he u x.1 x.2 y⟫ +
    1 / 8 * ∑ k, x.1 y k * (starCurvature he u x.1 y k + starCurvature he u 0 y k)

/-- The density in terms of jets. -/
theorem functionalDensity_eq (hx : IsSmoothField x) (y : Y) :
    functionalDensity he u x y =
      -(1 / 8) * chernSimonsDiracDensity he u 0 y (doubledJet e x y) := by
  have h0 : (fun i j : Fin 3 => frameDeriv e i (fun z : Y => (0 : Y → Fin 3 → ℝ) z j) y) = 0 :=
    funext fun i => funext fun j => frameDeriv_fun_const e i (0 : ℝ) y
  have hi : ∀ φ ψ : ℍ[ℝ], (spinorInner (direction he u y) φ ψ).re = ⟪φ, ψ⟫ := fun φ ψ => by
    rw [Quaternion.inner_def]
    simp [spinorInner]
  have hs := dirac_smul he u y (x.1 y) 2 (x.2 y) fun i => frameDeriv e i x.2 y
  simp only [doubledJet_eq hx, chernSimonsDiracDensity, hi]
  rw [show (fun i => (2 : ℝ) • frameDeriv e i x.2 y) = (2 : ℝ) • fun i => frameDeriv e i x.2 y
    from rfl, hs]
  simp only [functionalDensity, diracOperator, starCurvature, h0, inner_neg_right,
    real_inner_smul_left, real_inner_smul_right, Fin.sum_univ_three]
  simp
  ring

/-- Closed forms do not change the curvature. -/
theorem starCurvature_add {a b : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hc : ∀ i j y, frameDeriv e i (fun z => b z j) y - frameDeriv e j (fun z => b z i) y =
      ∑ k, structureFunction he i j k y * b y k) :
    starCurvature he u (a + b) = starCurvature he u a := by
  funext y k
  have hd : ∀ i j, frameDeriv e i (fun z => a z j + b z j) y =
      frameDeriv e i (fun z => a z j) y + frameDeriv e i (fun z => b z j) y := fun i j =>
    frameDeriv_fun_add e i ((contMDiff_pi_space.1 ha j).mdifferentiableAt (by simp))
      ((contMDiff_pi_space.1 hb j).mdifferentiableAt (by simp))
  have h := hc (k + 1) (k + 2) y
  simp only [starCurvature, curvature, Pi.add_apply, hd, Fin.sum_univ_three] at h ⊢
  linear_combination h

/-- The curvature of a smooth connection is continuous. -/
private theorem continuous_curvature (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (k : Fin 3) :
    Continuous fun y => starCurvature he u a y k :=
  (contMDiff_starCurvature_family (P := ℝ) he hn (z := fun _ => (a, 0))
    ⟨contMDiff_family_of_point ha, contMDiff_const⟩ k).continuous.comp (by fun_prop : Continuous
      fun y : Y => ((0 : ℝ), y))

/-- The density of the functional is integrable. -/
theorem integrable_functionalDensity [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hx : IsSmoothField x) : Integrable (functionalDensity he u x) (frameVolume e) := by
  have h := (isSmoothField_gradient he hn hx).2.continuous
  simp only [gradient, Pi.zero_apply, Prod.snd_zero, add_zero] at h
  have hF0 := continuous_curvature he u hn (a := 0) contMDiff_const
  have hFx := continuous_curvature he u hn hx.1
  exact integrable_frameVolume he ((continuous_const.mul (hx.2.continuous.inner h)).add
    (continuous_const.mul (continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp hx.1.continuous).mul ((hFx k).add (hF0 k)))))

variable [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y] {g : Y → ℂ}

omit [T2Space Y] [CompactSpace Y] in
/-- The functional as the integral of its density. -/
theorem chernSimonsDirac_eq (hx : IsSmoothField x) :
    chernSimonsDirac he u x = ∫ y, functionalDensity he u x y ∂frameVolume e := by
  rw [chernSimonsDirac, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y => (functionalDensity_eq he u hx y).symm)

/-- The form of a gauge transformation pairs with the curvatures of all connections in one way. -/
theorem integral_gaugeForm (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hg : g ∈ gaugeGroup Y)
    {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) :
    ∫ y, ∑ k, (conj (g y) * frameDeriv e k g y).im * starCurvature he u a y k ∂frameVolume e =
      ∫ y, ∑ k, (conj (g y) * frameDeriv e k g y).im * starCurvature he u 0 y k ∂frameVolume e := by
  have hn := contMDiff_direction he u hu hu0
  set t : Y → Fin 3 → ℝ := fun y k => (conj (g y) * frameDeriv e k g y).im with ht
  have hts : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ t := contMDiff_pi_space.2 fun k =>
    Complex.imCLM.contMDiff.comp (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hg.1)
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hg.1))
  have hcl : ∀ s : ℝ, starCurvature he u (a + s • t) = starCurvature he u a := fun s =>
    starCurvature_add he u ha ((s • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hts)
      fun i j y => by
        have hd : ∀ i j, frameDeriv e i (fun z => s * t z j) y =
            s * frameDeriv e i (fun z => t z j) y := fun i j =>
          frameDeriv_clm_apply e i (s • ContinuousLinearMap.id ℝ ℝ)
            ((contMDiff_pi_space.1 hts j).mdifferentiableAt (by simp))
        have h := frameDeriv_im_conj_mul_frameDeriv_sub he hg.1 hg.2 i j y
        simp only [Pi.smul_apply, smul_eq_mul, hd, ← mul_sub]
        rw [show frameDeriv e i (fun z => t z j) y - frameDeriv e j (fun z => t z i) y = _ from h,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
  have hFc := continuous_curvature he u hn ha
  have hF0 := continuous_curvature he u hn (a := 0) contMDiff_const
  have htc : ∀ k, Continuous fun y => t y k := fun k => (continuous_apply k).comp hts.continuous
  have hac : ∀ k, Continuous fun y => a y k := fun k => (continuous_apply k).comp ha.continuous
  have iF : Integrable (fun y => ∑ k, t y k * starCurvature he u a y k) (frameVolume e) :=
    integrable_frameVolume he (continuous_finsetSum _ fun k _ => (htc k).mul (hFc k))
  have i0 : Integrable (fun y => ∑ k, t y k * starCurvature he u 0 y k) (frameVolume e) :=
    integrable_frameVolume he (continuous_finsetSum _ fun k _ => (htc k).mul (hF0 k))
  have iA : Integrable (fun y => ∑ k, a y k * (starCurvature he u a y k + starCurvature he u 0 y k))
      (frameVolume e) :=
    integrable_frameVolume he (continuous_finsetSum _ fun k _ => (hac k).mul ((hFc k).add (hF0 k)))
  have key := isGradientOf_chernSimonsDirac he u hu hu0 (a, 0) (t, 0) ⟨ha, contMDiff_const⟩
    ⟨hts, contMDiff_const⟩
  have hl : ∀ s : ℝ, chernSimonsDirac he u ((a, 0) + s • (t, 0)) =
      1 / 8 * ∫ y, ∑ k, a y k * (starCurvature he u a y k + starCurvature he u 0 y k)
          ∂frameVolume e +
        s * (1 / 8 * (∫ y, ∑ k, t y k * starCurvature he u a y k ∂frameVolume e +
          ∫ y, ∑ k, t y k * starCurvature he u 0 y k ∂frameVolume e)) := fun s => by
    have h5 := integral_add (iA.const_mul (1 / 8)) (((iF.add i0).const_mul (1 / 8)).const_mul s)
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_add' iF i0] at h5
    have h1 : ((a, 0) + s • (t, 0) : MonopoleFloer.Field Y) = (a + s • t, 0) := by simp
    rw [← h5, h1, chernSimonsDirac_eq he u ⟨ha.add
      ((s • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hts), contMDiff_const⟩]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [functionalDensity, hcl, Pi.zero_apply, inner_zero_left, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Fin.sum_univ_three]
    ring
  have h2 := ((hasDerivAt_id (0 : ℝ)).mul_const (1 / 8 *
    (∫ y, ∑ k, t y k * starCurvature he u a y k ∂frameVolume e +
      ∫ y, ∑ k, t y k * starCurvature he u 0 y k ∂frameVolume e))).const_add (1 / 8 *
        ∫ y, ∑ k, a y k * (starCurvature he u a y k + starCurvature he u 0 y k) ∂frameVolume e)
  have h3 := key.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall hl))
  have h4 : fieldInner e (gradient he u (fun _ => 0) (a, 0)) (t, 0) =
      1 / 4 * ∫ y, ∑ k, t y k * starCurvature he u a y k ∂frameVolume e := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hq : ∀ k : Fin 3, (quadratic (direction he u y) 0 (Pi.single k 1)).im = 0 := fun k => by
      rw [im_quadratic_eq_cliffordCLM]
      simp
    simp only [gradient, Pi.zero_apply, inner_zero_right, hq, mul_zero, sub_zero, Prod.fst_zero,
      add_zero, zero_add]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => mul_comm _ _)
  rw [h4] at h3
  linarith

/-- **The functional of a gauge transform**: the difference is the pairing of the form of the gauge
transformation with the curvature of the base connection. -/
theorem chernSimonsDirac_gaugeField
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hg : g ∈ gaugeGroup Y)
    (hx : IsSmoothField x) :
    chernSimonsDirac he u (gaugeField he u g x) = chernSimonsDirac he u x - 1 / 2 *
      ∫ y, ∑ k, (conj (g y) * frameDeriv e k g y).im * starCurvature he u 0 y k ∂frameVolume e := by
  have hn := contMDiff_direction he u hu hu0
  have h0 : turnField he u g 0 = 0 := Prod.ext rfl (funext fun y => by simp [turnField, spinorSMul])
  have hx' : IsSmoothField (x.1, (0 : Y → ℍ[ℝ])) := ⟨hx.1, contMDiff_const⟩
  have h1 := gradient_gaugeField_of_equivariant hu0 hn hg (q := fun _ => 0) hx h0.symm
  have h2 := gradient_gaugeField_of_equivariant hu0 hn hg (q := fun _ => 0) hx' h0.symm
  have hF : starCurvature he u (gaugeField he u g x).1 = starCurvature he u x.1 := by
    funext y k
    have hq : ∀ v, (quadratic (direction he u y) 0 v).im = 0 := fun v => by
      simp [quadratic, spinorInner, clifford]
    have h3 := congrFun (congrFun (congrArg Prod.fst h2) y) k
    have h4 : (gaugeField he u g (x.1, 0)).2 y = 0 := by simp [gaugeField, spinorSMul]
    simp only [gradient, turnField, h4, Pi.zero_apply, hq, mul_zero, sub_zero, Prod.fst_zero,
      add_zero] at h3
    exact h3
  have hD : ∀ y, diracOperator he u (gaugeField he u g x).1 (gaugeField he u g x).2 y =
      spinorSMul (direction he u y) (g y) (diracOperator he u x.1 x.2 y) := fun y => by
    have h3 := congrFun (congrArg Prod.snd h1) y
    simp only [gradient, turnField, Pi.zero_apply, Prod.snd_zero, add_zero] at h3
    exact h3
  have hd : ∀ y, functionalDensity he u (gaugeField he u g x) y = functionalDensity he u x y -
      1 / 4 * (∑ k, (conj (g y) * frameDeriv e k g y).im * starCurvature he u x.1 y k +
        ∑ k, (conj (g y) * frameDeriv e k g y).im * starCurvature he u 0 y k) := fun y => by
    have h3 : ∀ k, (gaugeField he u g x).1 y k =
        x.1 y k - 2 * (conj (g y) * frameDeriv e k g y).im := fun k => by
      rw [← inv_eq_conj hg]
      rfl
    simp only [functionalDensity, hF, hD, h3, Fin.sum_univ_three]
    rw [show (gaugeField he u g x).2 y = spinorSMul (direction he u y) (g y) (x.2 y) from rfl,
      inner_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) (hg.2 y)]
    ring
  have hF0 := continuous_curvature he u hn (a := 0) contMDiff_const
  have hFx := continuous_curvature he u hn hx.1
  have ht : ∀ k, Continuous fun y => (conj (g y) * frameDeriv e k g y).im := fun k =>
    Complex.continuous_im.comp ((Complex.continuous_conj.comp hg.1.continuous).mul
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hg.1).continuous)
  have i1 : Integrable (fun y => ∑ k, (conj (g y) * frameDeriv e k g y).im *
      starCurvature he u x.1 y k) (frameVolume e) :=
    integrable_frameVolume he (continuous_finsetSum _ fun k _ => (ht k).mul (hFx k))
  have i0 : Integrable (fun y => ∑ k, (conj (g y) * frameDeriv e k g y).im *
      starCurvature he u 0 y k) (frameVolume e) :=
    integrable_frameVolume he (continuous_finsetSum _ fun k _ => (ht k).mul (hF0 k))
  have h5 := integral_sub (integrable_functionalDensity he u hn hx) ((i1.add i0).const_mul (1 / 4))
  rw [integral_const_mul, integral_add' i1 i0, integral_gaugeForm he u hu hu0 hg hx.1] at h5
  rw [chernSimonsDirac_eq he u hx, chernSimonsDirac_eq he u (isSmoothField_gaugeField hn hg hx)]
  refine (integral_congr_ae (ae_of_all _ hd)).trans (h5.trans ?_)
  ring

end FurtherProofs.MonopoleKnot
