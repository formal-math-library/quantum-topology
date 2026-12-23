/-
The tubes in the flat three-torus are linked by the extended Hessian.
-/
import Canon.Lemmas.FurtherNotions.InstantonFloer.LinkedTubes.FirstPart
import Canon.Lemmas.FurtherNotions.InstantonFloer.LinkedTubes.Forms
import Canon.Lemmas.FurtherNotions.InstantonFloer.LinkedTubes.Kernel
import Canon.Lemmas.FurtherNotions.InstantonFloer.LinkedTubes.Linking
import Canon.Lemmas.FurtherNotions.InstantonFloer.LinkedTubes.Pairing
import Canon.Lemmas.FurtherNotions.InstantonFloer.LinkedTubes.TubeTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Official.FlatInstantons
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PathIndex

/-!
# Linked terms on the three-torus

Let `u` be a solution of the equation of the extended Hessian of the flat connection whose right
hand side comes from the functions of the two tubes.  The integrals of `u` round the circles of the
one tube are twice the total density on the other.

## Main result

* `FurtherNotions.InstantonFloer.LinkedTubes.exists_isLinked`: the theorem.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology Quaternion
open Set Filter MeasureTheory InstantonWeb InstantonWeb.FlatModel GaugeAnalysis
open FurtherProofs.InstantonKnot FurtherProofs.InstantonKnot.Official
open FurtherProofs.InstantonKnot.TorusClasses (quaternions)
open GaugeAnalysis.TwistedTorus (IsSignPeriodic componentSign coordinate bundle isOriented_atlas
  isConnection_zero dualCircle circleLift isUnfolded_oneForm)
open InstantonFloer.Admissible.TorusModel (atlas metric Torus unfold₀ self_mem_domain
  contDiff_pderiv entry_so3 so3 so3_eq_sum)
open GaugeAnalysis.CylinderExamples (densityBump density_eq_zero)

noncomputable section

namespace FurtherNotions.InstantonFloer.LinkedTubes

variable {c : Fin 3 → Coord 3 → ℝ} (pc : ∀ μ, IsSignPeriodic (componentSign 0) (c μ))
  (hc : ∀ μ, ContDiff ℝ ∞ (c μ))

include hc in
theorem contDiff_curl (μ : Fin 3) : ContDiff ℝ ∞ (curl c μ) :=
  (contDiff_pderiv (hc _) _).sub (contDiff_pderiv (hc _) _)

include pc hc in
theorem isSignPeriodic_curl (μ : Fin 3) :
    IsSignPeriodic (componentSign 0) (curl c μ) := fun x j => by
  rw [curl, (pc _).pderiv (hc _), (pc _).pderiv (hc _), curl, mul_sub]

include hc in
/-- The partial derivatives of an axial form. -/
theorem pderiv_axialForm {i : atlas.Index} {x : Coord 3} (hx : x ∈ atlas.domain i) (μ ν : Fin 3) :
    pderiv μ (fun y => axialForm c i y ν) x = so3 (pderiv μ (c ν) x) 0 0 := by
  have h (r : ℝ) : so3 r 0 0 = r • so3 1 0 0 :=
    (so3_eq_sum _ _ _).trans (by rw [zero_smul_end, zero_smul_end, add_zero, add_zero])
  have h1 : (fun y => axialForm c i y ν) =ᶠ[𝓝 x] fun y => c ν y • so3 1 0 0 := by
    filter_upwards [(atlas.isOpen_domain i).mem_nhds hx] with y hy
    exact (if_pos hy).trans (h _)
  have h2 : HasFDerivAt (fun y => c ν y • so3 1 0 0) _ x :=
    ((hc ν).differentiable (by simp) x).hasFDerivAt.smul_const (so3 1 0 0)
  rw [h, pderiv, h1.fderiv_eq, h2.fderiv]
  rfl

variable {hA : ∀ i, Convex ℝ (atlas.domain i)}

/-- The pair of a one-form. -/
def axialPair : SmoothSection (quaternions hA).imaginaryPairs :=
  pairEquiv (I := 𝓡 3) metric isOriented_atlas hA isConnection_zero
    ⟨(0, axialForm c), (pairForms bundle).zero_mem.1, isOneForm_axialForm hc pc⟩

theorem hessian_axialPair (x : Torus) :
    ((quaternions hA).hessian (quaternions hA).isConnection_zero.1 (axialPair pc hc) x).1.snd =
      toForm (I := 𝓡 3) metric isOriented_atlas hA (axialForm (curl c)) x := by
  have h1 := congrArg WithLp.snd (toPair_extendedHessian (I := 𝓡 3) metric isOriented_atlas hA
    isConnection_zero (isTermOf_nil metric isOriented_atlas hA circleLift isConnection_zero)
    isConnection_zero
    ⟨(0, axialForm c), (pairForms bundle).zero_mem.1, isOneForm_axialForm hc pc⟩ x)
  have h2 : toForm (I := 𝓡 3) metric isOriented_atlas hA (0 - 0) = 0 := by
    simpa using toForm_add (I := 𝓡 3) metric isOriented_atlas hA 0 0
  simp only [h2] at h1
  refine (add_zero _).symm.trans (h1.symm.trans ?_)
  show toForm (I := 𝓡 3) metric isOriented_atlas hA _ x = _
  rw [← toForm_indicator, ← toForm_indicator (b := axialForm (curl c))]
  congr 1
  funext i
  refine indicator_congr fun y hy => funext fun μ => ?_
  have hg : metric.gram i y = 1 := rfl
  have h3 : axialForm (curl c) i y μ = so3 (curl c μ y) 0 0 := if_pos hy
  have h4 : Perturbation.gradientDeriv ([] : Perturbation atlas univ dualCircle) metric circleLift 0
      (axialForm c) i y μ = 0 := by simp [Perturbation.gradientDeriv, gradient_nil_eq]
  have h5 : pderiv μ (0 : Coord 3 → End3) y = 0 := by simp [pderiv]
  have h6 (r s : ℝ) : so3 r 0 0 - so3 s 0 0 = so3 (r - s) 0 0 := by
    refine ContinuousLinearMap.ext fun v => PiLp.ext fun k => ?_
    fin_cases k <;> simp [so3, ofMatrix] <;> ring
  rw [h3, curl, ← h6]
  show starTwo metric (covCurl 0 (axialForm c)) i y μ +
    Perturbation.gradientDeriv [] metric circleLift 0 (axialForm c) i y μ - covDeriv 0 0 i y μ = _
  rw [h4]
  simp [starTwo, covCurl, covDeriv, hg, Matrix.one_apply, ite_smul, zero_smul_end,
    pderiv_axialForm hc hy, h5]

/-- **The pairing** of a one-form with the curl of an axial form. -/
theorem inner_hessian_axialPair {u : SmoothSection (quaternions hA).imaginaryPairs}
    (hu : ∀ x, (u x).1.fst = 0) :
    ⟪u, (quaternions hA).hessian (quaternions hA).isConnection_zero.1 (axialPair pc hc)⟫ =
      (∫ x in {x : Coord 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1},
        ∑ μ, axial (formOf u) μ x * curl c μ x) / 4 := by
  have h := integral_inner_toForm_torus hA (isOneForm_formOf u)
    (isOneForm_axialForm (contDiff_curl hc) (isSignPeriodic_curl pc hc))
  refine (SmoothSection.inner_def _ _).trans (Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
    (h.trans (congrArg (· / 4) (integral_congr_ae (ae_of_all _ fun x => Finset.sum_congr rfl
      fun μ _ => ?_)))))
  · rw [toForm_formOf, ← hessian_axialPair pc hc x]
    exact (WithLp.prod_inner_apply _ _).trans ((congrArg (· + _) ((congrArg (⟪·, _⟫) (hu x)).trans
      (inner_zero_left _))).trans (zero_add _))
  · have h1 : axialForm (curl c) x x μ = so3 (curl c μ x) 0 0 := if_pos (self_mem_domain x)
    obtain ⟨h2, h3, h4⟩ := entry_so3 (curl c μ x) 0 0
    simp [Fin.sum_univ_three, h1, axial, coordinate, h2, h3, h4]

variable (hA) in
/-- **The extended Hessian** of the flat connection is invertible. -/
theorem bijective_hessian_zero :
    Function.Bijective ((quaternions hA).hessian (quaternions hA).isConnection_zero.1) := by
  have h1 := bijective_hessian
    (isTermOf_nil metric isOriented_atlas hA circleLift isConnection_zero)
    isConnection_zero (TwistedTorus.isNondegenerate_zero circleLift)
  have h2 : toForm (I := 𝓡 3) metric isOriented_atlas hA (0 - 0) = 0 := by
    simpa using toForm_add (I := 𝓡 3) metric isOriented_atlas hA 0 0
  simp only [h2] at h1
  have h3 : (0 : SliceTerm (quaternions hA)).hessianTerm (quaternions hA).isConnection_zero = 0 :=
    LinearMap.ext fun u => rfl
  rwa [SliceTerm.hessian, h3, add_zero] at h1

/-- The integrals of an axial form round the circles. -/
theorem loop_axialPair (k : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    loop (axialPair (hA := hA) pc hc) k y = loopIntegral k c y := by
  rw [loop, formOf, axialPair, LinearEquiv.symm_apply_apply, axial_axialForm]

/-- A pair whose integrals round the circles of one tube are one. -/
theorem exists_loop_eq_one (k : Fin 2) : ∃ w : SmoothSection (quaternions hA).imaginaryPairs,
    ∀ y, ‖y‖ ≤ 1 → loop w k y = 1 := by
  set m := ∫ s in (-(1 / 2) : ℝ)..1 / 2, pulse (1 / 32) s
  refine ⟨m⁻¹ • axialPair (isSignPeriodic_testForm (k + 1) (1 / 32) (1 / 2 + (0 : EuclideanSpace ℝ
    (Fin 2)) 0 / 16, 1 / 2 + (0 : EuclideanSpace ℝ (Fin 2)) 1 / 16)) (contDiff_testForm _ _ _),
    fun y hy => ?_⟩
  have h := loopIntegral_testForm (k + 1) (by norm_num : (0 : ℝ) < 1 / 32) le_rfl hy
    (norm_zero.trans_le zero_le_one)
  rw [show k + 1 + 1 = k by fin_cases k <;> rfl] at h
  rw [loop_smul, loop_axialPair, h]
  exact inv_mul_cancel₀ integral_pulse_pos.ne'

variable (hA) in
/-- **The tubes are linked**: a solution of the equation of the extended Hessian whose right hand
side comes from the functions of the tubes sees through each of them only the total density on the
other. -/
theorem exists_isLinked : ∃ (S : Fin 2 → SliceTerm (quaternions hA))
    (e : Fin 2 → SmoothSection (quaternions hA).imaginaryPairs),
      (∀ k, IsTermOf metric isOriented_atlas hA [((1 : ℝ), tube dualCircle k)] circleLift
        isConnection_zero (S k)) ∧ (∀ k x, (S k).toFun 0 x = 0) ∧
      (∀ k u, 0 ≤ ⟪(S k).hessianTerm (quaternions hA).isConnection_zero u, u⟫) ∧
      IsLinked ((quaternions hA).hessian (quaternions hA).isConnection_zero.1)
        (fun k => (S k).hessianTerm (quaternions hA).isConnection_zero) total e 2 := by
  choose S hS h0 hK using exists_isTermOf_tube hA
  choose w hw using exists_loop_eq_one (hA := hA)
  have hρ (f g : EuclideanSpace ℝ (Fin 2) → ℝ) (h : ∀ y, ‖y‖ ≤ 1 → f y = g y) :
      (fun y => f y * densityBump.normed volume y) =
        fun y => g y * densityBump.normed volume y := by
    funext y
    rcases le_or_gt ‖y‖ 1 with hy | hy
    · rw [h y hy]
    · rw [density_eq_zero (by linarith), mul_zero, mul_zero]
  have h1 (k : Fin 2) {u : SmoothSection (quaternions hA).imaginaryPairs} {r : ℝ}
      (h : ∀ y, ‖y‖ ≤ 1 → loop u k y = r) : (S k).hessianTerm (quaternions hA).isConnection_zero u =
        r • (S k).hessianTerm (quaternions hA).isConnection_zero (w k) ∧ total k u = r := by
    refine ⟨ext_inner_right ℝ fun v => ?_, ?_⟩
    · rw [inner_smul_left, hK, hK, hρ _ (fun y => r * loop v k y) fun y hy => by rw [h y hy],
        hρ (fun y => loop (w k) k y * loop v k y) (loop v k) fun y hy => by rw [hw k y hy, one_mul]]
      simp only [mul_assoc, integral_const_mul]
      exact mul_div_assoc _ _ _
    · refine (congrArg (fun f => ∫ y, f y) (hρ _ (fun _ => r) h)).trans ?_
      rw [integral_const_mul, densityBump.integral_normed, mul_one]
  refine ⟨S, fun k => (S k).hessianTerm (quaternions hA).isConnection_zero (w k), hS, h0,
    fun k u => ?_, bijective_hessian_zero hA, fun k => ⟨w k, rfl, (h1 k (hw k)).2⟩,
    fun {u v} h k => h1 k fun z hz => ?_⟩
  · rw [hK]
    exact div_nonneg (integral_nonneg fun y => mul_nonneg (mul_self_nonneg _)
      (densityBump.nonneg_normed y)) zero_le_two
  · have hc (i : Fin 3) (x : Torus) : (quaternions hA).curvature 0 (i + 1) (i + 2) x = 0 :=
      (add_zero _).symm.trans ((TorusClasses.isCritical_zero (hA := hA)).2 i x)
    have hu := fst_eq_zero_of_hessian (quaternions hA).isConnection_zero hc
      (bijective_hessian_zero hA).1 h (fun x => ?_) fun f hf hf0 => ?_
    · have h2 := loopIntegral_eq_of_curl (continuous_axial_formOf u)
        (isSignPeriodic_axial (isOneForm_formOf u)) (d := fun j y => 2 * (loop (v j) j y *
          densityBump.normed volume y)) (fun j y hy => by
            rw [density_eq_zero (by linarith), mul_zero, mul_zero]) (fun c hc pc => ?_) k hz
      · exact h2.trans (integral_const_mul _ _)
      · have h3 := inner_hessian_axialPair pc hc hu
        rw [← QuaternionBundle.isSymmetric_hessian (quaternions hA).isConnection_zero.1, h,
          sum_inner] at h3
        simp only [hK, loop_axialPair] at h3
        have h4 (j : Fin 2) : ∫ y, 2 * (loop (v j) j y * densityBump.normed volume y) *
            loopIntegral j c y = 4 * ((∫ y, loop (v j) j y * loopIntegral j c y *
              densityBump.normed volume y) / 2) := by
          rw [← integral_div, ← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun y => by ring)
        rw [Finset.sum_congr rfl fun j _ => h4 j, ← Finset.mul_sum, h3]
        exact (mul_div_cancel₀ _ four_ne_zero).symm
    · rw [Fin.sum_univ_two]
      exact add_zero 0
    · have ha := (quaternions hA).isConnection_zero.covForm hf hf0
      have h2 (w : SmoothSection (quaternions hA).imaginaryPairs) :
          ∫ x, ⟪(w x).1.snd, (quaternions hA).covForm 0 f x⟫
            ∂(frameCover (I := 𝓡 3) metric isOriented_atlas hA).toMetricFrame.volume =
            ⟪w, inr ha⟫ := by
        rw [real_inner_comm, inner_inr]
        exact integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)
      rw [h2, sum_inner]
      exact Finset.sum_eq_zero fun k _ => (h2 _).symm.trans
        (integral_inner_hessianTerm_covForm _ (h0 k) (v k) hf hf0)

end FurtherNotions.InstantonFloer.LinkedTubes
