/-
Critical connections of the linked tubes have no parallel sections.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ParallelFrame
import Canon.Lemmas.GaugeAnalysis.TwistedTorusPair
import Canon.Lemmas.FurtherNotions.InstantonFloer.LinkedTubes.Datum
import Canon.Lemmas.FurtherNotions.InstantonFloer.LinkedTubes.OffTubes
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.NoParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Combination
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Plane

/-!
# No parallel sections near two linked tubes

The two tubes avoid the torus where the third coordinate is zero.  A critical connection of a
combination of their cylinder functions is flat there.  On this torus the bundle has no flat
connection with a parallel section, as the changes of frames along the two periods lift to unit
quaternions that anticommute.

## Main results

* `FurtherNotions.InstantonFloer.LinkedTubes.hasNoParallel_of_flat`: connections of the twisted torus
  that are flat on a coordinate torus.
* `FurtherNotions.InstantonFloer.LinkedTubes.hasNoParallel_tubes`: critical connections.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb InstantonWeb.FlatModel
open GaugeAnalysis.TwistedTorus (IsUnfolded bundle circleLift coordinate componentSign dualCircle)
open InstantonFloer.Admissible.TorusModel (Torus atlas metric unfold₀)
open FarTopology.Excision.ParallelFrame (spinCLM spinCLM_apply spin_bracket)
open Manifold.FlatTorus (proj)
open FurtherProofs.InstantonKnot FurtherProofs.PropertyP FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherNotions.InstantonFloer.LinkedTubes

/-! ### Quaternions -/

/-- The quaternion of a skew map in its three coordinates. -/
theorem spinCLM_eq (a : End3) :
    spinCLM a = ⟨0, coordinate 0 a / 2, coordinate 1 a / 2, coordinate 2 a / 2⟩ := rfl

/-- The quaternion determines a skew map. -/
theorem eq_zero_of_spinCLM {a : End3} (ha : star a = -a) (h : spinCLM a = 0) : a = 0 := by
  rw [spinCLM_eq] at h
  have h0 := congrArg QuaternionAlgebra.imI h
  have h1 := congrArg QuaternionAlgebra.imJ h
  have h2 := congrArg QuaternionAlgebra.imK h
  refine GaugeAnalysis.TwistedTorus.eq_zero_of_coordinate ha fun c => ?_
  fin_cases c
  · simpa using h0
  · simpa using h1
  · simpa using h2

/-- The imaginary units for the first two periods. -/
def unit (k : Fin 2) : ℍ[ℝ] := ![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩] k

theorem norm_unit (k : Fin 2) : ‖unit k‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, sq, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def']
  fin_cases k <;> simp [unit]

/-- The two imaginary units anticommute. -/
theorem unit_mul_unit : unit 0 * unit 1 = -(unit 1 * unit 0) := by
  have u₀ : (unit 0).re = 0 ∧ (unit 0).imI = 1 ∧ (unit 0).imJ = 0 ∧ (unit 0).imK = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have u₁ : (unit 1).re = 0 ∧ (unit 1).imI = 0 ∧ (unit 1).imJ = 1 ∧ (unit 1).imK = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    u₀, u₁]

/-- A field that changes its signs along a period is turned by the imaginary unit. -/
theorem unit_mul_spinCLM (k : Fin 2) {a b : End3}
    (h : ∀ c, coordinate c a = componentSign c k.castSucc * coordinate c b) :
    unit k * spinCLM a = spinCLM b * unit k := by
  have e (c : End3) : (spinCLM c).re = 0 ∧ (spinCLM c).imI = coordinate 0 c / 2 ∧
      (spinCLM c).imJ = coordinate 1 c / 2 ∧ (spinCLM c).imK = coordinate 2 c / 2 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have u₀ : (unit 0).re = 0 ∧ (unit 0).imI = 1 ∧ (unit 0).imJ = 0 ∧ (unit 0).imK = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have u₁ : (unit 1).re = 0 ∧ (unit 1).imI = 0 ∧ (unit 1).imJ = 1 ∧ (unit 1).imK = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  fin_cases k <;> ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, e, u₀, u₁, h, componentSign, neg_div]

/-! ### The plane -/

/-- The plane where the third coordinate is zero. -/
def plane : ℝ × ℝ →L[ℝ] Coord 3 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)

theorem plane_apply (p : ℝ × ℝ) :
    plane p = p.1 • EuclideanSpace.single 0 (1 : ℝ) + p.2 • EuclideanSpace.single 1 (1 : ℝ) := rfl

/-- A form over the space in the plane. -/
def planeForm (b : Fin 3 → Coord 3 → End3) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℍ[ℝ] :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (spinCLM (b 0 (plane p))) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (spinCLM (b 1 (plane p)))

theorem planeForm_apply (b : Fin 3 → Coord 3 → End3) (p v : ℝ × ℝ) :
    planeForm b p v = v.1 • spinCLM (b 0 (plane p)) + v.2 • spinCLM (b 1 (plane p)) := rfl

/-- The derivative of a field in the plane. -/
theorem hasFDerivAt_spinCLM {T : Coord 3 → End3} (hT : ContDiff ℝ ∞ T) (p : ℝ × ℝ) :
    HasFDerivAt (fun p => spinCLM (T (plane p)))
      (spinCLM ∘L fderiv ℝ T (plane p) ∘L plane) p :=
  spinCLM.hasFDerivAt.comp p (((hT.differentiable (by simp)) _).hasFDerivAt.comp p
    plane.hasFDerivAt)

theorem fderiv_plane (T : Coord 3 → End3) (z : Coord 3) (v : ℝ × ℝ) :
    fderiv ℝ T z (plane v) = v.1 • pderiv 0 T z + v.2 • pderiv 1 T z := by
  rw [plane_apply, map_add, map_smul, map_smul]
  rfl

variable {W : Fin 3 → Coord 3 → End3} (hW : ∀ μ, ContDiff ℝ ∞ (W μ))
  (hs : ∀ μ z, star (W μ z) = -W μ z)

include hW in
/-- The form in the plane is a connection. -/
theorem isConnectionOn_planeForm : IsConnectionOn (planeForm W) univ where
  contDiffOn := (contDiff_clm_apply_iff.2 fun v => by
    have h (μ : Fin 3) : ContDiff ℝ ∞ fun p => spinCLM (W μ (plane p)) :=
      spinCLM.contDiff.comp ((hW μ).comp plane.contDiff)
    exact ((h 0).const_smul v.1).add ((h 1).const_smul v.2)).contDiffOn
  re p v _ := by
    have h (a : End3) : (spinCLM a).re = 0 := rfl
    simp [planeForm_apply, h]

include hW hs in
/-- The curvature of the form in the plane. -/
theorem formCurvature_planeForm (p : ℝ × ℝ) : formCurvature (planeForm W) p (1, 0) (0, 1) =
    spinCLM (pderiv 0 (W 1) (plane p) - pderiv 1 (W 0) (plane p) +
      (W 0 (plane p) * W 1 (plane p) - W 1 (plane p) * W 0 (plane p))) := by
  have hd : DifferentiableAt ℝ (planeForm W) p :=
    (contDiffOn_univ.1 (isConnectionOn_planeForm hW).contDiffOn).differentiable (by simp) p
  have e (v w : ℝ × ℝ) : fderiv ℝ (planeForm W) p v w =
      fderiv ℝ (fun p => planeForm W p w) p v :=
    (DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℍ[ℝ] w).hasFDerivAt.comp p
      hd.hasFDerivAt).fderiv v).symm
  have e₀ : (fun p => planeForm W p (1, 0)) = fun p => spinCLM (W 0 (plane p)) :=
    funext fun p => by simp [planeForm_apply]
  have e₁ : (fun p => planeForm W p (0, 1)) = fun p => spinCLM (W 1 (plane p)) :=
    funext fun p => by simp [planeForm_apply]
  rw [formCurvature, e, e, e₀, e₁, (hasFDerivAt_spinCLM (hW 0) p).fderiv,
    (hasFDerivAt_spinCLM (hW 1) p).fderiv, congrFun e₀ p, congrFun e₁ p, map_add, map_sub,
    spinCLM_apply (_ - _), spin_bracket (hs 0 _) (hs 1 _), Ring.lie_def]
  simp only [ContinuousLinearMap.comp_apply, fderiv_plane]
  simp [spinCLM_apply, zero_smul_end]

/-! ### Parallel sections -/

variable {T : Coord 3 → End3} (hT : ContDiff ℝ ∞ T) (hTs : ∀ z, star (T z) = -T z)
  (h : ∀ μ z, pderiv μ T z + (W μ z * T z - T z * W μ z) = 0)

include hs hTs h in
/-- The quaternions of a parallel section. -/
theorem spinCLM_pderiv (μ : Fin 3) (z : Coord 3) : spinCLM (pderiv μ T z) =
    -(spinCLM (W μ z) * spinCLM (T z) - spinCLM (T z) * spinCLM (W μ z)) := by
  rw [eq_neg_of_add_eq_zero_left (h μ z), map_neg, spinCLM_apply (_ - _),
    spin_bracket (hs μ z) (hTs z)]
  rfl

include hT hTs hs h in
/-- **The length of a parallel section** is constant: if it vanishes at one point, it is zero. -/
theorem eq_zero_of_parallel {z₀ : Coord 3} (h0 : T z₀ = 0) (z : Coord 3) : T z = 0 := by
  have hd (z : Coord 3) : HasFDerivAt (fun z => ‖spinCLM (T z)‖ ^ 2) (0 : Coord 3 →L[ℝ] ℝ) z := by
    refine (spinCLM.hasFDerivAt.comp z
      (hT.differentiable (by simp) z).hasFDerivAt).norm_sq.congr_fderiv ?_
    refine ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun μ => ?_)
    have e : inner ℝ (spinCLM (T z)) (spinCLM (pderiv μ T z)) = 0 := by
      have hr (a : End3) : (spinCLM a).re = 0 := rfl
      rw [spinCLM_pderiv hs hTs h]
      simp [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul, hr]
      ring
    simpa [pderiv] using e
  have h1 := is_const_of_fderiv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).fderiv) z z₀
  simp only [h0, map_zero, norm_zero] at h1
  exact eq_zero_of_spinCLM (hTs z) (by simpa using h1)

/-! ### The twisted torus -/

open GaugeAnalysis.TwistedTorus in
/-- **Connections that are flat on a torus.**  A connection on the bundle with half turns along the
first two periods has no parallel section if it is flat where the third coordinate is zero. -/
theorem hasNoParallel_of_flat {B : FrameOneForm atlas} (hB : bundle.IsConnection B)
    (hF : ∀ p, curvature B (plane p) (plane p) 0 1 = 0) : HasNoParallel bundle B := by
  intro γ hγ hpar
  have hb (μ : Fin 3) : IsUnfolded fun i x => B i x μ :=
    isUnfolded_oneForm (by simpa using GaugeAnalysis.isOneForm_sub hB isConnection_zero) μ
  have hc := isUnfolded_zeroForm hγ
  set W : Fin 3 → Coord 3 → End3 := fun μ => unfold₀ fun i x => B i x μ
  set T := unfold₀ γ
  have hW (μ : Fin 3) : ContDiff ℝ ∞ (W μ) := (hb μ).contDiff
  have hWs (μ : Fin 3) (z : Coord 3) : star (W μ z) = -W μ z := (hb μ).skew z z
  have hT : ContDiff ℝ ∞ T := hc.contDiff
  have hTs (z : Coord 3) : star (T z) = -T z := hc.skew z z
  have h (μ : Fin 3) (z : Coord 3) : pderiv μ T z + (W μ z * T z - T z * W μ z) = 0 := by
    have h1 : pderiv μ (γ z) z + (B z z μ * γ z z - γ z z * B z z μ) = 0 :=
      hpar z z (InstantonFloer.Admissible.TorusModel.self_mem_domain z) μ
    rwa [pderiv, (hc.eventuallyEq z).fderiv_eq] at h1
  suffices h0 : T (plane (0, 0)) = 0 by
    funext i x
    by_cases hx : x ∈ atlas.domain i
    · rw [hc.eq_unfold hx]
      exact eq_zero_of_parallel hWs hT hTs h h0 x
    · exact hc.outside i x hx
  by_contra hne
  -- the signs along the two periods
  have e₀ (t : ℝ) : plane (1, t) = plane (0, t) + EuclideanSpace.single 0 (1 : ℝ) := by
    simp [plane_apply, add_comm]
  have e₁ (s : ℝ) : plane (s, 1) = plane (s, 0) + EuclideanSpace.single 1 (1 : ℝ) := by
    simp [plane_apply]
  have u₀ {θ : FrameZeroForm atlas} (hθ : IsUnfolded θ) (t : ℝ) :
      unit 0 * spinCLM (unfold₀ θ (plane (1, t))) = spinCLM (unfold₀ θ (plane (0, t))) * unit 0 :=
    unit_mul_spinCLM 0 fun c => by rw [e₀]; exact hθ.signPeriodic c _ 0
  have u₁ {θ : FrameZeroForm atlas} (hθ : IsUnfolded θ) (s : ℝ) :
      unit 1 * spinCLM (unfold₀ θ (plane (s, 1))) = spinCLM (unfold₀ θ (plane (s, 0))) * unit 1 :=
    unit_mul_spinCLM 1 fun c => by rw [e₁]; exact hθ.signPeriodic c _ 1
  have hu (k : Fin 2) : unit k ≠ 0 := norm_ne_zero_iff.1 (by simp [norm_unit])
  have hpi := pi_le_of_gaugeForm (isConnectionOn_planeForm hW) (p := fun _ => unit 0)
    (q := fun _ => unit 1) (differentiable_const _) (differentiable_const _)
    (fun _ => norm_unit 0) (fun _ => norm_unit 1) (fun t => ?_) (fun s => ?_) ?_
    (f := fun p => spinCLM (T (plane p)))
    ((spinCLM.contDiff.comp (hT.comp plane.contDiff)).of_le (by simp)) rfl (u₀ hc 0) (u₁ hc 0)
    (fun h0 => hne (eq_zero_of_spinCLM (hTs _) h0)) fun p v => ?_
  · have hz (p : ℝ × ℝ) : formCurvature (planeForm W) p (1, 0) (0, 1) = 0 := by
      have h1 : pderiv 0 (fun y => B (plane p) y 1) (plane p) -
          pderiv 1 (fun y => B (plane p) y 0) (plane p) +
            (W 0 (plane p) * W 1 (plane p) - W 1 (plane p) * W 0 (plane p)) = 0 := hF p
      rw [pderiv, pderiv, ((hb 1).eventuallyEq _).fderiv_eq,
        ((hb 0).eventuallyEq _).fderiv_eq] at h1
      exact (formCurvature_planeForm hW hWs p).trans ((congrArg spinCLM h1).trans (map_zero _))
    simp only [hz, norm_zero, intervalIntegral.integral_zero] at hpi
    exact hpi.not_gt Real.pi_pos
  · refine ContinuousLinearMap.ext fun v => ?_
    rw [gaugeForm_apply, fderiv_fun_const, Pi.zero_apply, zero_apply, mul_zero,
      add_zero, mul_assoc, eq_inv_mul_iff_mul_eq₀ (hu 0), planeForm_apply, planeForm_apply, mul_add,
      add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, u₀ (hb 0), u₀ (hb 1)]
  · refine ContinuousLinearMap.ext fun v => ?_
    rw [gaugeForm_apply, fderiv_fun_const, Pi.zero_apply, zero_apply, mul_zero,
      add_zero, mul_assoc, eq_inv_mul_iff_mul_eq₀ (hu 1), planeForm_apply, planeForm_apply, mul_add,
      add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, u₁ (hb 0), u₁ (hb 1)]
  · exact unit_mul_unit
  · rw [(hasFDerivAt_spinCLM hT p).fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, fderiv_plane, map_add, map_smul, map_smul,
      spinCLM_pderiv hWs hTs h, spinCLM_pderiv hWs hTs h, Ring.lie_def, planeForm_apply]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_neg, smul_sub]
    abel

/-! ### The tubes -/

/-- The tubes avoid the points whose third coordinate is near zero. -/
theorem proj_point_ne (k : Fin 2) (t : ℝ) {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1)
    {x : Coord 3} (hx : |x 2| < 1 / 8) : (proj (point k t y) : Torus) ≠ proj x := by
  intro h
  obtain ⟨n, hn⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 h 2
  have h1 : |y 1| ≤ 1 := (PiLp.norm_apply_le y 1).trans hy
  have h2 : |(k : ℝ) / 4 * Real.sin t| ≤ 1 / 4 := by
    rw [abs_mul]
    have h3 : |((k : ℕ) : ℝ) / 4| ≤ 1 / 4 := by
      fin_cases k <;> norm_num
    exact (mul_le_mul h3 (Real.abs_sin_le_one t) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h3 : x 2 - (1 / 2 + k / 4 * Real.sin t + y 1 / 16) = n := hn
  obtain ⟨hx₁, hx₂⟩ := abs_lt.1 hx
  obtain ⟨hy₁, hy₂⟩ := abs_le.1 h1
  obtain ⟨hs₁, hs₂⟩ := abs_le.1 h2
  have h4 : (-1 : ℝ) < n := by linarith
  have h5 : (n : ℝ) < 0 := by linarith
  have h6 : -1 < n := by exact_mod_cast h4
  have h7 : n < 0 := by exact_mod_cast h5
  omega

/-- **Critical connections have no parallel sections**, for every combination of the traces of the
holonomies of the two tubes. -/
theorem hasNoParallel_tubes (a : Fin 2 → ℝ) {B : FrameOneForm atlas}
    (hB : B ∈ criticalForms metric (combination (tube dualCircle) a) circleLift) :
    HasNoParallel bundle B := by
  refine hasNoParallel_of_flat hB.1 fun p => ?_
  have hd := InstantonFloer.Admissible.TorusModel.self_mem_domain (plane p)
  have hg : Perturbation.gradient (combination (tube dualCircle) a) metric circleLift B (plane p)
      (plane p) = 0 := by
    refine gradient_eq_zero_of_forall_notMem _ metric circleLift hB.1
      (Metric.isOpen_ball (x := plane p) (ε := 1 / 8)) (fun x hx => ?_) (fun t ht k s y hy => ?_)
      (Metric.mem_ball_self (by norm_num))
    · exact ⟨Metric.ball_subset_ball (by norm_num) hx, isFree_empty x⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ht
      rintro ⟨x, hx, h⟩
      refine proj_point_ne j s hy (x := x) ?_ h.symm
      have h0 : plane p 2 = 0 := by simp [plane_apply]
      have h1 := (PiLp.norm_apply_le (x - plane p) 2).trans_lt (mem_ball_iff_norm.1 hx)
      rwa [PiLp.sub_apply, h0, sub_zero] at h1
  have h1 : starTwo metric (InstantonWeb.curvature B) (plane p) (plane p) 2 +
      Perturbation.gradient (combination (tube dualCircle) a) metric circleLift B (plane p)
        (plane p) 2 = 0 := congrFun (hB.2 (plane p) (plane p) hd) 2
  rw [hg, Pi.zero_apply, add_zero] at h1
  simpa [starTwo, metric, Fin.sum_univ_three, Matrix.one_apply, zero_smul_end] using h1

end FurtherNotions.InstantonFloer.LinkedTubes
