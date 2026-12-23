/-
A trajectory between two irreducible critical points on the perturbed flat torus.
-/
import Canon.Lemmas.GaugeAnalysis.TorusTrajectory.AxisGradient
import Canon.Lemmas.GaugeAnalysis.TorusTrajectory.AxisDerivative
import Canon.Lemmas.GaugeAnalysis.RadialInstanton
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FiniteData
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Canon.Lemmas.InstantonFloer.Closed.TorusFunctionPath
import Canon.InstantonFloer.Closed.Complex

/-!
# The diagonal trajectory on the perturbed flat torus

With the three axis functions the diagonal connections `s (i, j, k)`, `s` in `[1/16, 1/8]`, are
moved by `rate s (i, j, k)`.  So the two ends of the interval are critical, irreducible and not
gauge equivalent, and a rescaled logistic profile is a trajectory from the first to the second.

## Main definitions

* `GaugeAnalysis.TorusTrajectory.IsAxisPerturbation`: coefficient one on the three axis data.
* `GaugeAnalysis.TorusTrajectory.diagForm`, `GaugeAnalysis.TorusTrajectory.diagPath`: connection and path.

## Main results

* `GaugeAnalysis.TorusTrajectory.exists_isAxisPerturbation`: such a perturbation exists.
* `GaugeAnalysis.TorusTrajectory.isFlowLine_diagPath`: the trajectory.
* `GaugeAnalysis.TorusTrajectory.isIrreducible_diagForm`: its ends are irreducible.
* `GaugeAnalysis.TorusTrajectory.gaugeTransform_diagForm_ne`: and are not gauge equivalent.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open MeasureTheory Set
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj)
open InstantonFloer.Closed
open SingularInstanton (imUnit re_imUnit norm_imUnit)

noncomputable section

namespace GaugeAnalysis.TorusTrajectory

/-- The element has coefficient one on the three axis data and zero elsewhere. -/
def IsAxisPerturbation (P : PerturbationFamily torusModel) (π : P.Element) : Prop :=
  (∀ a : Fin 3, P.data a = axisDatum a) ∧ ∀ i, π.1 i = if i < 3 then 1 else 0

/-- **Such a perturbation exists**, in a space of perturbations. -/
theorem exists_isAxisPerturbation :
    ∃ (P : PerturbationSpace torusModel) (π : P.toPerturbationFamily.Element),
      IsAxisPerturbation P.toPerturbationFamily π := by
  obtain ⟨P, hP⟩ := FarTopology.InstantonClosed.exists_perturbationSpace_data torusModel axisDatum
  exact ⟨P, ⟨fun i => if i < 3 then 1 else 0, summable_of_ne_finset_zero
    (s := Finset.range 3) fun i hi => by simp [Finset.mem_range.not.1 hi]⟩, hP, fun _ => rfl⟩

variable {P : PerturbationFamily torusModel} {π : P.Element}

/-- The gradient has in the component `a` the field of the holonomy along `a`. -/
theorem gradient_eq (h : IsAxisPerturbation P π) {A : Form (FlatTorus 3)} (hA : IsConnection A) :
    P.gradient π A = fun a x => traceField (axisHolonomy A a x) := by
  funext a x
  rw [PerturbationFamily.gradient, tsum_eq_sum (s := Finset.range 3) fun i hi => by
    simp [h.2, Finset.mem_range.not.1 hi], Finset.sum_range fun i => π.1 i • P.grad i A a x]
  simp only [h.2, Fin.is_lt, if_true, one_smul, grad_axisDatum (h.1 _) hA, axisGradient]
  simp

/-- The diagonal connection `s (i, j, k)`. -/
def diagForm (s : ℝ) : Form (FlatTorus 3) := fun a _ => s • imUnit a

/-- It is a connection. -/
theorem isConnection_diagForm (s : ℝ) : IsConnection (diagForm s) :=
  fun a => ⟨contMDiff_const, fun _ => by simp [diagForm, re_imUnit]⟩

/-- Its curvature. -/
theorem starCurvature_diagForm (s : ℝ) (a : Fin 3) (x : FlatTorus 3) :
    starCurvature torusModel (diagForm s) a x = (2 * s ^ 2) • imUnit a := by
  simp only [starCurvature, torusModel_structureFunction, zero_smul, Finset.sum_const_zero,
    sub_zero]
  rw [show diagForm s (a + 2) = fun _ => s • imUnit (a + 2) from rfl,
    show diagForm s (a + 1) = fun _ => s • imUnit (a + 1) from rfl, torusModel_deriv_const,
    torusModel_deriv_const, sub_zero, zero_add]
  show ⁅s • imUnit (a + 1), s • imUnit (a + 2)⁆ = _
  rw [Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, ← Ring.lie_def,
    SingularInstanton.lie_imUnit, smul_smul]
  congr 1
  ring

/-- **The vector field on the diagonal.** -/
theorem vectorField_diagForm (h : IsAxisPerturbation P π) {s : ℝ}
    (hs : s ∈ Icc (1 / 16 : ℝ) (1 / 8)) (a : Fin 3) (x : FlatTorus 3) :
    vectorField P π (diagForm s) a x = rate s • imUnit a := by
  simp only [vectorField, gradient_eq h (isConnection_diagForm s), Pi.add_apply,
    starCurvature_diagForm]
  rw [traceField_axisHolonomy_const (isConnection_diagForm s) a (re_imUnit a) (norm_imUnit a) hs
    (fun _ => rfl) x, ← add_smul, slope, add_sub_cancel]

/-- The ends of the interval are critical. -/
theorem diagForm_mem_criticalSet (h : IsAxisPerturbation P π) {s : ℝ}
    (hs : s = 1 / 16 ∨ s = 1 / 8) : diagForm s ∈ criticalSet P π := by
  refine ⟨isConnection_diagForm s, funext fun a => funext fun x => ?_⟩
  have hmem : s ∈ Icc (1 / 16 : ℝ) (1 / 8) := by rcases hs with rfl | rfl <;> norm_num
  rw [vectorField_diagForm h hmem]
  rcases hs with rfl | rfl <;> simp [rate]

/-- The rescaled profile. -/
def diagProfile (t : ℝ) : ℝ := 1 / 16 + 1 / 16 * instantonProfile (-(1 / 32) * t)

/-- The path on the diagonal. -/
def diagPath (t : ℝ) : Form (FlatTorus 3) := diagForm (diagProfile t)

/-- The profile is smooth. -/
theorem contDiff_diagProfile : ContDiff ℝ ∞ diagProfile :=
  contDiff_const.add (contDiff_const.mul (contDiff_instantonProfile.comp (by fun_prop)))

/-- The profile stays strictly inside the interval. -/
theorem diagProfile_mem (t : ℝ) : diagProfile t ∈ Ioo (1 / 16 : ℝ) (1 / 8) := by
  obtain ⟨h0, h1⟩ := instantonProfile_mem_Ioo (-(1 / 32) * t)
  exact ⟨by unfold diagProfile; linarith, by unfold diagProfile; linarith⟩

/-- **The profile solves the equation.** -/
theorem hasDerivAt_diagProfile (t : ℝ) : HasDerivAt diagProfile (rate (diagProfile t)) t := by
  refine ((((hasDerivAt_instantonProfile _).comp t ((hasDerivAt_id t).const_mul (-(1 / 32)))
    ).const_mul (1 / 16 : ℝ)).const_add (1 / 16)).congr_deriv ?_
  simp [diagProfile, rate]
  ring

/-- The derivatives of the profile decay exponentially at both ends. -/
theorem exists_bound_iterate_deriv_diagProfile (j : ℕ) :
    ∃ C, ∀ t, |deriv^[j + 1] diagProfile t| ≤ C * Real.exp (-(1 / 16) * |t|) := by
  obtain ⟨C, hC⟩ := exists_bound_iterate_deriv_instantonProfile j
  refine ⟨1 / 16 * |(-(1 / 32) : ℝ) ^ (j + 1)| * C, fun t => ?_⟩
  have he : deriv^[j + 1] diagProfile t = 1 / 16 *
      ((-(1 / 32) : ℝ) ^ (j + 1) * deriv^[j + 1] instantonProfile (-(1 / 32) * t)) := by
    rw [← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate]
    have hf : ContDiff ℝ ∞ fun x : ℝ => instantonProfile (-(1 / 32) * x) :=
      contDiff_instantonProfile.comp (by fun_prop)
    unfold diagProfile
    rw [iteratedDeriv_const_add (Nat.succ_pos j), iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_const_mul (contDiff_instantonProfile.of_le (by exact_mod_cast le_top))]
  rw [he, abs_mul, abs_mul, show -(1 / 16 : ℝ) * |t| = -2 * |(-(1 / 32) : ℝ) * t| by
    rw [abs_mul]; norm_num; ring]
  calc |(1 / 16 : ℝ)| * (|(-(1 / 32) : ℝ) ^ (j + 1)| *
        |deriv^[j + 1] instantonProfile (-(1 / 32) * t)|)
      ≤ |(1 / 16 : ℝ)| * (|(-(1 / 32) : ℝ) ^ (j + 1)| *
        (C * Real.exp (-2 * |(-(1 / 32) : ℝ) * t|))) := by
        gcongr
        exact hC _
    _ = _ := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]; ring

/-- The derivatives in time of a path of diagonal forms. -/
theorem timeDeriv_iterate_diag {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    timeDeriv^[j] (fun t => (0, diagForm (f t)) : PairPath (FlatTorus 3)) =
      fun t => (0, diagForm (deriv^[j] f t)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    funext t
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · simp [timeDeriv]
    · rw [Function.iterate_succ_apply']
      exact (((hf.iterate_deriv j).differentiable (by simp) t).hasDerivAt.smul_const _).deriv

/-- Exponential smallness of a path of diagonal forms. -/
theorem isExpSmall_diag {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {S : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ j, ∃ C, ∀ t ∈ S, |deriv^[j] f t| ≤ C * Real.exp (-δ * |t|)) :
    IsExpSmall torusModel S (fun t => (0, diagForm (f t))) := by
  refine ⟨δ, hδ, fun j w => ?_⟩
  obtain ⟨C, hC⟩ := h j
  refine ⟨C, fun t ht x => ?_⟩
  rw [timeDeriv_iterate_diag hf]
  refine ⟨(norm_iteratedDeriv_torusModel_const_le w 0 x).trans ?_, fun a =>
    (norm_iteratedDeriv_torusModel_const_le w _ x).trans ?_⟩
  · simpa using (abs_nonneg _).trans (hC t ht)
  · show ‖deriv^[j] f t • imUnit a‖ ≤ _
    rw [norm_smul, norm_imUnit, mul_one, Real.norm_eq_abs]
    exact hC t ht

/-- The velocity of the path. -/
theorem velocity_diagPath :
    velocity diagPath = fun t => (0, diagForm (rate (diagProfile t))) :=
  funext fun t => Prod.ext rfl (funext fun a => funext fun _ =>
    ((hasDerivAt_diagProfile t).smul_const (imUnit a)).deriv)

/-- The velocity is a decaying section. -/
theorem velocity_diagPath_mem : velocity diagPath ∈ sections torusModel := by
  have hr : ContDiff ℝ ∞ fun t => rate (diagProfile t) := by
    unfold rate
    exact (contDiff_diagProfile.sub contDiff_const).mul (contDiff_const.sub contDiff_diagProfile)
  rw [velocity_diagPath]
  refine ⟨contMDiff_const, fun a => ((hr.smul contDiff_const).contMDiff).comp contMDiff_fst,
    fun t x => ⟨rfl, fun a => by simp [diagForm, re_imUnit]⟩,
    isExpSmall_diag hr (δ := 1 / 16) (by norm_num) fun j => ?_⟩
  obtain ⟨C, hC⟩ := exists_bound_iterate_deriv_diagProfile j
  refine ⟨C, fun t _ => ?_⟩
  have : deriv^[j] (fun t => rate (diagProfile t)) t = deriv^[j + 1] diagProfile t := by
    rw [Function.iterate_succ_apply,
      show deriv diagProfile = fun t => rate (diagProfile t) from
        funext fun t => (hasDerivAt_diagProfile t).deriv]
  rw [this]
  exact hC t

/-- The velocity does not vanish. -/
theorem velocity_diagPath_ne_zero : velocity diagPath ≠ 0 := fun h => by
  have h0 := congrFun (congrFun (congrArg Prod.snd (congrFun h 0)) 0) (0 : FlatTorus 3)
  rw [velocity_diagPath] at h0
  simp only [diagForm, Pi.zero_apply, smul_eq_zero, SingularInstanton.imUnit_ne_zero,
    or_false, Prod.snd_zero] at h0
  obtain ⟨h1, h2⟩ := diagProfile_mem 0
  exact (mul_pos (sub_pos.2 h1) (sub_pos.2 h2)).ne' h0

/-- **The trajectory.** -/
theorem isFlowLine_diagPath (h : IsAxisPerturbation P π) :
    IsFlowLine P π (diagForm (1 / 16)) (diagForm (1 / 8)) diagPath := by
  refine ⟨fun t => isConnection_diagForm _,
    fun a => ((contDiff_diagProfile.smul contDiff_const).contMDiff).comp contMDiff_fst,
    fun t a x => ?_, ?_, ?_⟩
  · rw [show diagPath t = diagForm (diagProfile t) from rfl,
      vectorField_diagForm h ⟨(diagProfile_mem t).1.le, (diagProfile_mem t).2.le⟩]
    exact ((hasDerivAt_diagProfile t).smul_const (imUnit a)).deriv
  all_goals
    rw [show (fun t => ((0 : FlatTorus 3 → ℍ[ℝ]), diagPath t - diagForm _)) =
      fun t => (0, diagForm (diagProfile t - _)) from funext fun t => Prod.ext rfl
        (funext fun a => funext fun x => (sub_smul _ _ _).symm)]
    refine isExpSmall_diag (contDiff_diagProfile.sub contDiff_const) (δ := 1 / 16) (by norm_num)
      fun j => ?_
    rcases j with - | j
    · refine ⟨1 / 16, fun t ht => ?_⟩
      obtain ⟨h0, h1⟩ := instantonProfile_mem_Ioo (-(1 / 32) * t)
      simp only [mem_Iic, mem_Ici] at ht
      simp only [Function.iterate_zero, id_eq, diagProfile]
      first
        | (rw [abs_of_nonpos ht, abs_of_nonneg (by linarith)]
           have := instantonProfile_le (-(1 / 32) * t)
           rw [show -(1 / 16 : ℝ) * -t = -(2 * (-(1 / 32) * t)) by ring]
           linarith)
        | (rw [abs_of_nonneg ht, abs_of_nonpos (by linarith)]
           have := one_sub_instantonProfile_le (-(1 / 32) * t)
           rw [show -(1 / 16 : ℝ) * t = 2 * (-(1 / 32) * t) by ring]
           linarith)
    · obtain ⟨C, hC⟩ := exists_bound_iterate_deriv_diagProfile j
      refine ⟨C, fun t _ => le_of_eq_of_le (congrArg abs ?_) (hC t)⟩
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      refine congrArg (fun F => deriv^[j] F t) ?_
      exact funext fun u => ((hasDerivAt_diagProfile u).sub_const _).deriv.trans
        (hasDerivAt_diagProfile u).deriv.symm

/-- A transformation that keeps a diagonal connection commutes with the unit along each axis. -/
theorem commute_of_gaugeTransform_diagForm {s : ℝ} (hs : Real.sin s ≠ 0)
    {g : FlatTorus 3 → ℍ[ℝ]} (hg : g ∈ gaugeGroup (FlatTorus 3))
    (hfix : gaugeTransform torusModel g (diagForm s) = diagForm s) (a : Fin 3)
    (z : EuclideanSpace ℝ (Fin 3)) : g (proj z) * imUnit a = imUnit a * g (proj z) := by
  have hGs : ContDiff ℝ ∞ (g ∘ proj) :=
    (Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj g).1 hg.1
  have hd : ∀ w, fderiv ℝ (g ∘ proj) w (EuclideanSpace.single a 1) =
      g (proj w) * (s • (imUnit a)) - (s • (imUnit a)) * g (proj w) := fun w => by
    have h := congrFun (congrFun hfix a) (proj w)
    have hne : g (proj w) ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.2])
    rw [gaugeTransform, torusModel_deriv_proj, mul_assoc, ← mul_add,
      inv_mul_eq_iff_eq_mul₀ hne] at h
    rw [eq_sub_iff_add_eq, add_comm]
    exact h
  set G : ℝ → ℍ[ℝ] := fun r => g (proj (z + r • EuclideanSpace.single a (1 : ℝ)))
  have hG : ∀ r, HasDerivAt G (G r * (s • (imUnit a)) - (s • (imUnit a)) * G r) r := fun r => by
    have := (hGs.differentiable (by simp) (z + r • EuclideanSpace.single a (1 : ℝ))).hasFDerivAt
      |>.comp_hasDerivAt r (((hasDerivAt_id r).smul_const _).const_add z)
    exact this.congr_deriv (by simp [G, hd])
  have hH : ∀ r, HasDerivAt (fun r => turn (imUnit a) (-s * r) * G r * turn (imUnit a) (s * r)) 0 r := fun r => by
    have h := ((hasDerivAt_turn (re_imUnit a) (norm_imUnit a) (-s) r).mul (hG r)).mul
      (hasDerivAt_turn (re_imUnit a) (norm_imUnit a) s r)
    refine h.congr_deriv ?_
    have hc : ∀ X, (imUnit a) * (turn (imUnit a) (-s * r) * X) =
        turn (imUnit a) (-s * r) * ((imUnit a) * X) := fun X => by
      rw [← mul_assoc, ← mul_assoc]
      simp [turn, mul_add, add_mul]
    simp only [Pi.mul_apply, neg_smul, neg_neg, smul_mul_assoc, mul_sub, sub_mul, add_mul,
      mul_smul_comm, neg_mul, mul_neg, mul_assoc]
    simp only [← neg_mul, hc]
    module
  have hconst := is_const_of_deriv_eq_zero (fun r => (hH r).differentiableAt)
    (fun r => (hH r).deriv) 1 0
  have hG1 : G 1 = g (proj z) := by simp [G, Manifold.FlatTorus.proj_add_single_one]
  have hG0 : G 0 = g (proj z) := by simp [G]
  simp only [hG1, hG0, mul_one, mul_zero, turn, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
    sub_zero, one_mul, Real.cos_neg, Real.sin_neg, neg_smul, sub_neg_eq_add] at hconst
  set q := g (proj z)
  have hsc := Real.sin_sq_add_cos_sq s
  have key : turn (imUnit a) s * (turn (imUnit a) (-s) * q * turn (imUnit a) s) = turn (imUnit a) s * q := by
    simp only [turn, Real.cos_neg, Real.sin_neg, neg_smul, sub_neg_eq_add, hconst]
  have h2 : turn (imUnit a) s * turn (imUnit a) (-s) = 1 := by
    fin_cases a <;> ext <;>
      simp [turn, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK] <;>
      first | ring1 | linear_combination hsc
  rw [← mul_assoc, ← mul_assoc, h2, one_mul] at key
  simp only [turn, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one,
    sub_right_inj] at key
  exact smul_right_injective _ hs key

/-- A quaternion commuting with the three units is real. -/
theorem eq_re_of_commute {q : ℍ[ℝ]} (h : ∀ a, q * imUnit a = imUnit a * q) :
    q = (q.re : ℍ[ℝ]) := by
  have h0 := h 0
  have h1 := h 1
  have e1 := congrArg QuaternionAlgebra.imJ h0
  have e2 := congrArg QuaternionAlgebra.imK h0
  have e3 := congrArg QuaternionAlgebra.imK h1
  simp [imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK] at e1 e2 e3
  ext <;> simp <;> linarith

/-- **The diagonal connections are irreducible.** -/
theorem isIrreducible_diagForm {s : ℝ} (hs : Real.sin s ≠ 0) :
    IsIrreducible torusModel (diagForm s) := by
  intro g hg hfix
  set G := g ∘ proj
  have hGs : ContDiff ℝ ∞ G := (Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj g).1 hg.1
  have hcomm := fun a z => commute_of_gaugeTransform_diagForm hs hg hfix a z
  have hd : ∀ z, fderiv ℝ G z = 0 := fun z => by
    refine ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun a => ?_)
    have h := congrFun (congrFun hfix a) (proj z)
    have hne : g (proj z) ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.2])
    rw [gaugeTransform, torusModel_deriv_proj, mul_assoc, ← mul_add,
      inv_mul_eq_iff_eq_mul₀ hne] at h
    simp only [diagForm, smul_mul_assoc, mul_smul_comm, hcomm a z, add_eq_left] at h
    simpa [G] using h
  have hconst : ∀ z, g (proj z) = g (proj 0) := fun z =>
    is_const_of_fderiv_eq_zero (hGs.differentiable (by simp)) hd z 0
  have hre := eq_re_of_commute fun a => hcomm a 0
  have h1 := hg.2 (proj 0)
  rw [hre, Quaternion.norm_coe] at h1
  rcases (abs_eq zero_le_one).1 h1 with h | h
  · refine Or.inl (funext fun x => ?_)
    obtain ⟨z, rfl⟩ := Manifold.FlatTorus.proj_surjective x
    rw [hconst z, hre, h]
    simp
  · refine Or.inr (funext fun x => ?_)
    obtain ⟨z, rfl⟩ := Manifold.FlatTorus.proj_surjective x
    rw [hconst z, hre, h]
    simp

/-- **Diagonal connections of different size are not gauge equivalent.** -/
theorem gaugeTransform_diagForm_ne {s r : ℝ} (hsr : s ^ 2 ≠ r ^ 2) {g : FlatTorus 3 → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup (FlatTorus 3)) :
    gaugeTransform torusModel g (diagForm s) ≠ diagForm r := by
  intro h
  have h1 := starCurvature_gaugeTransform torusModel hg (isConnection_diagForm s) 0
    (0 : FlatTorus 3)
  rw [h, starCurvature_diagForm, starCurvature_diagForm] at h1
  have h2 := congrArg norm h1
  simp only [norm_mul, norm_star, hg.2, one_mul, mul_one, norm_smul, norm_imUnit,
    Real.norm_eq_abs, abs_two, abs_pow, sq_abs] at h2
  exact hsr (by linarith)

end GaugeAnalysis.TorusTrajectory

end
