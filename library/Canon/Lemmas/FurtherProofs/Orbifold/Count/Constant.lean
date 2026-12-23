/-
Solutions on a cylinder which are constant in time over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Constant
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CutVelocity
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.LimitEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.LineSolution
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.UniqueLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.Equivariance
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.CylinderInverse
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.FieldOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Ends

/-!
# The solutions on a cylinder over orbifolds

On the cylinder over a closed three-orbifold with a perturbation of the Chern-Simons function the
translations act on the solutions.  So without parameters and conditions only those solutions are
regular which do not depend on the time, up to a gauge transformation.  They are the critical
connections of the function, and each non-degenerate one is one solution from its class to itself.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.isRegular_constant`: constant connections are regular.
* `FurtherProofs.Orbifold.SliceDatum.pathVelocity_eq_zero`: the velocity of a regular
  solution vanishes.
* `FurtherProofs.Orbifold.SliceDatum.exists_constant`: regular solutions are constant.
* `FurtherProofs.Orbifold.SliceDatum.count_eq_zero`,
  `FurtherProofs.Orbifold.SliceDatum.count_eq`: **the numbers of solutions** on a cylinder.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace twistForm)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (conjugate headForm headForm_apply imaginaryPart isInvertible_of_fst_comp_inr
  norm_pathForm pathForm pathVelocity timeSlice toForm toForm_conjugate toForm_imaginaryPart)
open OrbifoldSpace

/-- Without values there is no condition. -/
theorem Theory.isCondition_of_subsingleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace I X] [I.Boundaryless] [MeasurableSpace X] [BorelSpace X]
    {T : MetricFrame I X 4} {V D : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ D] (𝒯 : Theory T V D) {Λ Φ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [Subsingleton Φ]
    (C : Λ → (X → V) → Φ) : 𝒯.IsCondition C := by
  convert 𝒯.isCondition_of_contDiff (f := fun _ : Λ => (0 : Φ)) contDiff_const using 1

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {b : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {C : Λ → (ℝ × N.Slice → FormSpace) → Φ}

omit [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
/-- **The equation on a cylinder** in terms of the slices. -/
theorem equation_family_eq_zero_iff {A : ℝ × N.Slice → FormSpace}
    (hA : N.bundle.cylinder.IsConnection A) (l : Λ) (p : ℝ × N.Slice) :
    ((N.family Λ).problem C).equation (l, A) p = 0 ↔ ∀ i,
      N.bundle.cylinder.selfDualCurvature A i p + N.term.toFun (timeSlice A p.1) p.2 i = 0 := by
  have h1 : ((N.family Λ).problem C).equation (l, A) p = WithLp.toLp 2 (Fin.cons 0 fun i =>
      N.bundle.cylinder.selfDualCurvature A i p + N.term.toFun (timeSlice A p.1) p.2 i) := by
    have h2 : (N.family Λ).term l A p = headForm 3 ℍ[ℝ] (N.term.toFun (timeSlice A p.1) p.2) :=
      (congrFun (congrFun (N.perturbation.family_term l) A) p).trans (one_smul ℝ _)
    rw [Problem.equation, Family.problem_metric, Family.problem_term, h2,
      QuaternionBundle.equation_of_eq_one (fun _ => rfl) (hA.1.isSmoothAt p), headForm_apply]
    exact PiLp.ext (Fin.cases (add_zero _) fun i => rfl)
  rw [h1]
  exact ⟨fun h i => congrArg (fun v : FormSpace => v i.succ) h, fun h =>
    PiLp.ext (Fin.cases rfl h)⟩

/-- A constant connection is bounded. -/
theorem isField_constant (hb : N.bundle.IsConnection b) :
    N.bundle.cylinder.theory.IsField (pathForm fun _ => b) := by
  obtain ⟨K, hK⟩ := (isCompact_range hb.1.continuous_norm).bddAbove
  exact ⟨hb.path.isConnection_pathForm, K, fun p => (norm_pathForm _ p).trans_le (hK ⟨p.2, rfl⟩)⟩

omit [NormedSpace ℝ Φ] in
/-- **Constant connections are solutions**. -/
theorem isSolution_constant [Subsingleton Φ] (hb : N.term.IsCritical b) (l : Λ) :
    ((N.family Λ).problem C).IsSolution (l, pathForm fun _ => b) where
  isField := isField_constant hb.1
  equation_eq_zero := funext fun p =>
    (equation_family_eq_zero_iff hb.1.path.isConnection_pathForm l p).2 fun i => by
      rw [hb.1.path.selfDualCurvature_pathForm, pathVelocity, deriv_const, PiLp.zero_apply,
        zero_add]
      exact hb.2 i p.2
  condition_eq_zero := Subsingleton.elim _ _

/-- **Constant connections are regular** if they are non-degenerate on the slice. -/
theorem isRegular_constant [Subsingleton Λ] [Subsingleton Φ] (hb : N.term.IsCritical b)
    (hker : ∀ v, N.term.hessian hb.1 v = 0 → v = 0) (l : Λ) :
    ((N.family Λ).problem C).IsRegular (l, pathForm fun _ => b) := by
  have hf := isField_constant hb.1
  have hs := (isSolution_constant (C := C) hb l).equation_eq_zero
  obtain ⟨C₀, hC₀⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hC := N.bundle.cylinder.imaginaryForms.isEmbedded hC₀
  obtain ⟨S, hS, hS'⟩ := (N.family Λ).exists_isSliceMap
    (N.bundle.cylinder.theory.isCondition_of_subsingleton C) (z := (l, pathForm fun _ => b)) hf
    (by rw [hs]; exact MemLp.zero) hC
  have hL := Family.isLinearization (z := (l, pathForm fun _ => b)) hf hS'
    (hS.contDiffAt.differentiableAt (by simp))
  exact ⟨_, hL, isInvertible_of_fst_comp_inr
    (isInvertible_sliceDeriv hb.1 hker hf.1 hf.2 (fun _ => rfl) hC)
    (Family.linearization_apply_zero (fun _ => rfl) (N.perturbation.family_term l).symm hf.1 hL hf.2
      hC)⟩

/-- The linearised problem at a solution in the direction of its velocity, cut off far out. -/
private theorem exists_jet_velocity [Subsingleton Φ] {l : Λ} {u : ℝ × N.Slice → ℍ[ℝ]}
    (hu : u ∈ N.bundle.cylinder.gaugeGroup) {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : N.term.IsFlowLine univ a) {L} (hL : ((N.family Λ).problem C).IsLinearization
      (l, N.bundle.cylinder.gaugeTransform (fun y => (u y)⁻¹) (pathForm a)) L)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ K : N.bundle.cylinder.imaginaryForms.jets,
      (∀ᵐ p ∂N.frame.cylinder.volume, ‖N.bundle.cylinder.imaginaryForms.jetValue K p‖ =
        |χ p.1| * ‖pathVelocity a p.1 p.2‖) ∧
      ∀ᵐ p ∂N.frame.cylinder.volume, ‖(L (0, K)).1 p‖ =
        |deriv χ p.1| * ‖pathVelocity a p.1 p.2‖ := by
  set b : ℝ × N.Slice → FormSpace := fun q => χ q.1 • pathForm (pathVelocity a) q
  have hA := ha.isConnectionPath.isConnection_pathForm
  have hb : N.bundle.cylinder.IsConnection b :=
    ha.isConnectionPath.velocity.isConnection_pathForm.smul (hχ.contMDiff.comp contMDiff_fst)
  have hbc : HasCompactSupport b := .intro (hc.isCompact.prod isCompact_univ) fun q hq => by
    simp [b, image_eq_zero_of_notMem_tsupport (f := χ) (x := q.1) fun h => hq ⟨h, mem_univ _⟩]
  have hw : N.bundle.cylinder.imaginaryForms.IsSmooth
      fun q => conjugate u q (imaginaryPart (b q)) :=
    QuaternionBundle.isParallel_imaginaryPart.isSmooth (QuaternionBundle.isSmooth_twistForm hu
      (QuaternionBundle.isParallel_toForm.isSmooth
        (QuaternionBundle.isParallel_imaginaryPart.isSmooth hb.1)))
  have hwb (q : ℝ × N.Slice) : toForm (conjugate u q (imaginaryPart (b q))) =
      twistForm u q (b q) := by
    rw [toForm_conjugate, toForm_imaginaryPart (hb.2 q)]
  obtain ⟨K, hK⟩ := hw.exists_isJet (hbc.mono fun q hq h => hq (by simp [h]))
  have hn (c : ℝ) (p : ℝ × N.Slice) : ‖twistForm u p (c • pathForm (pathVelocity a) p)‖ =
      |c| * ‖pathVelocity a p.1 p.2‖ := by
    rw [PropertyP.norm_twistForm_apply (hu.2 p), norm_smul, Real.norm_eq_abs, norm_pathForm]
  have hP := (N.family Λ).isGaugeInvariant_problem
    (N.bundle.cylinder.theory.isCondition_of_subsingleton C)
  refine ⟨K, ?_, ?_⟩
  · filter_upwards [hK.fst_ae_eq] with p hp
    have h1 : ‖toForm (conjugate u p (imaginaryPart (b p)))‖ = |χ p.1| * ‖pathVelocity a p.1 p.2‖ :=
      (congrArg norm (hwb p)).trans (hn _ p)
    have h2 := toForm.norm_map (conjugate u p (imaginaryPart (b p)))
    exact (congrArg norm hp).trans (h2.symm.trans h1)
  · filter_upwards [(hL 0 K _ hK).1, Perturbation.ae_majorant_ne_top (P := N.perturbation) hb.1
      (hb.1.memLp 2 hbc).eLpNorm_ne_top] with p hp hp'
    have h1 := Family.hasDerivAt_sliceEquation (P := N.family Λ) (l := l) (c := C) (fun _ => rfl)
      (N.perturbation.family_term l).symm hA hb hp'
    rw [deformation_smul_velocity ha hχ Filter.univ_mem] at h1
    have h2 (s : ℝ) : ((N.family Λ).problem C).sliceEquation
        (l, N.bundle.cylinder.gaugeTransform (fun y => (u y)⁻¹) (pathForm a))
          (s • (0, fun q => toForm (conjugate u q (imaginaryPart (b q))))) p =
        twistForm u p (((N.family Λ).problem C).sliceEquation (l, pathForm a) (s • (0, b)) p) := by
      have h3 : s • (0, fun q => toForm (conjugate u q (imaginaryPart (b q)))) =
          ((0 : Λ), fun q => twistForm u q ((s • b) q)) := Prod.ext (smul_zero s) (funext fun q =>
        (congrArg (s • ·) (hwb q)).trans ((twistForm u q).map_smul s (b q)).symm)
      rw [h3, Prod.smul_mk, smul_zero]
      exact hP.sliceEquation_gaugeTransform hu hA (hb.const_smul s) l 0 p
    have h3 := hp.unique (((twistForm u p).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      h1).congr_of_eventuallyEq (.of_forall h2))
    have h4 := toForm.norm_map ((L (0, K)).1 p)
    exact h4.symm.trans ((congrArg norm h3).trans (hn _ p))

/-- Without conditions an invertible problem bounds the variations by the equation. -/
private theorem exists_norm_le_mul {Q Y Z Λ Φ : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    [Subsingleton Φ] {L : Λ × Q →L[ℝ] Y × Φ} (hL : L.IsInvertible) (ℓ : Q →L[ℝ] Z) :
    ∃ c, 0 < c ∧ ∀ x, ‖ℓ x‖ ≤ c * ‖(L (0, x)).1‖ := by
  obtain ⟨e, rfl⟩ := hL
  obtain ⟨c, hc, h⟩ := (ℓ ∘L ContinuousLinearMap.snd ℝ Λ Q ∘L e.symm.toContinuousLinearMap).bound
  refine ⟨c, hc, fun x => ?_⟩
  have h1 : ‖e (0, x)‖ = ‖(e (0, x)).1‖ := by
    rw [Prod.norm_def, Subsingleton.elim (e (0, x)).2 0, norm_zero, max_eq_left (norm_nonneg _)]
  simpa [h1] using h (e (0, x))

/-- **The velocity of a regular solution vanishes** if it is square integrable. -/
theorem pathVelocity_eq_zero [Subsingleton Φ] {l : Λ} {u : ℝ × N.Slice → ℍ[ℝ]}
    (hu : u ∈ N.bundle.cylinder.gaugeGroup) {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : N.term.IsFlowLine univ a) (hr : ((N.family Λ).problem C).IsRegular
      (l, N.bundle.cylinder.gaugeTransform (fun y => (u y)⁻¹) (pathForm a)))
    (hv : MemLp (pathForm (pathVelocity a)) 2 N.frame.cylinder.volume) : pathVelocity a = 0 := by
  obtain ⟨L, hL, hL'⟩ := hr
  obtain ⟨c, hc0, hc⟩ := exists_norm_le_mul hL' N.bundle.cylinder.imaginaryForms.jetValue
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨D, hD⟩ := (f.hasCompactSupport.deriv (𝕜 := ℝ)).exists_bound_of_continuous
    (f.contDiff.continuous_deriv (n := ∞) (by simp))
  have hs (R : ℕ) : MeasurableSet {p : ℝ × N.Slice | |p.1| ≤ R} :=
    (isClosed_le (continuous_abs.comp continuous_fst) continuous_const).measurableSet
  have key (R m : ℕ) (hm : R < m) :
      ‖(hv.indicator (hs R)).toLp _‖ ≤ c * (D * ‖hv.toLp _‖) / m := by
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.zero_lt_of_lt hm)
    obtain ⟨K, hK, hK'⟩ := exists_jet_velocity hu ha hL (χ := fun t => f ((m : ℝ)⁻¹ * t))
      (f.contDiff.comp (contDiff_const.mul contDiff_id))
      (f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ (m : ℝ)⁻¹ (by positivity)))
    have h1 : ‖(hv.indicator (hs R)).toLp _‖ ≤ ‖N.bundle.cylinder.imaginaryForms.jetValue K‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [hK, (hv.indicator (hs R)).coeFn_toLp] with p hp hp'
      rw [hp, hp']
      by_cases h : |p.1| ≤ R
      · have h2 : f ((m : ℝ)⁻¹ * p.1) = 1 := f.one_of_mem_closedBall (by
          rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hm0),
            inv_mul_le_iff₀ hm0]
          exact h.trans ((Nat.cast_le.2 hm.le).trans_eq (mul_one _).symm))
        rw [indicator_of_mem (show p ∈ {p : ℝ × N.Slice | |p.1| ≤ R} from h), h2, abs_one, one_mul,
          norm_pathForm]
      · rw [indicator_of_notMem (show p ∉ {p : ℝ × N.Slice | |p.1| ≤ R} from h), norm_zero]
        positivity
    have h2 : ‖(L (0, K)).1‖ ≤ D / m * ‖hv.toLp _‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [hK', hv.coeFn_toLp] with p hp hp'
      refine hp.trans_le ?_
      rw [hp', norm_pathForm, deriv_comp_mul_left, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hm0),
        div_eq_inv_mul]
      gcongr
      exact hD _
    calc
      _ ≤ c * (D / m * ‖hv.toLp _‖) := h1.trans ((hc K).trans (mul_le_mul_of_nonneg_left h2 hc0.le))
      _ = _ := by ring
  have h1 (R : ℕ) : ∀ᵐ p ∂N.frame.cylinder.volume, |p.1| ≤ (R : ℝ) →
      ‖pathForm (pathVelocity a) p‖ = 0 := by
    have h2 := ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat _)
      ((Filter.eventually_gt_atTop R).mono (key R))
    have h3 := (hv.indicator (hs R)).coeFn_toLp
    rw [norm_le_zero_iff.1 h2] at h3
    filter_upwards [h3, Lp.coeFn_zero FormSpace 2 N.frame.cylinder.volume] with p hp hp' h
    have h4 := hp.symm.trans hp'
    rw [indicator_of_mem (show p ∈ {p : ℝ × N.Slice | |p.1| ≤ R} from h)] at h4
    exact norm_eq_zero.2 h4
  have h2 : (fun p => ‖pathForm (pathVelocity a) p‖) =ᵐ[N.frame.cylinder.volume] fun _ => 0 := by
    filter_upwards [ae_all_iff.2 h1] with p hp
    exact hp _ (Nat.le_ceil _)
  have h3 := ((ha.isConnectionPath.velocity.isConnection_pathForm.1.continuous_norm).ae_eq_iff_eq
    _ continuous_const).1 h2
  exact funext fun t => funext fun y => norm_eq_zero.1
    ((norm_pathForm (pathVelocity a) (t, y)).symm.trans (congrFun h3 (t, y)))

/-- **Regular solutions of finite energy are constant in time**, up to a gauge transformation. -/
theorem exists_isGaugeEquivalent_constant [Subsingleton Φ] {l : Λ} {A : ℝ × N.Slice → FormSpace}
    (h : ((N.family Λ).problem C).IsSolution (l, A))
    (hr : ((N.family Λ).problem C).IsRegular (l, A))
    (hE : ∫⁻ p, N.bundle.cylinder.endDensity N.cylinder.time A p ∂N.frame.cylinder.volume < ⊤) :
    ∃ b, N.term.IsCritical b ∧ N.bundle.cylinder.IsGaugeEquivalent A (pathForm fun _ => b) := by
  have hP := (N.family Λ).isGaugeInvariant_problem
    (N.bundle.cylinder.theory.isCondition_of_subsingleton C)
  have hA := h.isField.1
  obtain ⟨u, hu, -, h0⟩ := N.bundle.exists_temporalGauge hA
  have hA' := hA.gaugeTransform hu
  set a := timeSlice (N.bundle.cylinder.gaugeTransform u A)
  have h1 : pathForm a = N.bundle.cylinder.gaugeTransform u A := funext fun p =>
    PiLp.ext (Fin.cases (h0 p).symm fun i => rfl)
  have ha : N.term.IsFlowLine univ a := by
    refine N.term.isFlowLine_timeSlice hA' h0 fun t _ y i => ?_
    refine (equation_family_eq_zero_iff (C := C) hA' l (t, y)).1 ?_ i
    have h2 := QuaternionBundle.equation_gaugeTransform ((N.family Λ).metric l)
      (QuaternionBundle.inv_mem_gaugeGroup hu) hA (t, y)
    simp only [inv_inv] at h2
    have h3 := congrFun h.equation_eq_zero (t, y)
    rw [Problem.equation] at h3 ⊢
    rw [hP.term_gaugeTransform l (t, y) hA hu]
    refine (congrArg (· + _) h2).trans (((twistForm _ (t, y)).map_add _ _).symm.trans ?_)
    exact (congrArg _ h3).trans (map_zero _)
  have h2 : N.bundle.cylinder.gaugeTransform (fun y => (u y)⁻¹) (pathForm a) = A := by
    rw [h1, ← QuaternionBundle.gaugeTransform_mul hu (QuaternionBundle.inv_mem_gaugeGroup hu),
      show u * (fun y => (u y)⁻¹) = 1 from funext fun y => mul_inv_cancel₀
        (QuaternionBundle.ne_zero_of_mem_gaugeGroup hu y), QuaternionBundle.gaugeTransform_one]
  have hv : MemLp (pathForm (pathVelocity a)) 2 N.frame.cylinder.volume := by
    have hs := ha.isConnectionPath.velocity.isConnection_pathForm.1.stronglyMeasurable
    refine ⟨hs.aestronglyMeasurable, (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero
      ENNReal.ofNat_ne_top).2 ?_⟩
    refine (lintegral_mono fun p => ?_).trans_lt hE
    have h3 : ‖pathForm (pathVelocity a) p‖ ^ 2 =
        ∑ i : Fin 3, ‖N.bundle.cylinder.curvature A 0 i.succ p‖ ^ 2 := by
      rw [norm_pathForm, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
      rw [← ha.isConnectionPath.curvature_pathForm_zero p i, h1,
        QuaternionBundle.norm_curvature_gaugeTransform (hA.1.isDiffAt p) (hu.1.isSmoothAt p)
          (QuaternionBundle.ne_zero_of_mem_gaugeGroup hu p)]
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), h3]
    refine ENNReal.ofReal_le_ofReal ?_
    split_ifs
    · exact le_rfl
    · exact Finset.sum_le_sum fun i _ => le_add_of_nonneg_right (sq_nonneg _)
  have h3 := pathVelocity_eq_zero hu ha (h2 ▸ hr) hv
  have h4 (t : ℝ) : a t = a 0 := funext fun y => is_const_of_deriv_eq_zero
    (f := fun t => a t y) (fun t => (ha.hasDerivAt t (mem_univ t) y).differentiableAt)
    (fun t => congrFun (congrFun h3 t) y) t 0
  refine ⟨a 0, N.term.isCritical_iff.2 ⟨ha.isConnectionPath.isConnection 0, fun y => ?_⟩, u, hu, ?_⟩
  · exact neg_eq_zero.1
      ((ha.hasDerivAt 0 (mem_univ 0) y).deriv.symm.trans (congrFun (congrFun h3 0) y))
  · rw [← h1]
    exact congrArg pathForm (funext h4)

/-- A constant connection has itself as its limits. -/
theorem constant_mem_withLimits (b : {b // N.term.IsCritical b}) :
    (pathForm fun _ => b.1) ∈ N.cylinder.withLimits (limits ⟦b⟧ ⟦b⟧) := by
  refine ⟨_, 0, b.2.1.path.isConnection_pathForm, .of_isNear (.refl _ _), fun k => ?_⟩
  rcases k with k | k
  · exact ⟨b, rfl, fun t y _ => rfl⟩
  · exact ⟨b, rfl, fun t y _ => rfl⟩

/-- **Regular solutions on a cylinder**, without parameters and conditions, are constant up to a
gauge transformation. -/
theorem exists_constant [Subsingleton Φ] {l : Λ} {A : ℝ × N.Slice → FormSpace}
    {x : ∀ k, (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).CriticalClass}
    (h : ((N.family Λ).problem C).IsSolution (l, A)) (hx : A ∈ N.cylinder.withLimits x)
    (hr : ((N.family Λ).problem C).IsRegular (l, A)) :
    ∃ b : {b // N.term.IsCritical b}, x = limits ⟦b⟧ ⟦b⟧ ∧
      N.bundle.cylinder.IsGaugeEquivalent A (pathForm fun _ => b.1) := by
  have hA := h.isField.1
  have h1 (p : ℝ × N.Slice) (i : Fin 3) := (equation_family_eq_zero_iff (C := C) hA l p).1
    (congrFun h.equation_eq_zero p) i
  obtain ⟨b, hb, h2⟩ := exists_isGaugeEquivalent_constant h hr
    (QuaternionBundle.Ends.lintegral_endDensity_lt_top hA hx fun k => ⟨0, fun t y _ i => by
      rcases k with k | k <;> exact h1 _ i⟩)
  refine ⟨⟨b, hb⟩, ?_, h2⟩
  obtain ⟨A₀, R, hA₀, hn, hc⟩ := hx
  exact QuaternionBundle.Ends.eq_of_mem_withLimits
    (A := pathForm fun _ => b) ⟨A₀, R, hA₀, hn.of_isGaugeEquivalent h2, hc⟩
      (constant_mem_withLimits ⟨b, hb⟩)

omit [J.Boundaryless] in
/-- Gauge transformations of a slice transform the constant connections on the cylinder. -/
theorem isGaugeEquivalent_constant {b b' : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : N.bundle.IsGaugeEquivalent b b') :
    N.bundle.cylinder.IsGaugeEquivalent (pathForm fun _ => b) (pathForm fun _ => b') := by
  obtain ⟨v, hv, rfl⟩ := h
  have hs := hv.1.comp_snd
  refine ⟨fun p => v p.2, ⟨hs, fun p => hv.2 p.2⟩, funext fun p => PiLp.ext fun i => ?_⟩
  refine (QuaternionBundle.gaugeTransform_apply _ _ _ _).trans ?_
  cases i using Fin.cases with
  | zero =>
    have h1 : N.bundle.cylinder.deriv 0 (fun p => v p.2) p = 0 :=
      (MetricBundle.cylinder_deriv_zero (hs.isDiffAt p)).trans (deriv_const p.1 (v p.2))
    rw [h1, mul_zero, add_zero]
    exact (congrArg (· * v p.2) (mul_zero _)).trans (zero_mul _)
  | succ i =>
    exact congrArg (fun w => (v p.2)⁻¹ * b p.2 i * v p.2 + (v p.2)⁻¹ * w)
      (MetricBundle.cylinder_deriv_succ (hs.isDiffAt p) i)

/-- **Solutions on a cylinder with different limits** do not count. -/
theorem count_eq_zero [Subsingleton Φ] {s t : N.CriticalClass} (h : s ≠ t)
    (σ : Λ × (ℝ × N.Slice → FormSpace) → ℤ) :
    ((N.family Λ).problem C).count {z | z.2 ∈ N.cylinder.withLimits (limits s t)} σ = 0 := by
  refine (finsum_congr fun c => if_neg fun hr => h ?_).trans finsum_zero
  obtain ⟨b, hb, -⟩ := exists_constant c.out.2.1 c.out.2.2 hr
  exact (congrFun hb (.inl 0)).trans (congrFun hb (.inr 0)).symm

/-- **One solution on a cylinder** joins a non-degenerate critical connection to itself. -/
theorem count_eq [Subsingleton Λ] [Subsingleton Φ] (b : {b // N.term.IsCritical b})
    (hker : ∀ v, N.term.hessian b.2.1 v = 0 → v = 0) (l : Λ)
    {σ : Λ × (ℝ × N.Slice → FormSpace) → ℤ}
    (hσ : ∀ {A B}, N.bundle.cylinder.theory.IsField A → N.bundle.cylinder.theory.IsField B →
      A ∈ N.cylinder.withLimits (limits ⟦b⟧ ⟦b⟧) → B ∈ N.cylinder.withLimits (limits ⟦b⟧ ⟦b⟧) →
      N.bundle.cylinder.IsGaugeEquivalent A B → ((N.family Λ).problem C).IsRegular (l, A) →
      σ (l, A) = σ (l, B)) :
    ((N.family Λ).problem C).count {z | z.2 ∈ N.cylinder.withLimits (limits ⟦b⟧ ⟦b⟧)} σ =
      σ (l, pathForm fun _ => b.1) := by
  have hP := (N.family Λ).isGaugeInvariant_problem
    (N.bundle.cylinder.theory.isCondition_of_subsingleton C)
  refine (Problem.count_eq_sum _ (R := {(l, pathForm fun _ => b.1)}) ?_ ?_ ?_).trans
    (Finset.sum_singleton _ _)
  · rintro ⟨l₁, A⟩ hA ⟨l₂, B⟩ hB - h hr
    obtain rfl := Subsingleton.elim l l₁
    obtain rfl := Subsingleton.elim l l₂
    exact ⟨hr.of_isGaugeEquivalent hP hA.1.isField hB.1.isField h,
      hσ hA.1.isField hB.1.isField hA.2 hB.2 h hr⟩
  · intro z hz
    obtain rfl := Finset.mem_singleton.1 hz
    exact ⟨⟨isSolution_constant b.2 l, constant_mem_withLimits b⟩, isRegular_constant b.2 hker l⟩
  · intro z hz hr
    refine ⟨_, ⟨Finset.mem_singleton_self _, Subsingleton.elim _ _, ?_⟩,
      fun r hr => Finset.mem_singleton.1 hr.1⟩
    obtain ⟨b', hb', h⟩ := exists_constant hz.1 hz.2 hr
    have h1 : N.bundle.IsGaugeEquivalent b.1 b'.1 := Quotient.exact (congrFun hb' (.inl 0))
    exact (isGaugeEquivalent_constant h1).trans h.symm

end SliceDatum

end FurtherProofs.Orbifold
