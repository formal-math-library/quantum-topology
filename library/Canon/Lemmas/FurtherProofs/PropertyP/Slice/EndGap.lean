/-
Twisted functions on torus ends are bounded by their covariant derivatives.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.EndCoercive
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.TwistedTest

/-!
# Twisted functions on torus ends

On a torus end whose twist has anticommuting quaternions a connection with small curvature has no
parallel functions on the slices.  So twisted functions are bounded far out by their covariant
derivatives, without a condition at the beginning of the end.

## Main results

* `FurtherProofs.PropertyP.IsTorusTime.exists_eLpNorm_restrict_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]} {f : M → ℍ[ℝ]}

namespace TorusEnd

variable (Φ : TorusEnd e G) {y : Space 4}

/-- A function as a form with one coefficient in the coordinates of the end. -/
private def pullFunction (f : M → ℍ[ℝ]) (y : Space 4) : FormSpace :=
  PiLp.single 2 0 (f (Φ.coord y))

private theorem norm_pullFunction : ‖Φ.pullFunction f y‖ = ‖f (Φ.coord y)‖ :=
  PiLp.norm_single _ _ _ _

private theorem pullFunction_zero (f : M → ℍ[ℝ]) (y : Space 4) :
    Φ.pullFunction f y 0 = f (Φ.coord y) := by simp [pullFunction]

private theorem pullFunction_succ (f : M → ℍ[ℝ]) (y : Space 4) (i : Fin 3) :
    Φ.pullFunction f y i.succ = 0 := by simp [pullFunction]

private theorem contDiffOn_pullFunction (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) :
    ContDiffOn ℝ ∞ (Φ.pullFunction f) (slab (Ioi 0)) := by
  have h := (hf.comp_contMDiffOn Φ.contMDiffOn_coord).contDiffOn
  refine (contDiffOn_piLp 2).2 fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [pullFunction_zero]
    exact h
  · simp only [pullFunction_succ]
    exact contDiffOn_const

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] {he : IsLocalFrameOn I E ∞ e univ}

/-- The covariant derivatives in the coordinates of the end. -/
private theorem sum_covD_pullFunction (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) (hy : 0 < y 0) :
    ∑ j, ‖covD coefficientBracket (formConnection (Φ.form he A)) j (Φ.pullFunction f) y‖ ^ 2 =
      ‖covForm e A f (Φ.coord y)‖ ^ 2 := by
  have hd := differentiableAt_of_contDiffOn (isOpen_slab isOpen_Ioi)
    (Φ.contDiffOn_pullFunction hf) hy
  have h (j : Fin 4) : covD coefficientBracket (formConnection (Φ.form he A)) j
      (Φ.pullFunction f) y = PiLp.single 2 0
        (∑ l, Φ.turnAt y j l • covForm e A f (Φ.coord y) l) := by
    ext i : 1
    rw [covD_apply hd]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [pullFunction_zero, covD, Φ.pd_comp_coord (hf.mdifferentiableAt (by simp)) hy,
        quaternionBracket_apply, Φ.form_apply hy, covForm_apply, smul_add, Finset.sum_add_distrib,
        Ring.lie_def, smul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum,
        smul_mul_assoc, mul_smul_comm, PiLp.single_apply, if_true]
      rfl
    · simp [pullFunction_succ, covD, pd_const]
  simp only [h, PiLp.norm_single]
  rw [PiLp.norm_sq_eq_of_L2]
  exact sum_norm_sum_smul_sq (Matrix.mem_specialOrthogonalGroup_iff.1 (Φ.turn_mem _)).1 _

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- Twisted functions in the coordinates of the end are twisted sections. -/
private theorem isTwistedSection_pullFunction (hf : IsTwistedTest I q f) {J : Set ℝ}
    (hJ : J ⊆ Ioi 0) (g h : G) :
    IsTwistedSection Φ.length ![Φ.step g, Φ.step h] ![q g, q h] J (Φ.pullFunction f) where
  contDiffOn := (Φ.contDiffOn_pullFunction hf.contMDiff).mono fun _ hx => hJ hx
  mem x _ := Fin.cases (by rw [pullFunction_zero]; exact hf.re_eq_zero _)
    fun i => by rw [pullFunction_succ]; rfl
  apply_add k i x hx := by
    have h1 (g : G) : Φ.pullFunction f (x + Φ.step g) i =
        q g * Φ.pullFunction f x i * (q g)⁻¹ := by
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [pullFunction_zero, pullFunction_zero, step, Φ.coord_add g (hJ hx)]
        exact hf.isTwisted g _
      · simp [pullFunction_succ]
    fin_cases k
    · exact h1 g
    · exact h1 h
  isSlicePeriodic x hx n := by rw [pullFunction, Φ.coord_add_int (hJ hx), pullFunction]

variable [BoundarylessManifold I M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {g h : G} {L m R t₀ t₁ : ℝ}

/-- **The bound on an end**, with a weight which only depends on the time. -/
theorem setIntegral_region_le_covForm (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hA : IsConnection I q A) (hgh : q g * q h = -(q h * q g)) (hR : 0 ≤ R)
    (hm : ∀ t x, R < t → ∀ i j, ‖curvature he A i j (Φ.toFun (t, x))‖ ≤ m)
    (hL : ∀ k, ∑ j, |(![Φ.step g, Φ.step h] : Fin 2 → Space 4) k j| ≤ L)
    (hLm : L * (L * (4 * m)) ≤ 1) (hf : IsTwistedTest I q f) {ψ : M → ℝ} {φ : ℝ → ℝ}
    (hψ : Continuous ψ) (hφ : Continuous φ) (hφ0 : ∀ t, 0 ≤ φ t)
    (hψφ : ∀ t x, 0 < t → ψ (Φ.toFun (t, x)) = φ t) (h0 : R < t₀) (h01 : t₀ ≤ t₁)
    (hφt : ∀ t ∉ Ioc t₀ t₁, φ t = 0) :
    ∫ x in Φ.region, ψ x * ‖f x‖ ^ 2 ∂frameVolume e ≤
      4 * L ^ 2 * ∫ x in Φ.region, ψ x * ‖covForm e A f x‖ ^ 2 ∂frameVolume e := by
  have hF := Φ.isAlmostFlat_form (he := he) ht hA hgh hR hm
  have hv := Φ.isTwistedSection_pullFunction hf (J := Ioi R) (fun _ hx => hR.trans_lt hx) g h
  set N : Space 4 → ℝ := fun y =>
    ∑ j, ‖covD coefficientBracket (formConnection (Φ.form he A)) j (Φ.pullFunction f) y‖ ^ 2
  have hmean {u : M → ℝ} {U : Space 4 → ℝ} (hu : Continuous u)
      (hU : ∀ y : Space 4, 0 < y 0 → u (Φ.coord y) = U y) :
      ∫ x in Φ.region, ψ x * u x ∂frameVolume e =
        (∏ i, Φ.length i) * ∫ t in t₀..t₁, φ t * sliceMean Φ.length U t := by
    rw [Φ.setIntegral_region_eq he (f := fun x => ψ x * u x) (hψ.mul hu) (hR.trans_lt h0) h01
      fun t x ht ht' => by rw [hψφ t x ht, hφt t ht', zero_mul]]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le h01] at ht
    have ht0 : 0 < t := hR.trans_lt (h0.trans_le ht.1)
    rw [← sliceMean_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hy : 0 < torusPoint Φ.length (t, y) 0 := by rwa [torusPoint_apply_zero]
    show ψ (Φ.coord _) * u (Φ.coord _) = φ t * U _
    rw [hU _ hy, coord, torusCoord_torusPoint Φ.length_pos, hψφ t y ht0]
  have hcont {U : Space 4 → ℝ} (hU : ContDiffOn ℝ ∞ U (slab (Ioi R))) :
      IntervalIntegrable (fun t => φ t * sliceMean Φ.length U t) volume t₀ t₁ :=
    ContinuousOn.intervalIntegrable_of_Icc h01 (hφ.continuousOn.mul fun t ht =>
      (hasDerivAt_sliceMean isOpen_Ioi hU (h0.trans_le ht.1)).continuousAt.continuousWithinAt)
  rw [hmean (u := fun x => ‖f x‖ ^ 2) (hf.contMDiff.continuous.norm.pow 2)
      (U := fun y => ‖Φ.pullFunction f y‖ ^ 2) (fun y _ => by rw [norm_pullFunction]),
    hmean (u := fun x => ‖covForm e A f x‖ ^ 2)
      ((continuous_covForm he (fun i => (hA i).1.continuous) hf.contMDiff).norm.pow 2) (U := N)
      (fun y hy => (Φ.sum_covD_pullFunction hf.contMDiff hy).symm), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => (Φ.length_pos i).le)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on h01 (hcont (hv.contDiffOn.norm_sq ℝ))
    ((hcont ?_).const_mul _) fun t ht => ?_
  · exact ContDiffOn.sum fun j _ => (contDiffOn_covD (isOpen_slab isOpen_Ioi)
      (contDiffOn_formConnection hF.contDiffOn) hv.contDiffOn j).norm_sq ℝ
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hF.sliceMean_norm_sq_le hv hL hLm (h0.trans_le ht.1)) (hφ0 t)

end TorusEnd

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M] {κ : Type*} {τ : M → ℝ}
  {Φ : κ → TorusEnd e G} {g g' : G}

omit [TopologicalSpace M] [BorelSpace M] [T2Space M] in
/-- The norm in `L²` as an integral. -/
private theorem eLpNorm_two_eq {V : Type*} [NormedAddCommGroup V] {μ : Measure M} {u : M → V}
    (hu : MemLp u 2 μ) : eLpNorm u 2 μ = ENNReal.ofReal √(∫ x, ‖u x‖ ^ 2 ∂μ) := by
  rw [hu.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  simp

/-- **Twisted functions are bounded far out by their covariant derivatives** for all connections
with small curvature there. -/
theorem IsTorusTime.exists_eLpNorm_restrict_le [Finite κ] (h : IsTorusTime τ Φ)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (hgg : q g * q g' = -(q g' * q g)) :
    ∃ (m : ℝ) (C : ℝ≥0), 0 < m ∧ ∀ A : Fin 4 → M → ℍ[ℝ], IsConnection I q A → ∀ R, 0 ≤ R →
      (∀ x, R < τ x → ∀ i j, ‖curvature he A i j x‖ ≤ m) → ∀ f, IsTwistedTest I q f →
        eLpNorm f 2 ((frameVolume e).restrict {x | R + 2 < τ x}) ≤
          C * eLpNorm (covForm e A f) 2 (frameVolume e) := by
  cases nonempty_fintype κ
  set s : κ → Fin 2 → Space 4 := fun k => ![(Φ k).step g, (Φ k).step g']
  set L := ∑ k, ∑ i, ∑ j, |s k i j|
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => abs_nonneg _
  have hLk (k : κ) (i : Fin 2) : ∑ j, |s k i j| ≤ L :=
    (Finset.single_le_sum (f := fun i => ∑ j, |s k i j|) (fun i _ => Finset.sum_nonneg fun j _ =>
      abs_nonneg _) (Finset.mem_univ i)).trans (Finset.single_le_sum
        (f := fun k => ∑ i, ∑ j, |s k i j|) (fun k _ => Finset.sum_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ k))
  refine ⟨(4 * (L ^ 2 + 1))⁻¹, (2 * L).toNNReal, by positivity, fun A hA R hR hm f hf => ?_⟩
  have hLm : L * (L * (4 * (4 * (L ^ 2 + 1))⁻¹)) ≤ 1 := by
    have h1 : 4 * (4 * (L ^ 2 + 1))⁻¹ = (L ^ 2 + 1)⁻¹ := by field_simp
    rw [h1, ← mul_assoc, ← sq, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have := isLocallyFiniteMeasure_frameVolume he
  -- the weight
  obtain ⟨t₁, ht₁, hft₁⟩ : ∃ t₁, R + 1 ≤ t₁ ∧ ∀ x, t₁ < τ x → f x = 0 := by
    obtain ⟨b, hb⟩ := hf.hasCompactSupport.isCompact.bddAbove_image
      h.contMDiff.continuous.continuousOn
    refine ⟨max b (R + 1), le_max_right _ _, fun x hx => image_eq_zero_of_notMem_tsupport fun hxf =>
      ((le_max_left b _).trans_lt hx).not_ge (hb (mem_image_of_mem τ hxf))⟩
  set φ : ℝ → ℝ := fun t => (1 - stepCutoff (R + 1) t) * stepCutoff t₁ t
  have hφ : Continuous φ := (continuous_const.sub (contDiff_stepCutoff _).continuous).mul
    (contDiff_stepCutoff _).continuous
  have hφ0 (t : ℝ) : 0 ≤ φ t :=
    mul_nonneg (sub_nonneg.2 (stepCutoff_le_one _ _)) (stepCutoff_nonneg _ _)
  have hφ1 (t : ℝ) : φ t ≤ 1 :=
    mul_le_one₀ (by linarith [stepCutoff_nonneg (R + 1) t]) (stepCutoff_nonneg _ _)
      (stepCutoff_le_one _ _)
  have hφt (t : ℝ) (ht : t ∉ Ioc (R + 1) (t₁ + 1)) : φ t = 0 := by
    rcases le_or_gt t (R + 1) with h1 | h1
    · simp [φ, stepCutoff_eq_one h1]
    · simp [φ, stepCutoff_eq_zero (not_le.1 fun h2 => ht ⟨h1, h2⟩).le]
  have hψ : Continuous fun x => φ (τ x) := hφ.comp h.contMDiff.continuous
  have hcov := continuous_covForm he (fun i => (hA i).1.continuous) hf.contMDiff
  have hsum {u : M → ℝ} (hu : Continuous u) (huc : HasCompactSupport u) :
      ∫ x, φ (τ x) * u x ∂frameVolume e =
        ∑ k, ∫ x in (Φ k).region, φ (τ x) * u x ∂frameVolume e := by
    refine (h.integral_eq_sum he ((hψ.mul hu).integrable_of_hasCompactSupport huc.mul_left)
      fun x hx => ?_).trans (Finset.sum_congr rfl fun k _ =>
        ((Φ k).setIntegral_region he (hψ.mul hu).aestronglyMeasurable).symm)
    exact mul_eq_zero_of_left (hφt _ fun h1 => by linarith [h1.1]) _
  have hle : ∫ x in {x | R + 2 < τ x}, ‖f x‖ ^ 2 ∂frameVolume e ≤
      4 * L ^ 2 * ∫ x, ‖covForm e A f x‖ ^ 2 ∂frameVolume e := by
    have hfc : HasCompactSupport fun x => ‖f x‖ ^ 2 :=
      hf.hasCompactSupport.comp_left (g := fun p => ‖p‖ ^ 2) (by simp)
    have hcc : HasCompactSupport fun x => ‖covForm e A f x‖ ^ 2 :=
      (hasCompactSupport_covForm A hf.hasCompactSupport).comp_left (g := fun p => ‖p‖ ^ 2) (by simp)
    have hf2 := hf.contMDiff.continuous.norm.pow 2
    calc ∫ x in {x | R + 2 < τ x}, ‖f x‖ ^ 2 ∂frameVolume e
        = ∫ x in {x | R + 2 < τ x}, φ (τ x) * ‖f x‖ ^ 2 ∂frameVolume e := by
          refine setIntegral_congr_fun
            (isOpen_lt continuous_const h.contMDiff.continuous).measurableSet fun x hx => ?_
          rcases le_or_gt (τ x) t₁ with h1 | h1
          · have h2 : R + 2 < τ x := hx
            simp [φ, stepCutoff_eq_one h1, stepCutoff_eq_zero (r := R + 1) (t := τ x) (by linarith)]
          · simp [hft₁ x h1]
      _ ≤ ∫ x, φ (τ x) * ‖f x‖ ^ 2 ∂frameVolume e :=
          setIntegral_le_integral ((hψ.mul hf2).integrable_of_hasCompactSupport hfc.mul_left)
            (ae_of_all _ fun x => mul_nonneg (hφ0 _) (by positivity))
      _ = ∑ k, ∫ x in (Φ k).region, φ (τ x) * ‖f x‖ ^ 2 ∂frameVolume e := hsum hf2 hfc
      _ ≤ ∑ k, 4 * L ^ 2 * ∫ x in (Φ k).region, φ (τ x) * ‖covForm e A f x‖ ^ 2 ∂frameVolume e :=
          Finset.sum_le_sum fun k _ => (Φ k).setIntegral_region_le_covForm he ht hA hgg hR
            (fun t x ht i j => hm _ (by rwa [h.height k t x (hR.trans_lt ht)]) i j) (hLk k) hLm hf
            hψ hφ hφ0 (fun t x ht => by rw [h.height k t x ht]) (by linarith) (by linarith) hφt
      _ = 4 * L ^ 2 * ∫ x, φ (τ x) * ‖covForm e A f x‖ ^ 2 ∂frameVolume e := by
          rw [← Finset.mul_sum, ← hsum (u := fun x => ‖covForm e A f x‖ ^ 2) (hcov.norm.pow 2) hcc]
      _ ≤ 4 * L ^ 2 * ∫ x, ‖covForm e A f x‖ ^ 2 ∂frameVolume e := by
          refine mul_le_mul_of_nonneg_left (integral_mono
            ((hψ.mul (hcov.norm.pow 2)).integrable_of_hasCompactSupport hcc.mul_left)
            ((hcov.norm.pow 2).integrable_of_hasCompactSupport hcc) fun x => ?_) (by positivity)
          exact mul_le_of_le_one_left (by positivity) (hφ1 _)
  have hf2 : MemLp f 2 (frameVolume e) :=
    hf.contMDiff.continuous.memLp_of_hasCompactSupport hf.hasCompactSupport
  rw [eLpNorm_two_eq (hf2.restrict _), eLpNorm_two_eq (hcov.memLp_of_hasCompactSupport
    (hasCompactSupport_covForm A hf.hasCompactSupport))]
  refine (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hle)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), show 4 * L ^ 2 = (2 * L) ^ 2 by ring,
    Real.sqrt_sq (by positivity), ENNReal.ofReal_mul (by positivity)]
  rfl

end FurtherProofs.PropertyP
