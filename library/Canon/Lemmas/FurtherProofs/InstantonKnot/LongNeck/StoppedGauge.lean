/-
Gauge transformations which nearly preserve a constant connection are stopped in time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.StopTime

/-!
# Stopped gauge transformations

On a slab of the cylinder over a closed three-manifold let a gauge transformation nearly preserve a
connection which is constant in time and has a gap, in the sense of `L²` and `L⁴`.  At some time it
is close to `1` or to `-1`.  There it is stopped, so that it is defined at all later times.

## Main results

* `FurtherProofs.InstantonKnot.norm_covForm_comp_le`: sections with a changed time.
* `FurtherProofs.InstantonKnot.QuaternionBundle.HasGap.exists_hold`: the stopped gauge
  transformation.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Functions of the second variable on a product with an interval. -/
private theorem eLpNorm_comp_snd_le {N : Type*} [MeasurableSpace N] {ν : Measure N} [SFinite ν]
    {f : N → ℝ} (hf : AEStronglyMeasurable f ν) {a b : ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ⊤)
    (hab : a + 1 ≤ b) : eLpNorm (fun p : ℝ × N => f p.2) q ((volume.restrict (Ioo a b)).prod ν) ≤
      ENNReal.ofReal (b - a) * eLpNorm f q ν := by
  have h0 : q ≠ 0 := (one_pos.trans_le hq).ne'
  have h1 : ((volume.restrict (Ioo a b)).prod ν).map Prod.snd = ENNReal.ofReal (b - a) • ν := by
    rw [Measure.map_snd_prod, Measure.restrict_apply_univ, Real.volume_Ioo]
  have h2 : eLpNorm (fun p : ℝ × N => f p.2) q ((volume.restrict (Ioo a b)).prod ν) =
      eLpNorm f q (ENNReal.ofReal (b - a) • ν) := by
    rw [← h1]
    exact (eLpNorm_map_measure (by rw [h1]; exact hf.smul_measure _)
      measurable_snd.aemeasurable).symm
  rw [h2, eLpNorm_smul_measure_of_ne_top hq', smul_eq_mul]
  refine mul_le_mul' ((ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 (by linarith))
    ?_).trans_eq (ENNReal.rpow_one _)) le_rfl
  rw [ENNReal.toReal_div, ENNReal.toReal_one]
  exact (div_le_one (ENNReal.toReal_pos h0 hq')).2 (by simpa using ENNReal.toReal_mono hq' hq)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {w : ℝ × N → ℍ[ℝ]}

/-- The covariant derivative of a section of the cylinder. -/
private theorem norm_covForm_liftForm_sq {p : ℝ × N} (hw : F.cylinder.IsDiffAt w p) :
    ‖F.cylinder.covForm (fun p => liftForm (X p.2)) w p‖ ^ 2 =
      ‖deriv (fun t => w (t, p.2)) p.1‖ ^ 2 + ‖F.covForm X (fun y => w (p.1, y)) p.2‖ ^ 2 := by
  have h1 : F.cylinder.deriv 0 w p = _ := MetricBundle.cylinder_deriv_zero hw
  have h2 (i : Fin 3) : F.cylinder.deriv i.succ w p = _ := MetricBundle.cylinder_deriv_succ hw i
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  simp only [QuaternionBundle.covForm_apply, h1, h2]
  simp [liftForm, Ring.lie_def]

/-- **A section with a changed time.** -/
theorem norm_covForm_comp_le {θ : ℝ → ℝ} {p : ℝ × N} {K : ℝ} (hK : 1 ≤ K)
    (hθ : ContDiff ℝ ∞ θ) (hθK : |deriv θ p.1| ≤ K) (hw : F.cylinder.IsSmoothAt w (θ p.1, p.2)) :
    F.cylinder.IsSmoothAt (fun p => w (θ p.1, p.2)) p ∧
      ‖F.cylinder.covForm (fun p => liftForm (X p.2)) (fun p => w (θ p.1, p.2)) p‖ ≤
        K * ‖F.cylinder.covForm (fun p => liftForm (X p.2)) w (θ p.1, p.2)‖ := by
  have h1 : F.cylinder.IsSmoothAt (fun p => w (θ p.1, p.2)) p :=
    ContMDiffAt.comp (f := fun p : ℝ × N => (θ p.1, p.2)) p hw
      (((hθ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt)
  refine ⟨h1, ?_⟩
  have h2 : deriv (fun t => w (θ t, p.2)) p.1 =
      deriv θ p.1 • deriv (fun t => w (t, p.2)) (θ p.1) :=
    ((MetricBundle.hasDerivAt_cylinder hw.isDiffAt).differentiableAt.hasDerivAt.scomp p.1
      (hθ.differentiable (by simp) p.1).hasDerivAt).deriv
  have h0 : 0 ≤ K := zero_le_one.trans hK
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, norm_covForm_liftForm_sq h1.isDiffAt, norm_covForm_liftForm_sq hw.isDiffAt, mul_add]
  refine add_le_add ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hK))
  show ‖deriv (fun t => w (θ t, p.2)) p.1‖ ^ 2 ≤ _
  rw [h2, norm_smul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hθK 2) (by positivity)

section Product

variable {N : Type*} [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N]
  {ν : Measure N} [SFinite ν] {f : ℝ × N → ℝ} {η : ℝ≥0} [SecondCountableTopology N]

/-- A time at which a function has a small norm. -/
private theorem exists_eLpNorm_slice_le (hf : ContinuousOn f (Ioo (-1) 1 ×ˢ univ))
    (h : eLpNorm f 4 ((volume.prod ν).restrict (Ioo (-1) 1 ×ˢ univ)) ≤ η) :
    ∃ s ∈ Ioo (-1 / 2 : ℝ) (-1 / 4), eLpNorm (fun y => f (s, y)) 4 ν ≤ 2 * η := by
  set J : Set ℝ := Ioo (-1 / 2) (-1 / 4)
  have hJ : J ×ˢ univ ⊆ (Ioo (-1) 1 ×ˢ univ : Set (ℝ × N)) :=
    prod_mono_left (Ioo_subset_Ioo (by norm_num) (by norm_num))
  have hr : (volume.prod ν).restrict (J ×ˢ univ) = (volume.restrict J).prod ν := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hm : AEMeasurable (fun p => ‖f p‖ₑ ^ (4 : ℝ)) ((volume.restrict J).prod ν) := by
    rw [← hr]
    exact ((hf.mono hJ).aemeasurable (measurableSet_Ioo.prod .univ)).enorm.pow_const _
  have h1 (μ : Measure (ℝ × N)) : eLpNorm f 4 μ = (∫⁻ p, ‖f p‖ₑ ^ (4 : ℝ) ∂μ) ^ (1 / (4 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)]
    simp
  have h2 : ∫⁻ t in J, ∫⁻ y, ‖f (t, y)‖ₑ ^ (4 : ℝ) ∂ν ≤ (η : ℝ≥0∞) ^ (4 : ℝ) := by
    rw [← lintegral_prod _ hm, ← hr]
    refine (lintegral_mono_set hJ).trans ?_
    rwa [h1, one_div, ENNReal.rpow_inv_le_iff (by norm_num)] at h
  have hJv : volume J = ENNReal.ofReal (1 / 4) := by
    rw [Real.volume_Ioo]
    norm_num
  obtain ⟨s, hs, h3⟩ := exists_le_setLAverage (μ := volume) (s := J) (by simp [hJv]) (by simp [hJv])
    hm.lintegral_prod_right'
  refine ⟨s, hs, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp), ENNReal.toReal_ofNat, one_div,
    ENNReal.rpow_inv_le_iff (by norm_num)]
  refine h3.trans ?_
  have h4 : (1 : ℝ≥0∞) ≤ 2 ^ (4 : ℝ) * ENNReal.ofReal (1 / 4) := by
    rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos two_pos,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.one_le_ofReal]
    norm_num
  rw [setLAverage_eq, hJv, ENNReal.div_le_iff (by simp) (by simp), ENNReal.mul_rpow_of_nonneg _ _
    (by norm_num), mul_right_comm]
  exact h2.trans (le_mul_of_one_le_left' h4)

variable [CompactSpace N] [ν.IsOpenPosMeasure]

/-- At near times the function is not much larger. -/
private theorem exists_forall_le_add (hf : ContinuousOn f (Ioo (-1) 1 ×ˢ univ)) (hf0 : ∀ p, 0 ≤ f p)
    (h : eLpNorm f 4 ((volume.prod ν).restrict (Ioo (-1) 1 ×ˢ univ)) ≤ η) {s : ℝ}
    (hs : s ∈ Ioo (-1 / 2 : ℝ) (-1 / 4)) :
    ∃ d ∈ Ioc (0 : ℝ) (1 / 8), ∀ t ∈ Icc s (s + d), ∀ y, f (t, y) ≤ f (s, y) + η := by
  have hO : IsOpen (Ioo (-1) 1 ×ˢ univ : Set (ℝ × N)) := isOpen_Ioo.prod isOpen_univ
  rcases eq_or_ne η 0 with rfl | hη
  · have h1 : f =ᵐ[(volume.prod ν).restrict (Ioo (-1) 1 ×ˢ univ)] 0 :=
      (eLpNorm_eq_zero_iff (hf.aestronglyMeasurable hO.measurableSet) (by simp)).1
        (nonpos_iff_eq_zero.1 h)
    have h2 := Measure.eqOn_open_of_ae_eq h1 hO hf continuousOn_const
    refine ⟨1 / 8, by norm_num, fun t ht y => ?_⟩
    rw [h2 (x := (t, y)) ⟨⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩, mem_univ y⟩]
    simpa using hf0 (s, y)
  · have h1 : ∀ᶠ t in 𝓝 s, ∀ y ∈ univ, f (t, y) ≤ f (s, y) + η := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
      have hsy : Ioo (-1) 1 ×ˢ univ ∈ 𝓝 (s, y) :=
        hO.mem_nhds ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, mem_univ y⟩
      have h2 : ContinuousAt (fun p : ℝ × N => f (s, p.2)) (s, y) :=
        ContinuousAt.comp (f := fun p : ℝ × N => (s, p.2)) (hf.continuousAt hsy)
          (continuousAt_const.prodMk continuousAt_snd)
      have h3 := ((hf.continuousAt hsy).sub h2).eventually_lt_const (u := (η : ℝ))
        (by simpa using hη.bot_lt)
      filter_upwards [h3] with p (hp : f p - f (s, p.2) < η)
      exact (sub_lt_iff_lt_add'.1 hp).le
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min (ε / 2) (1 / 8), ⟨by positivity, min_le_right _ _⟩, fun t ht y => h2 ?_ y trivial⟩
    rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2, min_le_left (ε / 2) (1 / 8)]

/-- Small powers of a number. -/
private theorem rpow_le_one_add (x : ℝ≥0∞) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : x ^ a ≤ 1 + x :=
  (ENNReal.rpow_le_rpow le_add_self h0).trans ((ENNReal.rpow_le_rpow_of_exponent_le le_self_add
    h1).trans_eq (ENNReal.rpow_one _))

omit [TopologicalSpace N] [BorelSpace N] [SecondCountableTopology N] [SFinite ν] in
/-- The norms in `L²` and `L⁴` on a space of finite volume. -/
private theorem eLpNorm_le_mul {g : N → ℝ} (hg : AEStronglyMeasurable g ν) {q : ℝ≥0∞}
    (hq : q ∈ ({2, 4} : Set ℝ≥0∞)) : eLpNorm g q ν ≤ (1 + ν univ) * eLpNorm g 4 ν := by
  rcases hq with rfl | rfl
  · rw [mul_comm]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hg).trans
      (mul_le_mul' le_rfl (rpow_le_one_add _ ?_ ?_)) <;> norm_num
  · exact le_mul_of_one_le_left' le_self_add

end Product

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]

/-- **Gauge transformations which are stopped in time.**  A gauge transformation which nearly
preserves a constant connection with a gap is stopped in time, where it is close to `1` or to
`-1`. -/
theorem QuaternionBundle.HasGap.exists_hold {c : ℝ≥0} (hc : F.HasGap X c) (hX : F.IsConnection X) :
    ∃ C η₀ : ℝ≥0, 0 < η₀ ∧ ∀ (w : ℝ × N → ℍ[ℝ]) (η : ℝ≥0), η ≤ η₀ →
      (∀ p : ℝ × N, |p.1| < 1 → F.cylinder.IsSmoothAt w p ∧ ‖w p‖ = 1) →
      (∀ q ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm (F.cylinder.covForm (fun p => liftForm (X p.2)) w) q
        (T.cylinder.volume.restrict (Ioo (-1) 1 ×ˢ univ)) ≤ η) →
      ∃ (w' : ℝ × N → ℍ[ℝ]) (ς : ℍ[ℝ]), (ς = 1 ∨ ς = -1) ∧
        (∀ p : ℝ × N, -1 < p.1 → F.cylinder.IsSmoothAt w' p ∧ ‖w' p‖ = 1) ∧
        (∀ p : ℝ × N, p.1 ≤ -1 / 2 → w' p = w p) ∧ (∀ p : ℝ × N, 0 ≤ p.1 → ‖w' p - ς‖ ≤ C * η) ∧
        (∀ K : ℝ, (∀ p : ℝ × N, |p.1| < 1 →
          ‖F.cylinder.covForm (fun p => liftForm (X p.2)) w p‖ ≤ K) → ∀ p : ℝ × N, -1 < p.1 →
            ‖F.cylinder.covForm (fun p => liftForm (X p.2)) w' p‖ ≤ C * K) ∧
        ∀ q ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm (F.cylinder.covForm (fun p => liftForm (X p.2)) w') q
          (T.cylinder.volume.restrict (Ioo (-1) 3 ×ˢ univ)) ≤ C * η := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact H N
  obtain ⟨K, hK1, hK⟩ := exists_abs_deriv_stopTime_le
  obtain ⟨C₁, hC₁⟩ := hc.exists_enorm_le hX.1 (p := 4) (by norm_num) (by norm_num) (by simp)
  have hA : F.cylinder.forms.IsSmooth fun p : ℝ × N => liftForm (X p.2) :=
    MetricBundle.isSmooth_forms_cylinder_iff.2 ⟨MetricBundle.isSmooth_zero, hX.path.isSmooth⟩
  set V : ℝ≥0 := (1 + T.volume univ).toNNReal with hVdef
  have hV : (V : ℝ≥0∞) = 1 + T.volume univ := ENNReal.coe_toNNReal (by simp)
  set C : ℝ≥0 := max (4 * C₁) (K.toNNReal * (1 + 4 * (V * (2 + V))))
  refine ⟨C, (2 * (4 * C₁ + 1))⁻¹, by positivity, fun w η hη hw hf => ?_⟩
  set f : ℝ × N → ℝ := fun p => ‖F.cylinder.covForm (fun p => liftForm (X p.2)) w p‖
  have hfc : ContinuousOn f (Ioo (-1) 1 ×ˢ univ) := fun p hp => by
    have h1 : (F.cylinder.recentre hA).IsSmoothAt w p := (hw p (abs_lt.2 hp.1)).1
    have h2 := h1.gradient.continuousAt_norm.continuousWithinAt (s := Ioo (-1) 1 ×ˢ univ)
    rwa [QuaternionBundle.gradient_recentre] at h2
  have hf4 : eLpNorm f 4 ((volume.prod T.volume).restrict (Ioo (-1) 1 ×ˢ univ)) ≤ η := by
    rw [← T.volume_cylinder, eLpNorm_norm]
    exact hf 4 (by simp)
  obtain ⟨s, hs, hs4⟩ := exists_eLpNorm_slice_le hfc hf4
  obtain ⟨d, hd, hds⟩ := exists_forall_le_add hfc (fun p => norm_nonneg _) hf4 hs
  -- the slice at the time `s`
  have hsmem (y : N) : |((s, y) : ℝ × N).1| < 1 := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  set u : N → ℍ[ℝ] := fun y => w (s, y)
  have hu : u ∈ F.gaugeGroup := ⟨MetricBundle.isSmooth_iff.2 fun y =>
    ContMDiffAt.comp (f := fun y => (s, y)) y (hw _ (hsmem y)).1
      (contMDiffAt_const.prodMk contMDiffAt_id), fun y => (hw _ (hsmem y)).2⟩
  have huf (y : N) : ‖F.covForm X u y‖ ≤ f (s, y) := by
    refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
    rw [norm_covForm_liftForm_sq (hw _ (hsmem y)).1.isDiffAt]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hsign (y : N) : ‖u y - 1‖ ≤ 4 * C₁ * η ∨ ‖u y + 1‖ ≤ 4 * C₁ * η := by
    have h1 : ‖u y - star (u y)‖ₑ ≤ ((4 * C₁ * η : ℝ≥0) : ℝ≥0∞) := by
      refine (hC₁ (fun z => u z - star (u z)) ⟨hu.1.sub (QuaternionBundle.isSmooth_star hu.1),
        HasCompactSupport.of_compactSpace _, fun z => by simp⟩ y).trans ?_
      have h2 : eLpNorm (F.covForm X fun z => u z - star (u z)) 4 T.volume ≤ 2 * (2 * η) := by
        refine le_trans (eLpNorm_mono_real (g := fun y => 2 * f (s, y)) fun z => ?_)
          ((eLpNorm_const_smul (2 : ℝ) (fun y => f (s, y)) 4 T.volume).le.trans ?_)
        · refine (QuaternionBundle.norm_covForm_sub_star_le (fun i => hX.2 z i)
            (hu.1.isDiffAt z)).trans (mul_le_mul_of_nonneg_left ((le_of_eq ?_).trans (huf z))
              two_pos.le)
          refine congrArg norm (PiLp.ext fun i => ?_)
          rw [QuaternionBundle.defect_apply, QuaternionBundle.covForm_apply, Ring.lie_def,
            add_sub_assoc]
        · rw [Real.enorm_of_nonneg two_pos.le, ENNReal.ofReal_ofNat]
          exact mul_le_mul' le_rfl hs4
      refine (mul_le_mul' le_rfl h2).trans_eq ?_
      push_cast
      ring
    have h2 : ‖u y - star (u y)‖ ≤ 4 * C₁ * η := by
      rw [← toReal_enorm]
      exact ENNReal.toReal_le_coe_of_le_coe h1
    exact (QuaternionBundle.norm_sub_one_le_or (hu.2 y)).imp (fun h => h.trans h2)
      fun h => h.trans h2
  have hδ : 4 * C₁ * η < (1 : ℝ) := by
    have h1 : (η : ℝ) * (2 * (4 * C₁ + 1)) ≤ 1 := by
      exact_mod_cast (NNReal.le_inv_iff_mul_le (by positivity)).1 hη
    nlinarith [η.coe_nonneg, mul_nonneg C₁.coe_nonneg η.coe_nonneg]
  obtain ⟨ς, hς, hus⟩ : ∃ ς : ℍ[ℝ], (ς = 1 ∨ ς = -1) ∧ ∀ y, ‖u y - ς‖ ≤ 4 * C₁ * η := by
    rcases QuaternionBundle.forall_norm_sub_le_or (F := F) (v := 1) isPreconnected_univ
      (fun y _ => ⟨hu.1.isSmoothAt y, hu.2 y⟩)
      (fun y _ => QuaternionBundle.isSmooth_one.isSmoothAt y) hδ (fun y _ => hsign y) with h | h
    · exact ⟨1, .inl rfl, fun y => h y trivial⟩
    · exact ⟨-1, .inr rfl, fun y => by simpa using h y trivial⟩
  -- the stopped section
  have hθ {t : ℝ} (ht : -1 < t) : |stopTime s d t| < 1 := by
    rcases le_or_gt t s with h | h
    · rw [stopTime_of_le hd.1 h]
      exact abs_lt.2 ⟨ht, by linarith [hs.2]⟩
    · have h1 := stopTime_mem hd.1 h.le
      exact abs_lt.2 ⟨by linarith [h1.1, hs.1], by linarith [h1.2, hs.2, hd.2]⟩
  have hcov {p : ℝ × N} (hp : -1 < p.1) := norm_covForm_comp_le (X := X) hK1 (contDiff_stopTime s d)
    (hK s d p.1 hd.1) (hw (stopTime s d p.1, p.2) (hθ hp)).1
  refine ⟨fun p => w (stopTime s d p.1, p.2), ς, hς, fun p hp => ⟨(hcov hp).1, (hw _ (hθ hp)).2⟩,
    fun p hp => ?_, fun p hp => ?_, fun B hB p hp => ?_, fun q hq => ?_⟩
  · simp only [stopTime_of_le hd.1 (hp.trans hs.1.le)]
  · simp only [stopTime_of_ge hd.1 (show s + d ≤ p.1 by linarith [hs.2, hd.2])]
    refine (hus p.2).trans ?_
    exact_mod_cast mul_le_mul_left (le_max_left _ _) η
  · have h1 := hB (stopTime s d p.1, p.2) (hθ hp)
    refine (hcov hp).2.trans (mul_le_mul ?_ h1 (norm_nonneg _) C.2)
    have h2 : K.toNNReal ≤ C := (le_mul_of_one_le_right' le_self_add).trans (le_max_right _ _)
    exact (Real.le_coe_toNNReal K).trans (by exact_mod_cast h2)
  · have hq1 : 1 ≤ q := by rcases hq with rfl | rfl <;> norm_num
    have hq' : q ≠ ⊤ := by rcases hq with rfl | rfl <;> simp
    have hO : MeasurableSet (Ioo (-1) 1 ×ˢ univ : Set (ℝ × N)) := measurableSet_Ioo.prod .univ
    have hfs : Continuous fun y => f (s, y) := hfc.comp_continuous (by fun_prop) fun y =>
      ⟨abs_lt.1 (hsmem y), mem_univ y⟩
    have hg : Continuous fun y => f (s, y) + η := hfs.add continuous_const
    set G₁ : ℝ × N → ℝ := (Ioo (-1) 1 ×ˢ univ).indicator f
    set G₂ : ℝ × N → ℝ := fun p => f (s, p.2) + η
    have h1 : eLpNorm G₁ q (T.cylinder.volume.restrict (Ioo (-1) 3 ×ˢ univ)) ≤ η := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hO, Measure.restrict_restrict hO, eLpNorm_norm]
      exact (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)).trans
        (hf q hq)
    have h2 : eLpNorm G₂ q (T.cylinder.volume.restrict (Ioo (-1) 3 ×ˢ univ)) ≤
        4 * (V * (2 * η + V * η)) := by
      have h3 : eLpNorm (fun y => f (s, y) + η) 4 T.volume ≤ 2 * η + V * η := by
        refine (eLpNorm_add_le hfs.aestronglyMeasurable aestronglyMeasurable_const
          (by norm_num)).trans (add_le_add hs4 ?_)
        rw [eLpNorm_const' _ (by simp) (by simp), hV, mul_comm, Real.enorm_of_nonneg η.coe_nonneg,
          ENNReal.ofReal_coe_nnreal]
        exact mul_le_mul' (rpow_le_one_add _ (by norm_num) (by norm_num)) le_rfl
      rw [T.volume_cylinder, ← Measure.prod_restrict, Measure.restrict_univ]
      refine (eLpNorm_comp_snd_le hg.aestronglyMeasurable hq1 hq' (by norm_num)).trans
        (mul_le_mul' (by norm_num) ?_)
      refine (eLpNorm_le_mul hg.aestronglyMeasurable hq).trans ?_
      rw [← hV]
      exact mul_le_mul' le_rfl h3
    have h3 (p : ℝ × N) (hp : p ∈ Ioo (-1 : ℝ) 3 ×ˢ (univ : Set N)) :
        ‖F.cylinder.covForm (fun p => liftForm (X p.2)) (fun p => w (stopTime s d p.1, p.2)) p‖ ≤
          K * (G₁ p + G₂ p) := by
      refine (hcov hp.1.1).2.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      show f (stopTime s d p.1, p.2) ≤ _
      have h0 : 0 ≤ G₁ p := indicator_nonneg (fun _ _ => norm_nonneg _) p
      rcases le_or_gt p.1 s with h | h
      · have h4 : G₁ p = f p :=
          indicator_of_mem (show p ∈ Ioo (-1 : ℝ) 1 ×ˢ univ from
            ⟨⟨hp.1.1, by linarith [hs.2]⟩, mem_univ p.2⟩) f
        rw [stopTime_of_le hd.1 h, h4]
        exact le_add_of_nonneg_right (add_nonneg (norm_nonneg _) η.coe_nonneg)
      · exact (hds _ (stopTime_mem hd.1 h.le) p.2).trans (le_add_of_nonneg_left h0)
    refine (eLpNorm_mono_ae_real (ae_restrict_of_forall_mem (measurableSet_Ioo.prod .univ)
      h3)).trans ((eLpNorm_const_smul K (G₁ + G₂) q _).le.trans ?_)
    have h4 : AEStronglyMeasurable G₁ (T.cylinder.volume.restrict (Ioo (-1) 3 ×ˢ univ)) :=
      (aestronglyMeasurable_indicator_iff hO).2 (hfc.aestronglyMeasurable hO)
    have h5 : AEStronglyMeasurable G₂ (T.cylinder.volume.restrict (Ioo (-1) 3 ×ˢ univ)) :=
      (hg.comp continuous_snd).aestronglyMeasurable
    refine (mul_le_mul' le_rfl ((eLpNorm_add_le h4 h5 hq1).trans (add_le_add h1 h2))).trans ?_
    rw [Real.enorm_of_nonneg (by linarith)]
    refine le_trans (le_of_eq ?_) (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_right (4 * C₁)
      (K.toNNReal * (1 + 4 * (V * (2 + V)))))) le_rfl)
    rw [ENNReal.ofReal]
    push_cast
    ring

end FurtherProofs.InstantonKnot
