/-
The facts about the ends of a cylinder hold for small multiples of directions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.QuietEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.TermCombination
import Canon.Lemmas.FurtherProofs.Orbifold.Good.CriticalSet
import Canon.Lemmas.FurtherProofs.Orbifold.Universal.SliceGauge

/-!
# Quiet ends for small multiples of directions

Let all critical connections of a perturbed Chern-Simons function be regular, and let terms be added
which vanish near them.  Where a solution of the new equation has little energy, its slices are
close to critical connections, if the coefficients are small.  So the new terms vanish there, and
the facts about the ends which compactness uses hold with the same constants.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.IsRegular.exists_hasQuietEnds_add`
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (headForm_apply norm_tailForm_le tailForm timeSlice)

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I N] [I.Boundaryless] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {A : ℝ × N → FormSpace} {u : ℝ × N → ℍ[ℝ]} {t : ℝ}

/-- Gauge transformations over a slice. -/
private theorem slice_mem_gaugeGroup_of_forall
    (hu : ∀ y, F.cylinder.IsSmoothAt u (t, y) ∧ ‖u (t, y)‖ = 1) :
    (fun y => u (t, y)) ∈ F.gaugeGroup :=
  ⟨MetricBundle.isSmooth_iff.2 fun y => (hu y).1.slice, fun y => (hu y).2⟩

omit [I.Boundaryless] in
/-- The slice of a transform by a section which is differentiable there. -/
private theorem timeSlice_gaugeTransform_of_forall
    (hu : ∀ y, F.cylinder.IsDiffAt u (t, y)) : timeSlice (F.cylinder.gaugeTransform u A) t =
      F.gaugeTransform (fun y => u (t, y)) (timeSlice A t) :=
  funext fun y => PiLp.ext fun i =>
    congrArg (fun v => (u (t, y))⁻¹ * A (t, y) i.succ * u (t, y) + (u (t, y))⁻¹ * v)
      (MetricBundle.cylinder_deriv_succ (hu y) i)

end Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F} {ι : Type*} [Fintype ι]
  {R : ι → SliceTerm F} {A : ℝ × N → FormSpace}

omit [T2Space N] in
/-- The equation at a point of the cylinder. -/
theorem line_equation_eq_zero_iff (p : ℝ × N) : S.line.equation A p = 0 ↔ ∀ i,
    F.cylinder.selfDualCurvature A i p + S.toFun (timeSlice A p.1) p.2 i = 0 := by
  rw [Perturbation.equation, Pi.add_apply, line_toFun]
  refine ⟨fun h i => congrArg (fun a : FormSpace => a i.succ) h, fun h => PiLp.ext fun i => ?_⟩
  exact Fin.cases (add_zero 0) h i

/-- The energy of a connection in a part of the cylinder. -/
theorem ofReal_integral_sliceEnergy (hA : F.cylinder.IsConnection A) (a b : ℝ) :
    ENNReal.ofReal (∫ t in Ioo a b, F.sliceEnergy A t) = ∫⁻ p in Ioo a b ×ˢ univ,
      ENNReal.ofReal (∑ i : Fin 3, ‖F.cylinder.curvature A 0 i.succ p‖ ^ 2) ∂T.cylinder.volume := by
  have h1 := hA.continuous_sum_sq_curvature_zero
  have h2 := (h1.continuousOn.integrableOn_compact (μ := T.cylinder.volume)
    ((isCompact_Icc (a := a) (b := b)).prod isCompact_univ)).mono_set
      (prod_mono_left Ioo_subset_Icc_self)
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun p => by positivity)]
  rw [T.volume_cylinder] at h2 ⊢
  rw [setIntegral_prod _ h2, Measure.restrict_univ]
  rfl

variable [ConnectedSpace N]

omit [SecondCountableTopology N] in
/-- **The new terms vanish along solutions with little energy.** -/
theorem IsRegular.exists_toFun_eq_zero (hS : S.IsRegular) (hR : ∀ j, S.IsDirection (R j)) :
    ∃ ε > 0, ∀ᶠ c in 𝓝 (0 : ι → ℝ), ∀ A s,
      (S + combination R c).IsSolutionOn (Ioo (s - 1) (s + 1)) A →
        ∫ t in Ioo (s - 1) (s + 1), F.sliceEnergy A t ≤ ε →
          ∀ j, (R j).toFun (timeSlice A s) = 0 := by
  choose r hr0 hr using fun j => (hR j).exists_toFun_eq_zero
  obtain ⟨δ, hδ, C, hC, h⟩ := S.exists_norm_sub_le_gradient hS
  obtain ⟨K, hK⟩ := exists_add_combination_bound_le R S
  obtain ⟨ε, hε, C', hC', h'⟩ := exists_velocity_le_of_bound_le F K
  obtain ⟨m, hm, hmδ, hmr⟩ : ∃ m > 0, 2 * m ≤ δ ∧ ∀ j, C * (2 * m) ≤ r j := by
    have h1 : Tendsto (fun m : ℝ => 2 * m) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact (((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (h1.eventually_le_const hδ)).and (eventually_all.2 fun j =>
        (h1.const_mul C).eventually_le_const (by simpa using hr0 j))).exists.imp
          fun m h => ⟨h.1.1, h.1.2, h.2⟩
  set e := min ε (m / C')
  have he : 0 < e := by positivity
  have hm' : Tendsto (fun c : ι → ℝ => ∑ j, |c j| * (R j).bound) (𝓝 0) (𝓝 0) := by
    have : Continuous fun c : ι → ℝ => ∑ j, |c j| * ((R j).bound : ℝ) := by fun_prop
    simpa using this.tendsto 0
  refine ⟨e ^ 2, by positivity, ?_⟩
  filter_upwards [hm'.eventually_le_const hm, Metric.closedBall_mem_nhds (0 : ι → ℝ) one_pos]
    with c hc hc1 A s hA hE j
  obtain ⟨B, hB, hBA⟩ := hA.exists_isFlowLine
  have hAs (t : ℝ) := hA.isConnection.isConnectionPath_timeSlice.isConnection t
  have hBs := hB.isConnectionPath.isConnection s
  have h1 := h' _ (hK c (mem_closedBall_zero_iff.1 hc1)).1 B s e hB he.le (min_le_left _ _) ?_ s
    (by simp)
  · obtain ⟨X, hX, u, hu, huX⟩ := h (B s) hBs (2 * m) hmδ fun x => by
      have h2 : S.gradient (B s) x = (S + combination R c).gradient (B s) x -
          (combination R c).toFun (B s) x := PiLp.ext fun i => by
        rw [PiLp.sub_apply, gradient_apply, gradient_apply, add_toFun, Pi.add_apply, PiLp.add_apply,
          ← add_assoc, add_sub_cancel_right]
      rw [h2, two_mul]
      refine (norm_sub_le _ _).trans (add_le_add ((h1 x).trans ?_) (le_trans ?_ hc))
      · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hC'.le).trans_eq
          (mul_div_cancel₀ m hC'.ne')
      · rw [combination_toFun, Finset.sum_apply]
        refine norm_sum_le_of_le _ fun j _ => ?_
        rw [Pi.smul_apply, norm_smul]
        exact mul_le_mul_of_nonneg_left
          (NNReal.coe_le_coe.2 (enorm_le_coe.1 ((R j).enorm_le x hBs))) (norm_nonneg _)
    have h2 := toFun_eq_zero_of_gaugeTransform hBs hu
      (hr j X _ hX (hBs.gaugeTransform hu) fun x => (huX x).trans (hmr j))
    obtain ⟨g, hg, hgA⟩ := hBA s
    exact toFun_eq_zero_of_gaugeTransform (hAs s) hg (hgA ▸ h2)
  · refine (setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_).trans_le hE
    obtain ⟨g, hg, hgA⟩ := hBA t
    simp only [hA.sliceEnergy_eq ht, hgA, norm_gradient_gaugeTransform _ (hAs t) hg]

omit [I.Boundaryless] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [SecondCountableTopology N] [ConnectedSpace N] in
/-- Far out the time is the distance to the middle of the cylinder. -/
private theorem exists_lt_iff {τ : ℝ × N → ℝ} {a : ℝ} (hτ : Continuous τ)
    (ha : ∀ p : ℝ × N, 1 < |p.1| → τ p = |p.1| + a) :
    ∃ r, 0 ≤ r ∧ ∀ p t, r ≤ t → (t < τ p ↔ t < |p.1| + a) ∧ (t < τ p → τ p = |p.1| + a) := by
  obtain ⟨K, hK⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := N))).exists_bound_of_continuousOn hτ.continuousOn
  refine ⟨max 0 (max K (1 + a)), le_max_left _ _, fun p t ht => ?_⟩
  have h1 : K ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have h2 : 1 + a ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  rcases lt_or_ge 1 |p.1| with hp | hp
  · simp [ha p hp]
  · have h3 := (le_abs_self _).trans (hK p ⟨abs_le.1 hp, mem_univ _⟩)
    exact ⟨iff_of_false (by linarith) (by linarith), fun h => absurd h (by linarith)⟩

/-- **The facts about the ends hold for small multiples of directions.** -/
theorem IsRegular.exists_hasQuietEnds_add (hS : S.IsRegular) (hR : ∀ j, S.IsDirection (R j))
    {τ : ℝ × N → ℝ} {a : ℝ} (hτ : Continuous τ) (ha : ∀ p : ℝ × N, 1 < |p.1| → τ p = |p.1| + a)
    {𝓑 : Set (ℝ × N → FormSpace)}
    (h𝓑 : ∀ B ∈ 𝓑, ∃ r, ∀ t, r < |t| → S.IsCritical (timeSlice B t))
    (hQ : S.line.HasQuietEnds {S.line} τ 𝓑) : ∃ V ∈ 𝓝 (0 : ι → ℝ),
      S.line.HasQuietEnds ((fun c => (S + combination R c).line) '' V) τ 𝓑 := by
  obtain ⟨r₀, hr₀, hr⟩ := exists_lt_iff hτ ha
  obtain ⟨ε₁, hε₁, hV⟩ := hS.exists_toFun_eq_zero hR
  -- where there is little energy, the solutions are those of the old equation
  have key {c : ι → ℝ} (hc : ∀ A s, (S + combination R c).IsSolutionOn (Ioo (s - 1) (s + 1)) A →
      ∫ t in Ioo (s - 1) (s + 1), F.sliceEnergy A t ≤ ε₁ → ∀ j, (R j).toFun (timeSlice A s) = 0)
      {A : ℝ × N → FormSpace} (hA : F.cylinder.IsConnection A) {U : Set (ℝ × N)} {p : ℝ × N}
      (hU : ∀ q : ℝ × N, |q.1 - p.1| < 1 → q ∈ U) (hU0 : ∀ q ∈ U, 0 < τ q)
      (h0 : ∀ q ∈ U, (S + combination R c).line.equation A q = 0)
      (hE : ∫⁻ q in U, F.cylinder.endDensity τ A q ∂T.cylinder.volume ≤ ENNReal.ofReal ε₁) :
      S.line.equation A p = 0 := by
    have hmem {t : ℝ} (ht : t ∈ Ioo (p.1 - 1) (p.1 + 1)) (y : N) : (t, y) ∈ U :=
      hU _ (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have h1 := hc A p.1 ⟨hA, fun t ht y => (line_equation_eq_zero_iff (t, y)).1 (h0 _ (hmem ht y))⟩
      ?_
    · rw [line_equation_eq_zero_iff, ← add_combination_toFun c h1, ← line_equation_eq_zero_iff]
      exact h0 p (hU p (by simp))
    · rw [← ENNReal.ofReal_le_ofReal_iff hε₁.le, ofReal_integral_sliceEnergy hA]
      refine le_trans ?_ hE
      refine (setLIntegral_congr_fun (measurableSet_Ioo.prod .univ) fun q hq => ?_).trans_le
        (lintegral_mono_set fun q hq => hmem hq.1 q.2)
      exact congrArg ENNReal.ofReal (if_pos (hU0 q (hmem hq.1 q.2))).symm
  refine ⟨_, hV, { hQ with
    exists_toFun_eq := fun K => ⟨max K r₀, ?_⟩
    exists_toFun_eq_of_isQuiet := ?_
    exists_isQuiet := ?_
    exists_isCut := ?_ }⟩
  · rintro _ ⟨c, -, rfl⟩ A A' u hA hA' h x hx i
    have hy (y : N) : K < τ (x.1, y) := (le_max_left K r₀).trans_lt
      ((hr (x.1, y) _ (le_max_right K r₀)).1.2 ((hr x _ (le_max_right K r₀)).1.1 hx))
    have hu := slice_mem_gaugeGroup_of_forall fun y => (h _ (hy y)).1
    have h1 : timeSlice A' x.1 = F.gaugeTransform (fun y => u (x.1, y)) (timeSlice A x.1) := by
      rw [← timeSlice_gaugeTransform_of_forall fun y => (h _ (hy y)).1.1.isDiffAt]
      exact funext fun y => congrArg (tailForm 3 ℍ[ℝ]) (h _ (hy y)).2
    rw [line_toFun, line_toFun, h1]
    refine Fin.cases (by simp [headForm_apply]) (fun i => ?_) i
    exact (S + combination R c).toFun_gaugeTransform (hA.isConnectionPath_timeSlice.isConnection _)
      hu x.2 i
  · choose r' hr'0 hr' using fun j => (hR j).exists_toFun_eq_zero
    choose! f hf using h𝓑
    obtain ⟨r₁, hr₁⟩ := (hQ.finite.image f).bddAbove
    have h1 : ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0, ∀ j, (δ : ℝ) ≤ r' j := eventually_all.2 fun j =>
      ((NNReal.continuous_coe.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds).eventually_le_const
        (hr'0 j)
    obtain ⟨δ, hδ, hδr⟩ := (eventually_mem_nhdsWithin.and h1).exists
    refine ⟨δ, hδ, max r₀ (r₁ + a), ?_⟩
    rintro _ ⟨c, -, rfl⟩ A t hA ht ⟨B, hB, w, hw, -⟩ x hx
    have ht0 : r₀ ≤ t := (le_max_left _ _).trans ht
    have hxt : t < τ x := by linarith [le_max_left r₀ (r₁ + a)]
    have hy (y : N) : t < τ (x.1, y) := (hr (x.1, y) _ ht0).1.2 ((hr x _ ht0).1.1 hxt)
    have hu := slice_mem_gaugeGroup_of_forall fun y => ⟨(hw _ (hy y)).1, (hw _ (hy y)).2.1⟩
    have hAx := hA.isConnectionPath_timeSlice.isConnection x.1
    rw [line_toFun, line_toFun, add_combination_toFun]
    refine fun j => toFun_eq_zero_of_gaugeTransform hAx hu (hr' j _ _ (hf B hB x.1 ?_)
      (hAx.gaugeTransform hu) fun y => ?_)
    · linarith [hr₁ (mem_image_of_mem f hB), (hr x _ ht0).2 hxt, le_max_right r₀ (r₁ + a)]
    · rw [← timeSlice_gaugeTransform_of_forall fun y => (hw _ (hy y)).1.isDiffAt]
      refine le_trans ?_ ((hw _ (hy y)).2.2.trans (hδr j))
      exact norm_tailForm_le (F.cylinder.gaugeTransform w A (x.1, y) - B (x.1, y))
  · obtain ⟨ε, hε, h⟩ := hQ.exists_isQuiet
    refine ⟨min ε ε₁.toNNReal, lt_min hε (Real.toNNReal_pos.2 hε₁), fun δ hδ => ?_⟩
    obtain ⟨r, h⟩ := h δ hδ
    refine ⟨r + 1 + r₀, ?_⟩
    rintro _ ⟨c, hc, rfl⟩ A t hA ht h0 hE
    refine h _ rfl A t hA (by linarith) (fun x hx => key hc hA (fun q hq => ?_) (fun q hq => ?_) h0
      (hE.trans (ENNReal.coe_le_coe.2 (min_le_right _ _))))
        ((lintegral_mono_set fun x hx => ?_).trans
          (hE.trans (ENNReal.coe_le_coe.2 (min_le_left _ _))))
    · have h1 := (hr x (t - r) (by linarith)).1.1 hx
      have h2 := abs_sub_abs_le_abs_sub x.1 q.1
      rw [abs_sub_comm] at h2
      have h3 := (hr q (t - r - 1) (by linarith)).1.2 (by linarith)
      show t - (r + 1 + r₀) < τ q
      linarith
    · linarith [show t - (r + 1 + r₀) < τ q from hq]
    · show t - (r + 1 + r₀) < τ x
      linarith [show t - r < τ x from hx]
  · obtain ⟨ε, hε, r, h⟩ := hQ.exists_isCut
    refine ⟨min ε ε₁.toNNReal, lt_min hε (Real.toNNReal_pos.2 hε₁), fun η => r η + 1 + r₀,
      fun η hη => ?_⟩
    rintro _ ⟨c, hc, rfl⟩ A t b hA ht htb h0 hE
    have hU (x) (hx : t + 1 + r₀ < τ x) (hx' : τ x < b + r η) : S.line.equation A x = 0 := by
      refine key hc hA (U := {x | t < τ x ∧ τ x < b + (r η + 1 + r₀)}) (fun q hq => ?_)
        (fun q hq => ht.trans_lt hq.1) (fun q hq => h0 q hq.1 hq.2)
          (hE.trans (ENNReal.coe_le_coe.2 (min_le_right _ _)))
      have h1 := hr x (t + 1 + r₀) (by linarith)
      have h2 := abs_sub_abs_le_abs_sub x.1 q.1
      have h3 := abs_sub_abs_le_abs_sub q.1 x.1
      rw [abs_sub_comm] at h2
      have h4 := hr q (t + r₀) (by linarith)
      have h5 := h4.1.2 (by linarith [h1.1.1 hx])
      exact ⟨by linarith, by linarith [h4.2 h5, h1.2 hx]⟩
    have hsub : {x | t + 1 + r₀ < τ x ∧ τ x < b + r η} ⊆
        {x | t < τ x ∧ τ x < b + (r η + 1 + r₀)} :=
      fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨A', h1, h2, h3⟩ := h η hη _ rfl A (t + 1 + r₀) b hA (by linarith) (by linarith) hU
      ((lintegral_mono_set hsub).trans (hE.trans (ENNReal.coe_le_coe.2 (min_le_left _ _))))
    refine ⟨A', h1, fun δ hδ => (h2 δ hδ).mono (fun x hx => ?_) le_rfl, h3⟩
    show t + 1 + r₀ + r δ < τ x
    linarith [show t + (r δ + 1 + r₀) < τ x from hx]

end FurtherProofs.Orbifold.SliceTerm
