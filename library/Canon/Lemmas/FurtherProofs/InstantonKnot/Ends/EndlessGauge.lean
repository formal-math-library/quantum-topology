/-
One gauge for an infinite end, from gauges for longer and longer pieces of it.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Limits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.FarGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SliceForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckSign

/-!
# Gauge transformations on an infinite end

On longer and longer pieces of an infinite end gauge transformations carry a connection near to a
constant connection with a gap.  Then one gauge transformation does so on the whole end: on each
piece two of the given ones are close to each other, up to the sign, so one can pass from one to the
next.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.HasGap.exists_endlessGauge`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

section Neg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T} {u : M → ℍ[ℝ]}

/-- The negatives of gauge transformations. -/
theorem neg_mem_gaugeGroup (hu : u ∈ F.gaugeGroup) : -u ∈ F.gaugeGroup :=
  ⟨hu.1.neg, fun x => (norm_neg _).trans (hu.2 x)⟩

/-- The sign of a gauge transformation has no effect on connections. -/
theorem gaugeTransform_neg {x : M} (hu : F.IsDiffAt u x) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    F.gaugeTransform (-u) A x = F.gaugeTransform u A x := PiLp.ext fun i => by
  have h : F.deriv i (-u) x = -F.deriv i u x := MetricBundle.deriv_neg hu
  simp [gaugeTransform_apply, h, inv_neg]

end Neg

/-- A smooth step between the times `1 / 4` and `3 / 4`. -/
private def timeStep (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1 / 2)

private theorem contDiff_timeStep : ContDiff ℝ ∞ timeStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem timeStep_of_le {t : ℝ} (h : t ≤ 1 / 4) : timeStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem timeStep_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : timeStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem timeStep_mem (t : ℝ) : timeStep t ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 3}

/-- The derivatives of functions of the time. -/
theorem _root_.FurtherProofs.InstantonKnot.MetricFrame.abs_frameDeriv_comp_fst_le {n : ℕ}
    (T : MetricFrame I N n) {φ : ℝ → ℝ} {d C : ℝ} {p : ℝ × N} (h : HasDerivAt φ d p.1)
    (hd : |d| ≤ C) (i : Fin (n + 1)) :
    |frameDeriv T.cylinder.frame i (fun q : ℝ × N => φ q.1) p| ≤ C := by
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (fun q : ℝ × N => φ q.1) p :=
    h.differentiableAt.mdifferentiableAt.comp p mdifferentiableAt_fst
  refine Fin.cases ?_ (fun i => ?_) i
  · rwa [show frameDeriv T.cylinder.frame 0 (fun q : ℝ × N => φ q.1) p = d from
      (frameDeriv_cylinderFrame_zero h1).trans h.deriv]
  · have h2 : frameDeriv T.frame i (fun _ => φ p.1) p.2 = 0 := frameDeriv_fun_const _ _ _ _
    rw [show frameDeriv T.cylinder.frame i.succ (fun q : ℝ × N => φ q.1) p = 0 from
      (frameDeriv_cylinderFrame_succ h1 i).trans h2, abs_zero]
    exact (abs_nonneg d).trans hd

/-- The derivatives of a smooth step in time. -/
private theorem abs_frameDeriv_timeStep_le {σ : ℝ} (hσ : σ * σ = 1) (c : ℝ) (p : ℝ × N)
    (i : Fin 4) :
    |frameDeriv T.cylinder.frame i (fun q : ℝ × N => timeStep (σ * q.1 - c)) p| ≤ 4 := by
  have h0 : |σ| = 1 := by
    rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> simp
  have h1 := HasDerivAt.comp p.1
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    (((((hasDerivAt_id p.1).const_mul σ).sub_const c).const_mul 2).sub_const (1 / 2))
  refine T.abs_frameDeriv_comp_fst_le h1 ?_ i
  rw [abs_mul, abs_of_nonneg Real.smoothTransition.monotone.deriv_nonneg, abs_mul, abs_mul, h0]
  norm_num
  linarith [Real.deriv_smoothTransition_le_two (2 * (σ * p.1 - c) - 1 / 2)]

variable {F : QuaternionBundle T}

/-- From one gauge transformation to another one. -/
private def passage (σ c : ℝ) (u v : ℝ × N → ℍ[ℝ]) (p : ℝ × N) : ℍ[ℝ] :=
  ‖u p + timeStep (σ * p.1 - c) • (v p - u p)‖⁻¹ • (u p + timeStep (σ * p.1 - c) • (v p - u p))

/-- The passage between two gauge transformations which are close to each other. -/
private theorem passage_spec {σ c : ℝ} (hσ : σ * σ = 1) {u v : ℝ × N → ℍ[ℝ]}
    (hu : u ∈ F.cylinder.gaugeGroup) (hv : v ∈ F.cylinder.gaugeGroup) {p : ℝ × N}
    (h : ‖v p - u p‖ ≤ 1 / 2) {A B : ℝ × N → FormSpace} (hA : ∀ i, (A p i).re = 0)
    (hB : ∀ i, (B p i).re = 0) :
    F.cylinder.IsSmoothAt (passage σ c u v) p ∧ ‖passage σ c u v p‖ = 1 ∧
      ‖F.cylinder.gaugeTransform (passage σ c u v) A p - B p‖ ≤
        2 * (‖F.cylinder.gaugeTransform u A p - B p‖ + ‖F.cylinder.gaugeTransform v A p - B p‖ +
          8 * ‖v p - u p‖) := by
  set φ : ℝ × N → ℝ := fun q => timeStep (σ * q.1 - c)
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ φ :=
    (contDiff_timeStep.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff.comp
      contMDiff_fst
  set f : ℝ × N → ℍ[ℝ] := fun q => u q + φ q • (v q - u q)
  have hvu : F.cylinder.IsSmooth fun q => v q - u q := hv.1.sub hu.1
  have hf : F.cylinder.IsSmooth f := hu.1.add (hvu.smul hφ)
  have hf1 : 1 / 2 ≤ ‖f p‖ := by
    have h1 : ‖φ p • (v p - u p)‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (timeStep_mem _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (timeStep_mem _).2).trans h
    have h2 := norm_sub_le_norm_add (u p) (φ p • (v p - u p))
    rw [hu.2 p] at h2
    linarith
  have hf0 : f p ≠ 0 := norm_pos_iff.1 (by linarith)
  have h1 := isSmoothAt_inv_norm_smul (hf.isSmoothAt p) hf0
  have h2 : ‖passage σ c u v p‖ = 1 := by
    show ‖‖f p‖⁻¹ • f p‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hf0)]
  refine ⟨h1.2, h2, ?_⟩
  rw [norm_gaugeTransform_sub h2, norm_gaugeTransform_sub (hu.2 p),
    norm_gaugeTransform_sub (hv.2 p)]
  refine (norm_defect_inv_norm_smul_le (hf.isSmoothAt p) hf0 hA hB).trans ?_
  have h3 : F.cylinder.defect A B (fun q => v q - u q) p =
      F.cylinder.defect A B v p - F.cylinder.defect A B u p := PiLp.ext fun i => by
    simp only [defect_apply, PiLp.sub_apply, MetricBundle.deriv_sub (hv.1.isDiffAt p)
      (hu.1.isDiffAt p)]
    noncomm_ring
  have h4 : F.cylinder.defect A B f p = (1 - φ p) • F.cylinder.defect A B u p +
      φ p • F.cylinder.defect A B v p + T.cylinder.tensorDeriv ℍ[ℝ] φ p (v p - u p) := by
    rw [show F.cylinder.defect A B f p = _ from defect_add (hu.1.isDiffAt p)
      ((hvu.smul hφ).isDiffAt p), defect_smul (hφ.mdifferentiableAt (by simp)) (hvu.isDiffAt p), h3]
    module
  have h5 : ‖T.cylinder.tensorDeriv ℍ[ℝ] φ p‖ ≤ 8 := by
    refine (T.cylinder.norm_tensorDeriv_le (by norm_num)
      (abs_frameDeriv_timeStep_le hσ c p)).trans_eq ?_
    rw [show ((3 + 1 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
    norm_num
  have h6 (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) (a : FormSpace) : ‖w • a‖ ≤ ‖a‖ := by
    rw [norm_smul, Real.norm_of_nonneg hw.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hw.2
  have hφp := timeStep_mem (σ * p.1 - c)
  have h7 : ‖F.cylinder.defect A B f p‖ ≤ ‖F.cylinder.defect A B u p‖ +
      ‖F.cylinder.defect A B v p‖ + 8 * ‖v p - u p‖ := by
    rw [h4]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      (h6 _ ⟨sub_nonneg.2 hφp.2, sub_le_self _ hφp.1⟩ _) (h6 _ hφp _)))
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h5 (norm_nonneg _))))
  exact mul_le_mul ((inv_le_comm₀ (by linarith) two_pos).2 (by linarith)) h7 (norm_nonneg _)
    two_pos.le


omit [TopologicalSpace N] in
/-- Before the passage. -/
private theorem passage_of_le {σ c : ℝ} {u v : ℝ × N → ℍ[ℝ]} {p : ℝ × N} (hu : ‖u p‖ = 1)
    (h : σ * p.1 - c ≤ 1 / 4) : passage σ c u v p = u p := by
  rw [passage, timeStep_of_le h, zero_smul, add_zero, hu, inv_one, one_smul]

omit [TopologicalSpace N] in
/-- After the passage. -/
private theorem passage_of_ge {σ c : ℝ} {u v : ℝ × N → ℍ[ℝ]} {p : ℝ × N} (hv : ‖v p‖ = 1)
    (h : 3 / 4 ≤ σ * p.1 - c) : passage σ c u v p = v p := by
  rw [passage, timeStep_of_ge h, one_smul, add_sub_cancel, hv, inv_one, one_smul]

/-- Gauge transformations of the pieces, each close to the next one, are one gauge transformation of
the whole end. -/
private theorem exists_gauge_of_seq {σ a : ℝ} (hσ : σ * σ = 1) {g : ℕ → ℝ × N → ℍ[ℝ]}
    (hg : ∀ n, g n ∈ F.cylinder.gaugeGroup) {A B : ℝ × N → FormSpace} (hA : ∀ p i, (A p i).re = 0)
    (hB : ∀ p i, (B p i).re = 0) {m : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ t, a ≤ t → C * m t ≤ 1 / 2)
    (h : ∀ n : ℕ, ∀ t ∈ Icc a (a + n + 1), ∀ y, ‖g (n + 1) (σ * t, y) - g n (σ * t, y)‖ ≤ C * m t ∧
      ‖F.cylinder.gaugeTransform (g n) A (σ * t, y) - B (σ * t, y)‖ ≤ m t) :
    ∃ w ∈ F.cylinder.gaugeGroup, ∀ t, a ≤ t → ∀ y,
      ‖F.cylinder.gaugeTransform w A (σ * t, y) - B (σ * t, y)‖ ≤ 2 * (2 + 8 * C) * m t := by
  set n : ℝ × N → ℕ := fun p => ⌊σ * p.1 - a⌋₊
  set w : ℝ × N → ℍ[ℝ] := fun p => passage σ (a + n p) (g (n p)) (g (n p + 1)) p
  have hp (p : ℝ × N) : (σ * (σ * p.1), p.2) = p := by rw [← mul_assoc, hσ, one_mul]
  have hc : Continuous fun q : ℝ × N => σ * q.1 - a := by fun_prop
  have key (p : ℝ × N) : ∃ u ∈ F.cylinder.gaugeGroup, ∃ v ∈ F.cylinder.gaugeGroup, ∃ c,
      w =ᶠ[𝓝 p] passage σ c u v ∧ ‖v p - u p‖ ≤ 1 / 2 ∧ (a ≤ σ * p.1 →
        ‖v p - u p‖ ≤ C * m (σ * p.1) ∧ ‖F.cylinder.gaugeTransform u A p - B p‖ ≤ m (σ * p.1) ∧
          ‖F.cylinder.gaugeTransform v A p - B p‖ ≤ m (σ * p.1)) := by
    rcases lt_or_ge (σ * p.1 - a) (1 / 4) with hs | hs
    · refine ⟨g 0, hg 0, g 0, hg 0, 0, ?_, by simp, fun ha => ?_⟩
      · filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hs] with q hq
        have hn : n q = 0 := Nat.floor_eq_zero.2 (lt_trans hq (by norm_num))
        show passage σ (a + n q) (g (n q)) (g (n q + 1)) q = _
        rw [hn, passage_of_le ((hg 0).2 q) (by simpa using hq.le)]
        simp [passage, (hg 0).2 q]
      · have h1 := (h 0 (σ * p.1) ⟨ha, by simp; linarith⟩ p.2).2
        rw [hp] at h1
        have h2 : 0 ≤ m (σ * p.1) := (norm_nonneg _).trans h1
        exact ⟨by simpa using mul_nonneg hC h2, h1, h1⟩
    · have hn1 : (n p : ℝ) ≤ σ * p.1 - a := Nat.floor_le (by linarith)
      have hn2 : σ * p.1 - a < n p + 1 := Nat.lt_floor_add_one _
      have h1 := h (n p) (σ * p.1) ⟨by linarith, by linarith⟩ p.2
      have h2 := (h (n p + 1) (σ * p.1) ⟨by linarith, by push_cast; linarith⟩ p.2).2
      rw [hp] at h1 h2
      refine ⟨g (n p), hg _, g (n p + 1), hg _, a + n p, ?_, h1.1.trans (hm _ (by linarith)),
        fun _ => ⟨h1.1, h1.2, h2⟩⟩
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hn2, (isOpen_lt continuous_const
        hc).mem_nhds (show max 0 ((n p : ℝ) - 1 / 4) < σ * p.1 - a from
          max_lt (by linarith) (by linarith))] with q hq hq'
      obtain ⟨hq0, hq1⟩ := max_lt_iff.1 hq'
      have hq : σ * q.1 - a < n p + 1 := hq
      show passage σ (a + n q) (g (n q)) (g (n q + 1)) q = _
      rcases le_or_gt (n p : ℝ) (σ * q.1 - a) with hqn | hqn
      · rw [show n q = n p from (Nat.floor_eq_iff hq0.le).2 ⟨hqn, hq⟩]
      · obtain ⟨k, hk⟩ : ∃ k, n p = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
          rw [h0, Nat.cast_zero] at hqn
          linarith
        rw [hk, Nat.cast_succ] at hqn hq1 ⊢
        rw [show n q = k from (Nat.floor_eq_iff hq0.le).2 ⟨by linarith, by linarith⟩,
          passage_of_ge ((hg _).2 q) (by linarith), passage_of_le ((hg _).2 q) (by linarith)]
  choose u hu v hv c hw huv hb using key
  have hspec (p : ℝ × N) := passage_spec (c := c p) hσ (hu p) (hv p) (huv p) (hA p) (hB p)
  refine ⟨w, ⟨MetricBundle.isSmooth_iff.2 fun p => (hspec p).1.congr_of_eventuallyEq (hw p),
    fun p => (congrArg norm (hw p).eq_of_nhds).trans (hspec p).2.1⟩, fun t ht y => ?_⟩
  have ht' : σ * (σ * t) = t := by rw [← mul_assoc, hσ, one_mul]
  obtain ⟨h1, h2, h3⟩ := hb (σ * t, y) (ht'.symm ▸ ht)
  rw [ht'] at h1 h2 h3
  rw [gaugeTransform_congr (hw (σ * t, y))]
  refine (hspec (σ * t, y)).2.2.trans ?_
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] [I.Boundaryless] [CompactSpace N] [ConnectedSpace N]
  {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **One gauge for an infinite end.**  On longer and longer pieces of the end let gauge
transformations carry a connection near to a constant connection with a gap.  Then one gauge
transformation does so on the whole end. -/
theorem HasGap.exists_endlessGauge {c : ℝ≥0} (hc : F.HasGap X c) (hX : F.IsConnection X) :
    ∃ C > 0, ∃ η > 0, ∀ (A : ℝ × N → FormSpace) (σ a : ℝ) (m : ℝ → ℝ), (∀ p i, (A p i).re = 0) →
      σ * σ = 1 → (∀ t, a ≤ t → m t ≤ η) →
      (∀ n : ℕ, ∃ g ∈ F.cylinder.gaugeGroup, ∀ t ∈ Icc a (a + n), ∀ y,
        ‖F.cylinder.gaugeTransform g A (σ * t, y) - liftForm (X y)‖ ≤ m t) →
      ∃ g ∈ F.cylinder.gaugeGroup, ∀ t, a ≤ t → ∀ y,
        ‖F.cylinder.gaugeTransform g A (σ * t, y) - liftForm (X y)‖ ≤ C * m t := by
  obtain ⟨C, hC, hgap⟩ := hc.exists_norm_sub_le_or_slice hX
  refine ⟨2 * (2 + 8 * C), by positivity, (4 * (C + 1))⁻¹, by positivity,
    fun A σ a m hA hσ hm h => ?_⟩
  obtain ⟨y₀⟩ : Nonempty N := inferInstance
  have hCm (t : ℝ) (ht : a ≤ t) : C * m t ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_left (hm t ht) hC).trans ?_
    rw [mul_inv_le_iff₀ (by positivity)]
    linarith
  -- two gauge transformations are close to each other up to the sign
  have hsign {u v : ℝ × N → ℍ[ℝ]} (hu : u ∈ F.cylinder.gaugeGroup) (hv : v ∈ F.cylinder.gaugeGroup)
      {t : ℝ} (hut : ∀ y, ‖F.cylinder.gaugeTransform u A (σ * t, y) - liftForm (X y)‖ ≤ m t)
      (hvt : ∀ y, ‖F.cylinder.gaugeTransform v A (σ * t, y) - liftForm (X y)‖ ≤ m t) (y : N) :
      ‖u (σ * t, y) - v (σ * t, y)‖ ≤ C * m t ∨ ‖u (σ * t, y) + v (σ * t, y)‖ ≤ C * m t := by
    have h1 {w : ℝ × N → ℍ[ℝ]} (hwt : ∀ y,
        ‖F.cylinder.gaugeTransform w A (σ * t, y) - liftForm (X y)‖ ≤ m t) (y : N) :
        ‖WithLp.toLp 2 (fun i : Fin 3 => F.cylinder.gaugeTransform w A (σ * t, y) i.succ) - X y‖ ≤
          m t :=
      (norm_tailForm_le (F.cylinder.gaugeTransform w A (σ * t, y) - liftForm (X y))).trans (hwt y)
    refine hgap A u v (σ * t) (m t) (fun w hw y => ?_) y
    rcases hw with rfl | rfl
    · exact ⟨hu.1.isSmoothAt _, hu.2 _, h1 hut y⟩
    · exact ⟨hv.1.isSmoothAt _, hv.2 _, h1 hvt y⟩
  -- the signs
  obtain ⟨g₀, hg₀, hg₀m⟩ := h 0
  have h1 (n : ℕ) : ∃ g ∈ F.cylinder.gaugeGroup, ‖g₀ (σ * a, y₀) - g (σ * a, y₀)‖ ≤ 1 / 4 ∧
      ∀ t ∈ Icc a (a + n + 2), ∀ y,
        ‖F.cylinder.gaugeTransform g A (σ * t, y) - liftForm (X y)‖ ≤ m t := by
    obtain ⟨g, hg, hgm⟩ := h (n + 2)
    replace hgm (t : ℝ) (ht : t ∈ Icc a (a + n + 2)) := hgm t ⟨ht.1, by push_cast; linarith [ht.2]⟩
    rcases hsign hg₀ hg (hg₀m a ⟨le_rfl, by simp⟩) (hgm a ⟨le_rfl, by linarith⟩) y₀ with h1 | h1
    · exact ⟨g, hg, h1.trans (hCm a le_rfl), hgm⟩
    · refine ⟨-g, neg_mem_gaugeGroup hg, ?_, fun t ht y => ?_⟩
      · rw [Pi.neg_apply, sub_neg_eq_add]
        exact h1.trans (hCm a le_rfl)
      · rw [gaugeTransform_neg (hg.1.isDiffAt _)]
        exact hgm t ht y
  choose g hg hg1 hgm using h1
  have h2 (a b : ℍ[ℝ]) (ha : ‖a‖ = 1) : 2 ≤ ‖a - b‖ + ‖a + b‖ := by
    have h3 := norm_add_le (a - b) (a + b)
    rwa [show a - b + (a + b) = (2 : ℝ) • a by rw [two_smul]; abel, norm_smul, ha,
      Real.norm_ofNat, mul_one] at h3
  refine exists_gauge_of_seq hσ hg hA (B := fun p => liftForm (X p.2))
    (fun p => Fin.cases rfl (hX.2 p.2)) hC (fun t ht => (hCm t ht).trans (by norm_num))
    fun n t ht y => ⟨?_, hgm n t ⟨ht.1, by linarith [ht.2]⟩ y⟩
  have h3 {t : ℝ} (ht : t ∈ Icc a (a + n + 1)) := hsign (hg n) (hg (n + 1))
    (hgm n t ⟨ht.1, by linarith [ht.2]⟩) (hgm (n + 1) t ⟨ht.1, by push_cast; linarith [ht.2]⟩)
  have hS : IsPreconnected ((fun p : ℝ × N => (σ * p.1, p.2)) '' Icc a (a + n + 1) ×ˢ univ) :=
    (isPreconnected_Icc.prod isPreconnected_univ).image _ (by fun_prop)
  have hmem {t : ℝ} (ht : t ∈ Icc a (a + n + 1)) (y : N) :
      (σ * t, y) ∈ (fun p : ℝ × N => (σ * p.1, p.2)) '' Icc a (a + n + 1) ×ˢ univ :=
    ⟨(t, y), ⟨ht, trivial⟩, rfl⟩
  rcases forall_norm_sub_le_or hS (fun p _ => ⟨(hg n).1.isSmoothAt p, (hg n).2 p⟩)
    (fun p _ => (hg (n + 1)).1.isSmoothAt p) (by norm_num : (1 / 4 : ℝ) < 1) (by
      rintro _ ⟨q, hq, rfl⟩
      exact (h3 hq.1 q.2).imp (·.trans (hCm _ hq.1.1)) (·.trans (hCm _ hq.1.1))) with h4 | h4
  · rw [norm_sub_rev]
    refine (h3 ht y).resolve_right fun h5 => ?_
    linarith [h2 _ (g (n + 1) (σ * t, y)) ((hg n).2 (σ * t, y)), h4 _ (hmem ht y), hCm t ht.1]
  · have h5 := norm_sub_le_norm_sub_add_norm_sub (g n (σ * a, y₀)) (g₀ (σ * a, y₀))
      (g (n + 1) (σ * a, y₀))
    rw [norm_sub_rev _ (g₀ _)] at h5
    linarith [h2 _ (g (n + 1) (σ * a, y₀)) ((hg n).2 (σ * a, y₀)), hg1 n, hg1 (n + 1),
      h4 _ (hmem (left_mem_Icc.2 (by linarith)) y₀)]

end FurtherProofs.InstantonKnot.QuaternionBundle
