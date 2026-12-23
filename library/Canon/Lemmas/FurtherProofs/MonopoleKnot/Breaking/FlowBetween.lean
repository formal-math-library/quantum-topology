/-
Monopole trajectories with bounded energy and their limits.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.LimitFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Region
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.HalfLine

/-!
# Trajectories with bounded energy

Limits of trajectories with bounded energy have bounded energy.  If the functional is Morse at all
zeros of its gradient, limits on a half-line tend to such a zero at its end.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsFlowBetween he u q Ω E a b z`: `z` is a trajectory in `Ω` from the
  time `a` to the time `b` with energy at most `E`.

## Main results

* `FurtherProofs.MonopoleKnot.isFlowBetween_of_tendsToPath`: limits of trajectories.
* `FurtherProofs.MonopoleKnot.IsMorse.exists_tendsToField_of_tendsToPath`: limits on half-lines.
-/

open scoped Manifold ContDiff
open Set MeasureTheory Filter MonopoleFloer SeibergWitten
open InstantonFloer (isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

section Between

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y)
  (Ω : Set (MonopoleFloer.Field Y)) (E a b : ℝ) (z : ℝ → MonopoleFloer.Field Y)

omit [T2Space Y] [CompactSpace Y] in
/-- The path `z` is a trajectory in the region `Ω` from the time `a` to the time `b` with energy at
most `E`. -/
def IsFlowBetween : Prop :=
  IsFlowIn he u q Ω (Icc a b) z ∧ ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ E

end Between

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {Ω : Set (MonopoleFloer.Field Y)} {J : Set ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y}
  {w : ℝ → MonopoleFloer.Field Y} {E a b : ℝ}

omit [T2Space Y] in
/-- Trajectories with bounded energy for a shorter time. -/
theorem IsFlowBetween.mono (h : IsFlowBetween he u q Ω E a b w) {c d : ℝ} (hac : a ≤ c)
    (hcd : c ≤ d) (hdb : d ≤ b) : IsFlowBetween he u q Ω E c d w :=
  have h1 := continuous_fieldNorm_family he (MonopoleFloer.isSmoothFamily_timeDeriv h.1.1.1 1) 0
  ⟨h.1.mono (Icc_subset_Icc hac hdb), (intervalIntegral.integral_mono_interval hac hcd hdb
    (.of_forall fun _ => sq_nonneg _) ((h1.pow 2).intervalIntegrable _ _)).trans h.2⟩

omit [T2Space Y] [CompactSpace Y] in
/-- Translates of trajectories with bounded energy. -/
theorem IsFlowBetween.shift {s : ℝ} (h : IsFlowBetween he u q Ω E (s + a) (s + b) w) :
    IsFlowBetween he u q Ω E a b fun r => w (s + r) := by
  have hs : (fun r => w (s + r)) = fun r => w (r + s) := funext fun r => by rw [add_comm]
  rw [hs]
  refine ⟨(h.1.shift s).mono fun t ht => ⟨?_, ?_⟩, ?_⟩
  · simp only
    linarith [ht.1]
  · simp only
    linarith [ht.2]
  · simp only [timeDeriv_shift]
    rw [intervalIntegral.integral_comp_add_right fun t => fieldNorm e 0 (timeDeriv 1 w t) ^ 2,
      add_comm a, add_comm b]
    exact h.2

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
include hu hu0 hq

/-- Gauge transforms of trajectories with bounded energy. -/
theorem IsFlowBetween.gaugeField (h : IsFlowBetween he u q Ω E a b w) (hΩ : IsRegion he u Ω)
    {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) :
    IsFlowBetween he u q Ω E a b fun t => MonopoleFloer.gaugeField he u g (w t) := by
  refine ⟨h.1.gaugeField hΩ hu hu0 hq hg, ?_⟩
  simpa only [timeDeriv_gaugeField he g h.1.1.1, fieldNorm_zero_turnField hu0 hg] using h.2

omit hu hu0 hq in
include he in
/-- The velocities of paths that converge do so. -/
theorem TendsToPath.timeDeriv (h : TendsToPath e J z w) (hz : ∀ n, IsSmoothFamily (z n))
    (hw : IsSmoothFamily w) :
    TendsToPath e J (fun n => timeDeriv 1 (z n)) (timeDeriv 1 w) := by
  have hd {w : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w) :=
    MonopoleFloer.isSmoothFamily_timeDeriv hw 1
  refine (tendsToPath_iff he (fun n => hd (hz n)) (hd hw)).2 fun a ha b hb k => ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsToPath_iff he hz hw).1 h a ha b hb (k + 1)) (fun _ => zero_le) fun n => ?_
  have h1 := foldr_frameDeriv_sub (isLocalFrameOn_cylinderFrame he)
    (contMDiff_cylinderField (hz n)) (contMDiff_cylinderField hw) [0]
  rw [cylinderField_timeDeriv (hz n), cylinderField_timeDeriv hw]
  exact (congrArg _ h1.symm).trans_le (sobolevSize_frameDeriv_le 0)

/-- **Limits of trajectories with bounded energy** are such trajectories. -/
theorem isFlowBetween_of_tendsToPath (hΩ : IsRegion he u Ω) (hJ : J.OrdConnected) {c d : ℝ}
    (hcJ : c ∈ J) (hdJ : d ∈ J) (hcd : c + 1 ≤ d) (hz : ∀ n, IsSmoothFamily (z n))
    (hw : IsSmoothFamily w) (h : TendsToPath e J z w)
    (hE : ∀ a ∈ J, ∀ b ∈ J, a ≤ b → ∀ᶠ n in atTop, IsFlowBetween he u q Ω E a b (z n)) (ha : a ∈ J)
    (hb : b ∈ J) (hab : a ≤ b) : IsFlowBetween he u q Ω E a b w := by
  have hmin {t : ℝ} (ht : t ∈ J) : min t c ∈ J := by rcases min_choice t c with h | h <;> rwa [h]
  have hmax {t : ℝ} (ht : t ∈ J) : max t d ∈ J := by rcases max_choice t d with h | h <;> rwa [h]
  have hle (s t : ℝ) : min s c + 1 ≤ max t d :=
    (add_le_add_left (min_le_right s c) 1).trans (hcd.trans (le_max_right t d))
  refine ⟨⟨((isTameFamily_const he hu hu0 hq).isFlowOn_of_tendsToPath he hu hu0 tendsto_id
    (fun z hz => IsSmoothMap.isSmoothFamily hq.smooth hz) (fun t x hx => ?_) hJ
      ⟨c, hcJ, d, hdJ, by linarith⟩ hz hw h fun t ht => ?_).mono (hJ.out ha hb), fun t ht => ?_⟩,
      ?_⟩
  · simp [fieldNorm_zero_right]
  · filter_upwards [hE t ht t ht le_rfl] with n hn
    exact hn.1.1.2 t ⟨le_rfl, le_rfl⟩
  · replace ht := hJ.out ha hb ht
    exact hΩ.mem_of_tendsToPath h hz hw (hmin ht) (hmax ht) (hle t t)
      ⟨min_le_left t c, le_max_left t d⟩ ((hE t ht t ht le_rfl).mono fun n hn =>
        hn.1.2 t ⟨le_rfl, le_rfl⟩)
  have hd {w : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w) :=
    MonopoleFloer.isSmoothFamily_timeDeriv hw 1
  have hc {w : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w) :=
    continuous_fieldNorm_family he (hd hw) 0
  have h0 (x : MonopoleFloer.Field Y) : 0 ≤ fieldNorm e 0 x := Real.sqrt_nonneg _
  -- the interval has length at least one
  wlog hab' : a + 1 ≤ b generalizing a b
  · have h3 := hle a b
    exact (intervalIntegral.integral_mono_interval (min_le_left a c) hab (le_max_left b d)
      (.of_forall fun _ => sq_nonneg _) (((hc hw).pow 2).intervalIntegrable _ _)).trans
        (this (hmin ha) (hmax hb) (by linarith) h3)
  -- the speeds converge uniformly
  have h1 {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ t ∈ Icc a b,
      |fieldNorm e 0 (timeDeriv 1 (z n) t) - fieldNorm e 0 (timeDeriv 1 w t)| ≤ ε := by
    filter_upwards [(h.timeDeriv (he := he) hz hw).eventually_fieldNorm_le he (fun n => hd (hz n))
      (hd hw) ha hb hab' 0 hε] with n hn t ht
    have h2 := isSmoothField_slice (hd (hz n)) t
    have h3 := isSmoothField_slice (hd hw) t
    have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
    have h4 := fieldNorm_sub_le he h2 h3 h0 0
    have h5 := fieldNorm_sub_le he h3 h2 h0 0
    rw [sub_zero, sub_zero] at h4 h5
    rw [fieldNorm_sub_comm he h3 h2] at h5
    exact abs_sub_le_iff.2 ⟨by linarith [hn t ht], by linarith [hn t ht]⟩
  have hI {t : ℝ} (ht : t ∈ uIoc a b) : t ∈ Icc a b := by
    rw [uIoc_of_le hab] at ht
    exact Ioc_subset_Icc_self ht
  refine le_of_tendsto (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t => (fieldNorm e 0 (timeDeriv 1 w t) + 1) ^ 2)
    (.of_forall fun n => ((hc (hz n)).pow 2).aestronglyMeasurable) ?_
    ((((hc hw).add continuous_const).pow 2).intervalIntegrable _ _)
    (ae_of_all _ fun t ht => (Metric.tendsto_nhds.2 fun ε hε => ?_).pow 2))
      ((hE a ha b hb hab).mono fun n hn => hn.2)
  · filter_upwards [h1 one_pos] with n hn
    refine ae_of_all _ fun t ht => ?_
    rw [Pi.pow_apply, norm_pow, Real.norm_of_nonneg (h0 _)]
    exact pow_le_pow_left₀ (h0 _) (by linarith [(abs_le.1 (hn t (hI ht))).2]) 2
  · filter_upwards [h1 (half_pos hε)] with n hn
    exact (hn t (hI ht)).trans_lt (half_lt_self hε)

variable [ConnectedSpace Y] (hM : IsMorse he u q Ω)
include hM

/-- Limits of trajectories with bounded energy on a half-line have a limit at its end. -/
theorem IsMorse.exists_tendsToField_of_tendsToPath (hJ : J.OrdConnected)
    (hz : ∀ n, IsSmoothFamily (z n)) (hw : IsSmoothFamily w) {τ : ℕ → ℝ}
    (h : TendsToPath e J (fun n s => z n (τ n + s)) w) (hE : ∀ a ∈ J, ∀ b ∈ J, a ≤ b →
      ∀ᶠ n in atTop, IsFlowBetween he u q Ω E (τ n + a) (τ n + b) (z n)) :
    (Ici 0 ⊆ J → ∃ x, IsSmoothField x ∧ TendsToField e atTop w x) ∧
      (Iic 0 ⊆ J → ∃ x, IsSmoothField x ∧ TendsToField e atBot w x) := by
  have hs (n : ℕ) : IsSmoothFamily fun s => z n (τ n + s) := by
    simpa only [add_comm] using isSmoothFamily_shift (hz n) (τ n)
  have key {c d : ℝ} (hc : c ∈ J) (hd : d ∈ J) (hcd : c + 1 ≤ d) {a b : ℝ} :=
    isFlowBetween_of_tendsToPath (a := a) (b := b) hu hu0 hq hM.toIsRegion hJ hc hd hcd hs hw h
      fun a ha b hb hab => (hE a ha b hb hab).mono fun n hn => hn.shift
  refine ⟨fun hJ0 => ?_, fun hJ0 => ?_⟩
  · obtain ⟨δ, -, hδ⟩ := hM.exists_tendsToField_atTop hu hu0 hq
    obtain ⟨x, hx, hx', -⟩ := hδ w 0 E fun b hb => key (c := 0) (d := 1) (hJ0 (by simp))
      (hJ0 (by simp)) (by simp) (hJ0 (by simp)) (hJ0 hb) hb
    exact ⟨x, hx.smooth, hx'⟩
  · obtain ⟨δ, -, hδ⟩ := hM.exists_tendsToField_atBot hu hu0 hq
    obtain ⟨x, hx, hx', -⟩ := hδ w 0 E fun a ha => key (c := -1) (d := 0) (hJ0 (by simp))
      (hJ0 (by simp)) (by simp) (hJ0 ha) (hJ0 (by simp)) ha
    exact ⟨x, hx.smooth, hx'⟩

end FurtherProofs.MonopoleKnot
