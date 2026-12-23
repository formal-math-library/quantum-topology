/-
Monopole trajectories with little energy stay near zeros of the gradient.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Breaking
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldDistance
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.LimitFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Main
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Region
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.TameFamily

/-!
# Trajectories with little energy

Trajectories whose energy tends to zero have limits without energy.  These are constant, so they are
zeros of the gradient.  Hence a trajectory with little energy is near a zero of the gradient for
some time.

## Main results

* `FurtherProofs.MonopoleKnot.exists_subseq_tendsto_zero`: the limits are zeros of the gradient.
* `FurtherProofs.MonopoleKnot.IsStationarySystem.exists_near`: trajectories with little energy are
  near zeros of the gradient.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
include hu hu0 hq

/-- **Trajectories whose energy tends to zero** tend to zeros of the gradient, in suitable gauges
and for a subsequence. -/
theorem exists_subseq_tendsto_zero {z : ℕ → ℝ → MonopoleFloer.Field Y} {a b : ℝ} (hab : a + 1 ≤ b)
    (hz : ∀ n, IsFlowOn he u (fun _ => q) (Icc (a - 1) (b + 1)) (z n))
    (hE : Tendsto (fun n => ∫ t in (a - 1)..(b + 1), fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2) atTop
      (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧
      ∃ w, IsSmoothFamily w ∧ gradient he u q (w a) = 0 ∧ (∀ t ∈ Icc a b, w t = w a) ∧
        TendsToPath e (Icc a b) (fun n t => gaugeField he u (g n) (z (φ n) t)) w := by
  have hp := isTameFamily_const (m := ⊤) he hu hu0 hq
  have hJ : a ≤ b := by linarith
  have hc (n : ℕ) := continuous_fieldNorm_sq he
    (MonopoleFloer.isSmoothFamily_timeDeriv (hz n).1 1) 0
  obtain ⟨φ, hφ, g, hg, w, hw, h⟩ := hp.exists_tendsToPath he hu hu0
    (isClosed_Icc (a := a) (b := b)) ordConnected_Icc (nonempty_Icc.2 hJ) (E := fun _ _ => 1)
    (fun n => (hz n).1)
    (fun a' ha b' hb hab' => by
      filter_upwards [hE.eventually_le_const zero_lt_one] with n hn
      refine ⟨⟨(hz n).1, fun t ht => (hz n).2 t (Icc_subset_Icc (by linarith [ha.1])
        (by linarith [hb.2]) ht)⟩, (intervalIntegral.integral_mono_interval (by linarith [ha.1])
          (by linarith) (by linarith [hb.2]) (ae_of_all _ fun t => sq_nonneg _)
            ((hc n).intervalIntegrable _ _)).trans hn⟩)
  have hn := contMDiff_direction he u hu hu0
  have hzg (n : ℕ) : IsFlowOn he u (fun _ => q) (Icc (a - 1) (b + 1))
      fun t => gaugeField he u (g n) (z (φ n) t) :=
    (hz (φ n)).gaugeField hu hu0 (hg n) fun _ _ x hx =>
      apply_gaugeField_of_isTame hq hu0 hn (hg n) hx
  have hI : Icc a b ⊆ Icc (a - 1) (b + 1) := Icc_subset_Icc (by linarith) (by linarith)
  have hflow : IsFlowOn he u (fun _ => q) (Icc a b) w :=
    hp.isFlowOn_of_tendsToPath he hu hu0 tendsto_id (fun z hz => hp.smooth 0 z hz)
      (fun t x _ => by simp [fieldNorm, derivNormSq]) ordConnected_Icc
      ⟨a, left_mem_Icc.2 hJ, b, right_mem_Icc.2 hJ, by linarith⟩ (fun n => (hzg n).1) hw h
        fun t ht => .of_forall fun n => (hzg n).2 t (hI ht)
  have hlim (k : ℕ) {ε : ℝ} (hε : 0 < ε) := h.eventually_fieldNorm_le he (fun n => (hzg n).1) hw
    (left_mem_Icc.2 hJ) (right_mem_Icc.2 hJ) hab k hε
  have hconst : ∀ t ∈ Icc a b, w t = w a := by
    refine fun t ht => eq_of_fieldNorm_sub_le_zero he (k := 0) (isSmoothField_slice hw t)
      (isSmoothField_slice hw a) (le_of_forall_pos_le_add fun ε hε => ?_)
    have hE' : Tendsto (fun n => 4 * (√(b + 1 - (a - 1)) * √(∫ t in (a - 1)..(b + 1),
        fieldNorm e 0 (timeDeriv 1 (z (φ n)) t) ^ 2))) atTop (𝓝 0) := by
      simpa using ((hE.comp hφ.tendsto_atTop).sqrt.const_mul √(b + 1 - (a - 1))).const_mul 4
    obtain ⟨n, h1, h2⟩ := ((hlim 0 (div_pos hε three_pos)).and
      (hE'.eventually_le_const (div_pos hε three_pos))).exists
    have ha := left_mem_Icc.2 hJ
    have hs (s : ℝ) := isSmoothField_slice (hzg n).1 s
    have h3 := fieldNorm_sub_le_sqrt he (hzg n).1 (E := ∫ t in (a - 1)..(b + 1),
      fieldNorm e 0 (timeDeriv 1 (z (φ n)) t) ^ 2) (intervalIntegral.integral_congr fun s _ => by
        simp only [timeDeriv_gaugeField he _ (hz _).1, fieldNorm_zero_turnField hu0 (hg n)]).le
          (hI ha) (hI ht)
    have h4 := fieldNorm_sub_le he (isSmoothField_slice hw t) (hs t)
      (isSmoothField_slice hw a) 0
    have h5 := fieldNorm_sub_le he (hs t) (hs a) (isSmoothField_slice hw a) 0
    rw [fieldNorm_sub_comm he (isSmoothField_slice hw t) (hs t)] at h4
    linarith [h1 t ht, h1 a ha]
  refine ⟨φ, hφ, g, hg, w, hw, ?_, hconst, h⟩
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have h1 : w =ᶠ[𝓝 ((a + b) / 2)] fun _ => w a :=
    eventuallyEq_of_mem (Ioo_mem_nhds hm.1 hm.2) fun t ht => hconst t (Ioo_subset_Icc_self ht)
  have h2 := hflow.2 _ (Ioo_subset_Icc_self hm)
  rw [hconst _ (Ioo_subset_Icc_self hm), timeDeriv_one] at h2
  refine neg_eq_zero.1 (h2.symm.trans (Prod.ext (funext fun y => ?_) (funext fun y => ?_)))
  · exact ((h1.fun_comp fun x => x.1 y).deriv_eq).trans (deriv_const _ _)
  · exact ((h1.fun_comp fun x => x.2 y).deriv_eq).trans (deriv_const _ _)

/-- **Trajectories with little energy are near zeros of the gradient.** -/
theorem IsStationarySystem.exists_near {Ω S : Set (MonopoleFloer.Field Y)}
    (hS : IsStationarySystem he u q Ω S) (hΩ : IsRegion he u Ω) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (z : ℝ → MonopoleFloer.Field Y) (t : ℝ),
      IsFlowIn he u q Ω (Icc (t - 2) (t + 3)) z → localEnergy e z t ≤ η →
      ∃ x ∈ S, ∃ g ∈ gaugeGroup Y, ∀ s ∈ Icc (t - 1) (t + 2),
        fieldNorm e k (gaugeField he u g (z s) - x) ≤ ε := by
  by_contra! h
  choose z t hz hE hne using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  have hz' (n : ℕ) : IsFlowIn he u q Ω (Icc (-1 - 1) (2 + 1)) fun s => z n (s + t n) :=
    ((hz n).shift (t n)).mono fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hE' (n : ℕ) : ∫ s in (-1 - 1 : ℝ)..(2 + 1),
      fieldNorm e 0 (timeDeriv 1 (fun s => z n (s + t n)) s) ^ 2 ≤ 1 / (n + 1) := by
    have h1 := localEnergy_shift (e := e) (z := z n) (t n) 0
    rw [zero_add] at h1
    refine (le_of_eq ?_).trans (h1.trans_le (hE n))
    rw [localEnergy]
    norm_num
  obtain ⟨φ, hφ, g, hg, w, hw, hw0, hc, hlim⟩ := exists_subseq_tendsto_zero hu hu0 hq (a := -1)
    (b := 2) (by norm_num) (fun n => (hz' n).1)
      (squeeze_zero (fun n => intervalIntegral.integral_nonneg (by norm_num) fun t _ => sq_nonneg _)
        hE' tendsto_one_div_add_atTop_nhds_zero_nat)
  have hs {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {w : ℝ → MonopoleFloer.Field Y}
      (hw : IsSmoothFamily w) : IsSmoothFamily fun t => gaugeField he u g (w t) :=
    isSmoothFamily_gaugeField he hu hu0 hw (G := fun _ => g) (contMDiff_family_of_point hg.1)
      fun _ => hg.2
  obtain ⟨-, ⟨hy, g₀, hg₀, rfl⟩, -⟩ := hS.existsUnique _ (hΩ.mem_of_tendsToPath hlim
    (fun n => hs (hg n) (hz' (φ n)).1.1) hw (a := -1) (b := 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (.of_forall fun n => hΩ.gaugeField_mem _ (hg n) _
        ((hz' (φ n)).2 _ (by norm_num)))) ⟨isSmoothField_slice hw _, hw0⟩
  have h1 := tendsToPath_gaugeField he hu hu0 (fun _ => hg₀) hg₀ (fun j => isSupClose_refl _ _)
    (fun n => hs (hg n) (hz' (φ n)).1.1) hw hlim
  obtain ⟨n, hn⟩ := (h1.eventually_fieldNorm_le he (fun n => hs hg₀ (hs (hg n) (hz' (φ n)).1.1))
    (hs hg₀ hw) (a := -1) (b := 2) (by norm_num) (by norm_num) (by norm_num) k hε).exists
  obtain ⟨s, hs1, hs2⟩ := hne (φ n) _ hy _ (mul_mem_gaugeGroup (hg n) hg₀)
  refine hs2.not_ge ?_
  have h2 := hn (s - t (φ n)) ⟨by linarith [hs1.1], by linarith [hs1.2]⟩
  rwa [hc _ ⟨by linarith [hs1.1], by linarith [hs1.2]⟩, sub_add_cancel,
    gaugeField_gaugeField hu0 hg₀ (hg n)] at h2

end FurtherProofs.MonopoleKnot
