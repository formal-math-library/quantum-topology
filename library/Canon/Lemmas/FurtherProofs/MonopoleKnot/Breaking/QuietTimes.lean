/-
Monopole trajectories for changing perturbations, when they hardly move.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.EnergyLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.GaugeFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Main

/-!
# Trajectories with little energy

Trajectories of perturbations that converge have limits which are trajectories of the limit
perturbation.  So trajectories with little energy near a time are near a stationary pair there.  The
stationary pairs may be degenerate.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsNearPair he u k ρ y x`: the pair `y` is near the pair `x`.

## Main results

* `FurtherProofs.MonopoleKnot.IsTameFamily.exists_isFlowOn`: limits of trajectories.
* `FurtherProofs.MonopoleKnot.IsTameFamily.exists_isNearPair`: trajectories with little energy.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The distance of the pair `y` from the pair `x` is at most `ρ` in the norm of order `k`, up to a
gauge transformation of `y`. -/
def IsNearPair (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (k : ℕ) (ρ : ℝ) (y x : MonopoleFloer.Field Y) : Prop :=
  ∃ g ∈ gaugeGroup Y, fieldNorm e k (gaugeField he u g y - x) ≤ ρ

variable [T2Space Y] [CompactSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {p : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hp : IsTameFamily he u ⊤ fun n _ => p n) {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hq : IsTame he u q)
  (hpq : ∀ x, IsSmoothField x → Tendsto (fun n => fieldNorm e 0 (p n x - q x)) atTop (𝓝 0))
include hu hu0 hp hq hpq

/-- **Limits of trajectories** of perturbations that converge are trajectories of the limit. -/
theorem IsTameFamily.exists_isFlowOn {J : Set ℝ} (hJ : IsClosed J) (hJ' : J.OrdConnected)
    (hne : J.Nontrivial) {E : ℝ → ℝ → ℝ} {l : ℕ → ℕ} (hl : Tendsto l atTop atTop)
    {z : ℕ → ℝ → MonopoleFloer.Field Y} (hz : ∀ n, IsSmoothFamily (z n))
    (hE : ∀ a ∈ J, ∀ b ∈ J, a ≤ b → ∀ᶠ n in atTop,
      IsFlowOn he u (fun _ => p (l n)) (Icc (a - 1) (b + 1)) (z n) ∧
        ∫ t in (a - 1)..(b + 1), fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E a b) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧
      ∃ w, IsFlowOn he u (fun _ => q) J w ∧
        TendsToPath e J (fun n t => gaugeField he u (g n) (z (φ n) t)) w := by
  obtain ⟨φ, hφ, g, hg, w, hw, h⟩ :=
    (hp.comp hl).exists_tendsToPath he hu hu0 hJ hJ' hne.nonempty hz hE
  have hG (n : ℕ) : IsSmoothFamily fun t => gaugeField he u (g n) (z (φ n) t) :=
    isSmoothFamily_gaugeField he hu hu0 (hz _) (G := fun _ => g n) ((hg n).1.comp contMDiff_snd)
      fun _ => (hg n).2
  refine ⟨φ, hφ, g, hg, w, ?_, h⟩
  refine hp.isFlowOn_of_tendsToPath he hu hu0 (hl.comp hφ.tendsto_atTop)
    (fun z hz => IsSmoothMap.isSmoothFamily hq.smooth hz) (fun _ => hpq) hJ' hne hG hw h
      fun t ht => ?_
  filter_upwards [hφ.tendsto_atTop.eventually (hE t ht t ht le_rfl)] with n hn
  exact (hn.1.gaugeField hu hu0 (hg n) fun s _ x hx => hp.apply_gaugeField _ s _ (hg n) x hx).2 t
    ⟨by linarith, by linarith⟩

/-- **Trajectories with little energy** near a time are near a stationary pair there.  The pair lies
in a given set `S` if this contains gauge transforms of all stationary pairs. -/
theorem IsTameFamily.exists_isNearPair {S : Set (MonopoleFloer.Field Y)}
    (hS : ∀ x, IsStationary he u q x → ∃ g ∈ gaugeGroup Y, gaugeField he u g x ∈ S) (k : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ η > 0, ∀ᶠ n in atTop, ∀ (z : ℝ → MonopoleFloer.Field Y) (s : ℝ),
      IsFlowOn he u (fun _ => p n) (Icc (s - 2) (s + 2)) z →
      ∫ t in (s - 2)..(s + 2), fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ η →
        ∃ x ∈ S, IsNearPair he u k ρ (z s) x := by
  by_contra! H
  obtain ⟨l, hl, h⟩ := extraction_forall_of_frequently fun n : ℕ =>
    H _ (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  choose z s hz hE hn using h
  let v (n : ℕ) (t : ℝ) : MonopoleFloer.Field Y := z n (s n + t)
  have hvs (n : ℕ) : v n = fun t => z n (t + s n) := funext fun t => congrArg (z n) (add_comm _ _)
  have hv (n : ℕ) : IsFlowOn he u (fun _ => p (l n)) (Icc (-2) 2) (v n) := by
    rw [hvs]
    refine ((hz n).shift (s n)).mono fun t ht => ?_
    constructor <;> linarith [ht.1, ht.2]
  have hvE (n : ℕ) : ∫ t in (-2)..2, fieldNorm e 0 (timeDeriv 1 (v n) t) ^ 2 ≤
      1 / (n + 1 : ℝ) := by
    simp only [hvs, timeDeriv_shift]
    rw [intervalIntegral.integral_comp_add_right fun t => fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2]
    convert hE n using 2 <;> ring
  have hc {w : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w) :=
    (continuous_fieldNorm_family he (MonopoleFloer.isSmoothFamily_timeDeriv hw 1) 0).pow 2
  have hvE' (n : ℕ) {a b : ℝ} (ha : -2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
      ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (v n) t) ^ 2 ≤ 1 / (n + 1 : ℝ) :=
    (intervalIntegral.integral_mono_interval ha hab hb (.of_forall fun _ => sq_nonneg _)
      ((hc (hv n).1).intervalIntegrable _ _)).trans (hvE n)
  have ha : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hb : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  obtain ⟨φ, hφ, g, hg, w, hw, hlim⟩ := hp.exists_isFlowOn hu hu0 hq hpq isClosed_Icc
    ordConnected_Icc ⟨_, ha, _, hb, by norm_num⟩ hl.tendsto_atTop (E := fun _ _ => 1)
    (fun n => (hv n).1) fun a ha b hb hab => .of_forall fun n =>
      ⟨(hv n).mono (Icc_subset_Icc (by linarith [ha.1]) (by linarith [hb.2])),
        (hvE' n (by linarith [ha.1]) (by linarith) (by linarith [hb.2])).trans
          ((div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))⟩
  have hG {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) {g : Y → ℂ}
      (hg : g ∈ gaugeGroup Y) : IsSmoothFamily fun t => gaugeField he u g (z t) :=
    isSmoothFamily_gaugeField he hu hu0 hz (G := fun _ => g) (hg.1.comp contMDiff_snd) fun _ => hg.2
  -- the limit does not move
  have h0 : ∫ t in (-1)..1, fieldNorm e 0 (timeDeriv 1 w t) ^ 2 ≤ 0 := by
    refine le_of_tendsto_of_tendsto' (hlim.tendsto_energy he (fun n => hG (hv _).1 (hg n)) hw.1 ha
      hb (by norm_num)) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) fun n => ?_
    simp only [timeDeriv_gaugeField he (g n) (hv (φ n)).1, fieldNorm_zero_turnField hu0 (hg n)]
    exact hvE' (φ n) (by norm_num) (by norm_num) (by norm_num)
  have h1 : fieldNorm e 0 (timeDeriv 1 w 0) = 0 := by
    by_contra h
    exact (intervalIntegral.integral_pos (by norm_num) (hc hw.1).continuousOn
      (fun _ _ => sq_nonneg _) ⟨0, by norm_num, sq_pos_of_ne_zero h⟩).not_ge h0
  have hx : IsStationary he u q (w 0) := by
    refine ⟨isSmoothField_slice hw.1 0, neg_eq_zero.1 ((hw.2 0 (by norm_num)).symm.trans ?_)⟩
    refine eq_of_fieldNorm_sub_le_zero he (isSmoothField_slice
      (MonopoleFloer.isSmoothFamily_timeDeriv hw.1 1) 0) ⟨contMDiff_const, contMDiff_const⟩
        (k := 0) ?_
    rw [sub_zero]
    exact h1.le
  obtain ⟨r, hr, hrS⟩ := hS _ hx
  obtain ⟨n, h2⟩ := ((tendsToPath_gaugeField he hu hu0 (fun _ => hr) hr
    (fun _ => isSupClose_refl _ _) (fun n => hG (hv _).1 (hg n)) hw.1
      hlim).eventually_fieldNorm_le he (fun n => hG (hG (hv _).1 (hg n)) hr) (hG hw.1 hr) ha hb
        (by norm_num) k hρ).exists
  refine hn (φ n) _ hrS ⟨_, mul_mem_gaugeGroup (hg n) hr, ?_⟩
  have h3 := h2 0 (by norm_num)
  rw [gaugeField_gaugeField hu0 hr (hg n)] at h3
  simpa only [v, add_zero] using h3

end FurtherProofs.MonopoleKnot
