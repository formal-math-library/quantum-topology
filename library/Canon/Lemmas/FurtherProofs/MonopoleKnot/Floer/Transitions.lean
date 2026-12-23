/-
Functions of the slices along the trajectories of index one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.ClockShift
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SliceClock
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SlicePath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.BrokenLimits

/-!
# Transitions along trajectories

A function which tells the critical classes apart is constant along the trajectories between two
classes, apart from a bounded time.  For trajectories of index one the bound is the same for all
trajectories, as these do not break.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_forall_isTransition`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum}

/-- The zero pair has the norm zero. -/
private theorem fieldNorm_sub_self {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) :
    fieldNorm D.frame 0 (x - x) = 0 := by
  simpa using fieldNorm_smul D.isLocalFrameOn 0 hx 0

private theorem abs_indicator_le {X : Type*} (Z : Set X) (x : X) :
    |Z.indicator (1 : X → ℝ) x| ≤ 1 := by
  by_cases h : x ∈ Z <;> simp [h]

variable {f : MonopoleFloer.Field D.Slice → ℝ} (hf : D.IsInvariantFunction f)

include hf in
/-- Invariant functions are bounded near a path. -/
private theorem IsInvariantFunction.exists_forall_abs_le {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsSmoothFamily z) (a b : ℝ) : ∃ δ > 0, ∃ B, ∀ t ∈ Icc a b, ∀ x, IsSmoothField x →
      fieldNorm D.frame 0 (x - z t) ≤ δ → |f x| ≤ B := by
  refine isCompact_Icc.induction_on (p := fun S => ∃ δ > 0, ∃ B, ∀ t ∈ S, ∀ x, IsSmoothField x →
    fieldNorm D.frame 0 (x - z t) ≤ δ → |f x| ≤ B) ⟨1, one_pos, 0, by simp⟩ ?_ ?_ fun s _ => ?_
  · rintro S T hST ⟨δ, hδ, B, h⟩
    exact ⟨δ, hδ, B, fun t ht => h t (hST ht)⟩
  · rintro S T ⟨δ, hδ, B, h⟩ ⟨δ', hδ', B', h'⟩
    refine ⟨min δ δ', lt_min hδ hδ', max B B', fun t ht x hx hxt => ?_⟩
    rcases ht with ht | ht
    · exact (h t ht x hx (hxt.trans (min_le_left _ _))).trans (le_max_left _ _)
    · exact (h' t ht x hx (hxt.trans (min_le_right _ _))).trans (le_max_right _ _)
  · have hs := isSmoothField_slice hz s
    obtain ⟨δ, hδ, h⟩ := hf.exists_forall_mem hs (Metric.ball_mem_nhds (f (z s)) one_pos)
    have h1 := continuous_fieldNorm_family D.isLocalFrameOn (z := fun t => z t - z s)
      ⟨hz.1.sub (hs.1.comp contMDiff_snd), hz.2.sub (hs.2.comp contMDiff_snd)⟩ 0
    have h2 : ∀ᶠ t in 𝓝[Icc a b] s, fieldNorm D.frame 0 (z t - z s) < δ / 2 :=
      (h1.continuousAt.eventually_lt_const ((fieldNorm_sub_self hs).trans_lt
        (half_pos hδ))).filter_mono nhdsWithin_le_nhds
    refine ⟨_, h2, δ / 2, half_pos hδ, |f (z s)| + 1, fun t ht x hx hxt => ?_⟩
    have hg : (fun _ : D.Slice => (1 : ℂ)) ∈ gaugeGroup D.Slice :=
      ⟨contMDiff_const, fun _ => norm_one⟩
    have h3 := h x hx _ hg _ hg (by
      rw [gaugeField_one, gaugeField_one]
      exact (fieldNorm_sub_le D.isLocalFrameOn hx (isSmoothField_slice hz t) hs 0).trans
        ((add_le_add hxt (le_of_lt ht)).trans (add_halves δ).le))
    rw [Metric.mem_ball, Real.dist_eq] at h3
    have h4 := abs_sub_abs_le_abs_sub (f x) (f (z s))
    linarith

variable {Z : Set D.CriticalClass} (hZ : D.IsIndicator f Z) {s t : D.CriticalClass}

include hZ in
/-- Near its limit a path has the value of the class of the limit. -/
private theorem IsIndicator.eventually_eq {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsSmoothFamily z) {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
    (hs : s.IsRepresentedBy x) {l : Filter ℝ}
    (h : TendsToField D.frame l z x) : ∀ᶠ τ in l, f (z τ) = Z.indicator 1 s := by
  obtain ⟨δ, hδ, h1⟩ := hZ
  refine (((tendsToField_iff D.isLocalFrameOn (isSmoothField_slice hz) hx).1 h 0).eventually
    (ge_mem_nhds hδ)).mono fun τ hτ => h1 _ (isSmoothField_slice hz τ) _
      ⟨x, hs, fun _ => 1, ⟨contMDiff_const, fun _ => norm_one⟩, ?_⟩
  rw [gaugeField_one]
  exact hτ

include hf hZ in
/-- **Transitions along trajectories** of index at most one take a bounded time. -/
theorem IsRegular.exists_forall_isTransition (hD : D.IsRegular) (s t : D.CriticalClass) :
    ∃ r, ∀ x y z, s.IsRepresentedBy x → t.IsRepresentedBy y →
      IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z → D.flow x y ≤ 1 →
        IsTransition r (Z.indicator 1 s) (Z.indicator 1 t) fun τ => f (z τ) := by
  by_contra! h
  choose x y z hx hy hz h1 h using fun n : ℕ => h (n + 1)
  have hx' n := (hx n).isGenerator
  have hy' n := (hy n).isGenerator
  have hc n : Continuous fun τ => f (z n τ) := hf.continuous_comp (hz n).smooth
  have h2 n : D.flow (x n) (y n) = 1 := by
    refine le_antisymm (h1 n) (hD.flow_pos (hx' n) (hy' n) (hz n) ?_)
    by_contra! h0
    have h3 := (hZ.eventually_eq (hz n).smooth (hx' n).smooth (hx n) (hz n).tendsto_atBot).exists
    have h4 := (hZ.eventually_eq (hz n).smooth (hy' n).smooth (hy n) (hz n).tendsto_atTop).exists
    simp only [h0, exists_const] at h3 h4
    refine h n ⟨hc n, fun τ => ?_, 0, fun τ _ => (congrArg f (h0 τ)).trans h3, fun τ _ =>
      (congrArg f (h0 τ)).trans h4⟩
    rw [h0, h3]
    exact (abs_indicator_le _ _).trans (le_add_of_nonneg_left n.cast_nonneg)
  obtain ⟨φ, hφ, g, hg, N, τ, w, p, hp, hsp, htp, hpd, hw, hb⟩ :=
    hD.exists_tendsToBroken hx hy hz h2
  have h3 (i : Fin (N + 1)) : (i : ℤ) ≤ D.flow (p 0) (p i) := by
    induction i using Fin.induction with
    | zero => exact (flow_self (hp 0).smooth).ge
    | succ i ih =>
      have h3 := hD.flow_pos (hp _) (hp _) (hw i).1 (hw i).2
      have h4 := flow_add (hp 0).smooth (hp i.castSucc).smooth (hp i.succ).smooth
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_succ] at ih ⊢
      omega
  have h4 := h3 (Fin.last N)
  rw [hpd, Fin.val_last] at h4
  obtain rfl : N = 1 := by
    refine le_antisymm (by exact_mod_cast h4) (Nat.one_le_iff_ne_zero.2 ?_)
    rintro rfl
    exact zero_ne_one ((flow_self (hp 0).smooth).symm.trans hpd)
  have hzs n : IsSmoothFamily fun τ => gaugeField D.isLocalFrameOn D.field (g n) (z (φ n) τ) :=
    isSmoothFamily_gaugeField D.isLocalFrameOn D.contMDiff_field D.field_ne_zero
      (hz (φ n)).smooth ((hg n).1.comp contMDiff_snd) fun _ => (hg n).2
  have hfz n τ : f (gaugeField D.isLocalFrameOn D.field (g n) (z (φ n) τ)) = f (z (φ n) τ) :=
    hf.apply_gaugeField (isSmoothField_slice (hz (φ n)).smooth τ) (hg n)
  obtain ⟨δ, hδ, h5⟩ := hZ
  obtain ⟨R, hR⟩ := hb.tendsto_between 0 δ hδ
  obtain ⟨δ', hδ', B, hB⟩ := hf.exists_forall_abs_le (hw 0).1.smooth (-(|R| + 1)) (|R| + 1)
  have h6 := (hb.tendsToPath 0).eventually_fieldNorm_le D.isLocalFrameOn
    (fun n => isSmoothFamily_comp (hzs n) (contDiff_const.add contDiff_id)) (hw 0).1.smooth
    (a := -(|R| + 1)) (b := |R| + 1) (by simp) (by simp) (by linarith [abs_nonneg R]) 0 hδ'
  have h7 : ∀ᶠ n in atTop, max (|R| + 1) B ≤ (φ n : ℝ) + 1 :=
    ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add
      tendsto_const_nhds).eventually_ge_atTop _
  obtain ⟨n, hn1, hn2, hn3⟩ := (hR.and (h6.and h7)).exists
  have hR' := le_abs_self R
  have h8 θ (hθ : θ ≤ τ 0 n - |R|) : f (z (φ n) θ) = Z.indicator 1 s :=
    h5 _ (isSmoothField_slice (hz (φ n)).smooth θ) _ ⟨p 0, hsp, g n, hg n, hn1 0 θ trivial
      (fun j hj => (not_lt_zero hj).elim) fun j _ => by
        rw [Subsingleton.elim j 0]
        linarith⟩
  have h9 θ (hθ : τ 0 n + |R| ≤ θ) : f (z (φ n) θ) = Z.indicator 1 t :=
    h5 _ (isSmoothField_slice (hz (φ n)).smooth θ) _ ⟨p 1, htp, g n, hg n, hn1 1 θ trivial
      (fun j _ => by
        rw [Subsingleton.elim j 0]
        linarith) fun j hj => by
        rw [Subsingleton.elim j 0] at hj
        exact absurd hj (by decide)⟩
  refine h (φ n) ⟨hc _, fun θ => ?_, τ 0 n, fun θ hθ => h8 θ ?_, fun θ hθ => h9 θ ?_⟩
  · have h10 := (abs_nonneg R).trans (le_add_of_nonneg_right zero_le_one)
    rcases le_total θ (τ 0 n - |R|) with h11 | h11
    · rw [h8 θ h11]
      exact (abs_indicator_le _ _).trans (le_add_of_nonneg_left (φ n).cast_nonneg)
    rcases le_total (τ 0 n + |R|) θ with h12 | h12
    · rw [h9 θ h12]
      exact (abs_indicator_le _ _).trans (le_add_of_nonneg_left (φ n).cast_nonneg)
    have h13 : θ - τ 0 n ∈ Icc (-(|R| + 1)) (|R| + 1) := ⟨by linarith, by linarith⟩
    have h14 := hB _ h13 _ (isSmoothField_slice (hzs n) _) (hn2 _ h13)
    rw [hfz, add_sub_cancel] at h14
    exact h14.trans ((le_max_right _ _).trans hn3)
  · linarith [(le_max_left _ _).trans hn3]
  · linarith [(le_max_left _ _).trans hn3]

end FurtherProofs.MonopoleKnot.SliceDatum
