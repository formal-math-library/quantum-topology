/-
The last pieces of a broken limit of monopoles converge exponentially at an end.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.LimitEnd
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.BoundedGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.BrokenLimits

/-!
# The last piece of a broken limit at an end

A sequence of monopoles on an end with regular data tends to a broken trajectory.  After gauge
transformations near one, which do not depend on the time, all monopoles of the sequence have the
same limit, and after the time of the last piece they tend to it exponentially, with bounds which do
not depend on the monopole.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.End.IsBrokenLimit.isRepresentedBy`: the class of the
  last pair.
* `FurtherProofs.MonopoleKnot.SpincBundle.End.IsBrokenLimit.exists_phase`: the last piece.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer SmoothConvergence

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.End.IsBrokenLimit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : InstantonKnot.MetricFrame I M 4} {S : SpincBundle T}
  {e : S.End} {t₀ : ℝ} {u : ℕ → M → PairSpace} {z : ℕ → ℝ → MonopoleFloer.Field e.datum.Slice}
  {m : ℕ} {τ : Fin (m + 1) → ℕ → ℝ} {w : Fin (m + 1) → ℝ → MonopoleFloer.Field e.datum.Slice}
  {x : Fin (m + 2) → MonopoleFloer.Field e.datum.Slice}
  (h : e.IsBrokenLimit t₀ (fun _ => ⊤) u z τ w x)
include h

/-- After the time of the last piece the monopoles are near the last pair. -/
theorem exists_fieldNorm_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ R ≥ 0, ∀ᶠ n in atTop,
    ∀ t ≥ τ (Fin.last m) n + R, fieldNorm e.datum.frame k (z n t - x (Fin.last _)) ≤ ε := by
  obtain ⟨R, hR⟩ := h.tendsto_between k ε hε
  refine ⟨|R|, abs_nonneg R, ?_⟩
  filter_upwards [hR, eventually_add_le h.tendsto_sub 0] with n hn hτ t ht
  refine hn _ t ⟨?_, le_top⟩ (fun j _ => ?_) fun j hj => ?_
  · exact (h.mem (Fin.last m) n).1.trans ((le_add_of_nonneg_right (abs_nonneg R)).trans ht)
  · rcases (Fin.le_last j).eq_or_lt with rfl | hj
    · linarith [le_abs_self R]
    · linarith [hτ j _ hj, le_abs_self R]
  · exact (hj.not_gt (Fin.castSucc_lt_last j)).elim

variable (he : e.datum.IsRegular)
include he

/-- The limits of the monopoles tend to the last pair. -/
theorem exists_tendsto_limits : ∃ y : ℕ → MonopoleFloer.Field e.datum.Slice,
    (∀ n, IsStationary e.datum.isLocalFrameOn e.datum.field e.datum.perturbation (y n)) ∧
      (∀ᶠ n in atTop, TendsToField e.datum.frame atTop (z n) (y n)) ∧
      ∀ k, Tendsto (fun n => fieldNorm e.datum.frame k (y n - x (Fin.last _))) atTop (𝓝 0) :=
  he.exists_tendsto_limits e.sign_mul_self (T := τ (Fin.last m)) (fun n => ⟨(h.isFlowOn n).1,
    fun t ht => (h.isFlowOn n).2 t ⟨(h.mem _ n).1.trans ht, le_top⟩⟩) (h.isSmoothField _)
      fun _ _ => h.exists_fieldNorm_le _

/-- **The last piece.**  If the last pair is a monopole, all monopoles of the sequence tend to it
after gauge transformations near one, with bounds which do not depend on the monopole. -/
theorem exists_phase (h0 : (x (Fin.last _)).2 ≠ 0) :
    ∃ f : ℕ → e.datum.Slice → ℝ, (∀ n, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (f n)) ∧
    (∀ p, TendstoNearM (𝓡 3) atTop f (fun _ => 0) p) ∧
    (∀ᶠ n in atTop, ∃ y, IsStationary e.datum.isLocalFrameOn e.datum.field e.datum.perturbation y ∧
      TendsToField e.datum.frame atTop (z n) y ∧ gaugeField e.datum.isLocalFrameOn e.datum.field
        (fun p => Complex.exp (f n p * Complex.I)) y = x (Fin.last _)) ∧
    ∃ δ > 0, ∀ k, ∃ C R : ℝ, ∀ᶠ n in atTop, ∀ t ≥ τ (Fin.last m) n + R,
      pathNormNat e.datum.frame k (fun s => gaugeField e.datum.isLocalFrameOn e.datum.field
        (fun p => Complex.exp (f n p * Complex.I)) (z n (t + s)) - x (Fin.last _)) ≤
          C * Real.exp (-δ * (t - τ (Fin.last m) n)) := by
  have hu := e.datum.contMDiff_field
  have hu0 := e.datum.field_ne_zero
  have ht : IsTame e.datum.isLocalFrameOn e.datum.field e.datum.perturbation := e.datum.isTame
  have hx := h.isStationary he (Fin.last m)
  rw [Fin.succ_last] at hx
  have hN := he.isMorse.isMorseAt _ (mem_univ _) hx
  obtain ⟨y, hy, hzy, hyx⟩ := h.exists_tendsto_limits he
  obtain ⟨f, hfs, hf0, hfy⟩ := hN.exists_gaugeField_sub_le_of_tendsto hu hu0 ht h0
    (fun n => (hy n).smooth) hyx (ρ := fun _ => 0) fun k C => .of_forall fun n => by
      rw [(hy n).gradient_eq_zero, fieldNorm_zero_right, mul_zero]
  set g : ℕ → e.datum.Slice → ℂ := fun n p => Complex.exp (f n p * Complex.I)
  have hg (n : ℕ) : g n ∈ gaugeGroup e.datum.Slice := by
    simpa only [one_mul] using exp_mem_gaugeGroup (hfs n) 1
  -- the gauge transformations move the limits to the last pair
  have h1 : ∀ᶠ n in atTop,
      gaugeField e.datum.isLocalFrameOn e.datum.field (g n) (y n) = x (Fin.last _) := by
    obtain ⟨C, hC, h1⟩ := exists_norm_le_fieldNorm e.datum.isLocalFrameOn
    filter_upwards [hfy 2] with n h2
    have h3 := isSmoothField_gaugeField (he := e.datum.isLocalFrameOn)
      (SeibergWitten.contMDiff_direction e.datum.isLocalFrameOn e.datum.field hu hu0) (hg n)
        (hy n).smooth
    have h4 (p) := h1 (_ - x (Fin.last _)) (isSmoothField_sub h3 hx.smooth) p
    have h5 := mul_nonpos_of_nonneg_of_nonpos hC h2
    exact Prod.ext (funext fun p => sub_eq_zero.1 (norm_le_zero_iff.1 ((h4 p).1.trans h5)))
      (funext fun p => sub_eq_zero.1 (norm_le_zero_iff.1 ((h4 p).2.trans h5)))
  refine ⟨f, hfs, hf0, (h1.and hzy).mono fun n hn => ⟨y n, hy n, hn.2, hn.1⟩, ?_⟩
  obtain ⟨ε, hε, δ, hδ, h2⟩ := hN.exists_pathNormNat_sub_le hu hu0 ht
  refine ⟨δ, hδ, fun k => ?_⟩
  obtain ⟨C, hC⟩ := h2 k
  obtain ⟨D, hD⟩ := exists_pathNormNat_turnField_le (he := e.datum.isLocalFrameOn) hu hu0 k
    (fieldNorm e.datum.frame k (x (Fin.last _)) + 1)
  obtain ⟨R, hR, h3⟩ := h.exists_fieldNorm_le 3 hε
  obtain ⟨R', hR', h4⟩ := h.exists_fieldNorm_le (k + 2) one_pos
  refine ⟨|D| * (|C| * Real.exp (δ * max R R')), max R R' + 3, ?_⟩
  filter_upwards [h1, h3, h4, hzy, (hyx k).eventually_le_const one_pos] with n h1 h3 h4 h5 h6 t ht
  have hzs := h.isSmoothFamily_path n
  have h7 := hC e.sign (τ (Fin.last m) n + max R R') (z n) (y n) e.sign_mul_self hzs
    ⟨(h.isFlowOn n).1, fun t ht => (h.isFlowOn n).2 t ⟨(h.mem (Fin.last m) n).1.trans
      ((le_add_of_nonneg_right (hR.trans (le_max_left _ _))).trans ht), le_top⟩⟩
    (fun t ht => ⟨h3 t (by linarith [le_max_left R R']), h4 t (by linarith [le_max_right R R'])⟩)
    (hy n).smooth h5 t (by linarith)
  have h8 (s : ℝ) :
      gaugeField e.datum.isLocalFrameOn e.datum.field (g n) (z n (t + s)) - x (Fin.last _) =
        turnField e.datum.isLocalFrameOn e.datum.field (g n) (z n (t + s) - y n) := by
    have h9 := gaugeField_add_smul (he := e.datum.isLocalFrameOn) (u := e.datum.field) (g := g n)
      (y n) (z n (t + s) - y n) 1
    rw [one_smul, one_smul, add_sub_cancel] at h9
    rw [h9, h1, add_sub_cancel_left]
  have h9 : fieldNorm e.datum.frame k (y n) ≤ fieldNorm e.datum.frame k (x (Fin.last _)) + 1 := by
    have h9 := fieldNorm_add_le e.datum.isLocalFrameOn k (x := y n - x (Fin.last _))
      (isSmoothField_sub (hy n).smooth hx.smooth) hx.smooth
    rw [sub_add_cancel] at h9
    linarith
  have h10 := isSmoothFamily_comp hzs (contDiff_const.add contDiff_id : ContDiff ℝ ∞ (t + ·))
  refine (congrArg (pathNormNat _ k) (funext h8)).trans_le ((hD _ (hg n) (y n) (hy n).smooth h9
    (by rw [h1]; linarith) (fun s => z n (t + s) - y n)
      ⟨h10.1.sub ((hy n).smooth.1.comp contMDiff_snd),
        h10.2.sub ((hy n).smooth.2.comp contMDiff_snd)⟩).trans
          ((mul_le_mul (le_abs_self D) (h7.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
            (Real.exp_pos _).le)) (Real.sqrt_nonneg _) (abs_nonneg D)).trans_eq ?_))
  rw [mul_assoc |D|, mul_assoc |C|, ← Real.exp_add]
  ring_nf

omit h he in
/-- **The last pair** is in the class of the limits of the sequence. -/
theorem isRepresentedBy [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    {κ : Type*} {Φ : κ → S.End} {k : κ} {z : ℕ → ℝ → MonopoleFloer.Field (Φ k).datum.Slice}
    {w : Fin (m + 1) → ℝ → MonopoleFloer.Field (Φ k).datum.Slice}
    {x : Fin (m + 2) → MonopoleFloer.Field (Φ k).datum.Slice}
    (h : (Φ k).IsBrokenLimit t₀ (fun _ => ⊤) u z τ w x) (hk : (Φ k).datum.IsRegular)
    (hu : ∀ n, S.pairs.IsSmooth (u n)) {a : ∀ k, (Φ k).datum.CriticalClass}
    (ha : ∀ n, u n ∈ withLimits Φ a) : (a k).IsRepresentedBy (x (Fin.last _)) := by
  obtain ⟨y, hy, hzy, hyx⟩ := h.exists_tendsto_limits hk
  obtain ⟨-, h1⟩ := hk.isMorse.exists_gaugeField_eq_of_tendsto (Φ k).datum.contMDiff_field
    (Φ k).datum.field_ne_zero (Φ k).datum.isTame hy (fun _ => mem_univ _) (h.isSmoothField _) hyx
  obtain ⟨n, hn, g, hg, hgx⟩ := (hzy.and h1).exists
  obtain ⟨δ, hδ, h2⟩ := End.exists_isAsymptotic (a := u n) hk (b := t₀) (c := 0) (r := t₀)
    (h.isSmoothFamily_path n) ⟨(h.isFlowOn n).1, fun t ht => (h.isFlowOn n).2 t ⟨ht, le_top⟩⟩
      (hy n) hn fun t ht => ⟨h.time_eq_zero n t ht le_top, by
        rw [h.slice_eq n t ht le_top, sub_zero]⟩
  exact hgx ▸ (h2.isRepresentedBy hδ (hy n).smooth (hu n) (ha n)).gaugeField hg

end FurtherProofs.MonopoleKnot.SpincBundle.End.IsBrokenLimit
