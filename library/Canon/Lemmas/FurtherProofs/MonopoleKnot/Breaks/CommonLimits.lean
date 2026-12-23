/-
Monopoles on a four-manifold whose limits at the ends converge are moved to common limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.Phases
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.LimitTransforms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.GaugeLimits

/-!
# Common limits

A sequence of monopoles on a four-manifold with ends converges on compact sets and loses
trajectories at the ends.  After gauge transformations near one all monopoles of the sequence have
the same limits at the ends, and they tend to them exponentially, with bounds which do not depend on
the monopole.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_tendstoNearM`: functions on the slices which
  tend to zero.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_common_limits`: the common limits.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer SmoothConvergence

noncomputable section

namespace FurtherProofs

/-- **Functions on the slices which tend to zero** are given far out by functions on the manifold
which tend to zero. -/
theorem InstantonKnot.IsEndSystem.exists_tendstoNearM {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [J.Boundaryless] {d : ℕ} {T : InstantonKnot.MetricFrame I M (d + 1)} {κ : Type*} {τ : M → ℝ}
    {Φ : κ → T.End J}
    (h : InstantonKnot.IsEndSystem τ Φ) {f : ℕ → ∀ k, (Φ k).Slice → ℝ}
    (hf : ∀ n k, ContMDiff J 𝓘(ℝ) ∞ (f n k))
    (h0 : ∀ k y, TendstoNearM J atTop (fun n => f n k) (fun _ => 0) y) :
    ∃ ξ : ℕ → M → ℝ, (∀ n, ContMDiff I 𝓘(ℝ) ∞ (ξ n)) ∧
      (∀ x, TendstoNearM I atTop ξ (fun _ => 0) x) ∧
      ∀ n k t y, 1 ≤ (Φ k).sign * t → ξ n ((Φ k).map (t, y)) = f n k y := by
  set χ : M → ℝ := fun x => Real.smoothTransition (2 * τ x - 1)
  have hχ : ContMDiff I 𝓘(ℝ) ∞ χ := (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).comp_contMDiff h.contMDiff
  -- the functions are extended continuously
  have key {g : ℕ → ∀ k, (Φ k).Slice → ℝ} {g₀ : ∀ k, (Φ k).Slice → ℝ} {v : ℕ → M → ℝ}
      {v₀ : M → ℝ} (hv : ∀ n k, ∀ p ∈ (Φ k).map.source, v n ((Φ k).map p) = g n k p.2)
      (hv₀ : ∀ k, ∀ p ∈ (Φ k).map.source, v₀ ((Φ k).map p) = g₀ k p.2)
      (hg : ∀ k y, TendstoNearM J atTop (fun n => g n k) (g₀ k) y) (x : M) :
      TendstoNearM I atTop (fun n x => χ x * v n x) (fun x => χ x * v₀ x) x := by
    rcases lt_or_ge (τ x) (1 / 2) with hx | hx
    · have h1 {y : M} (hy : τ y < 1 / 2) : χ y = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      refine (tendstoNearM_const (g := fun _ : M => (0 : ℝ)) isOpen_univ (mem_univ x)
        contMDiffOn_const).congr ((isOpen_lt h.contMDiff.continuous continuous_const).mem_nhds hx)
          (.of_forall fun n y hy => ?_) fun y hy => ?_ <;>
        · dsimp only
          rw [h1 hy, zero_mul]
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (x := x) (by linarith)
      have hk := (Φ k).map.map_source hp
      have h1 : TendstoNearM J atTop (fun n => g n k) (g₀ k)
        ((Φ k).map.symm ((Φ k).map p)).2 := hg k _
      have h2 := TendstoNearM.comp_right (φ := fun y => ((Φ k).map.symm y).2)
        (Φ k).map.open_target hk (contMDiff_snd.comp_contMDiffOn
          (Φ k).isIdentification.contMDiffOn_symm) h1
      have h3 {n : ℕ} {y : M} (hy : y ∈ (Φ k).map.target) : v n y = g n k ((Φ k).map.symm y).2 := by
        rw [← hv n k _ ((Φ k).map.map_target hy), (Φ k).map.right_inv hy]
      have h4 {y : M} (hy : y ∈ (Φ k).map.target) : v₀ y = g₀ k ((Φ k).map.symm y).2 := by
        rw [← hv₀ k _ ((Φ k).map.map_target hy), (Φ k).map.right_inv hy]
      exact ((tendstoNearM_const isOpen_univ (mem_univ _) hχ.contMDiffOn).comp₂ h2
        (Φ := fun a b => a * b) (contDiff_fst.mul contDiff_snd)).congr
          ((Φ k).map.open_target.mem_nhds hk) (.of_forall fun n y hy => congrArg (χ y * ·) (h3 hy))
            fun y hy => congrArg (χ y * ·) (h4 hy)
  choose v hv using fun n => h.exists_map_eq_apply fun k p => f n k p.2
  refine ⟨fun n x => χ x * v n x, fun n x => ?_, fun x => ?_, fun n k t y ht => ?_⟩
  · obtain ⟨O, hO, hx, -, h1⟩ := (key (fun _ => hv n) (hv n) (fun k y => tendstoNearM_const
      isOpen_univ (mem_univ y) (hf n k).contMDiffOn) x).exists_contMDiffOn
    exact h1.contMDiffAt (hO.mem_nhds hx)
  · simpa only [mul_zero] using key (v₀ := fun _ => 0) hv (fun _ _ _ => rfl) h0 x
  · have hp := ((Φ k).mem_source_map (t, y)).2 (one_pos.trans_le ht)
    have h1 : χ ((Φ k).map (t, y)) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [h.apply_map k _ hp]; linarith)
    dsimp only
    rw [h1, one_mul, hv n k _ hp]

namespace MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {κ : Type*} [Finite κ] {τ : M → ℝ} {Φ : κ → S.End}

/-- **Common limits.**  If the last pairs are monopoles, all members of the sequence have these
limits after gauge transformations near one, with bounds which do not depend on the member. -/
theorem exists_common_limits (h : IsEndSystem τ fun k => (Φ k).toMetricEnd)
    (hN : ∀ k, (Φ k).datum.IsRegular) {t₀ : ℝ} (ht₀ : 0 < t₀) {u : ℕ → M → PairSpace}
    {a : M → PairSpace} (hu : ∀ n, S.pairs.IsSmooth (u n)) (ha : S.pairs.IsSmooth a)
    (hua : S.pairs.ConvergesSmoothly univ u a) {m : κ → ℕ}
    {z : ∀ k, ℕ → ℝ → MonopoleFloer.Field (Φ k).datum.Slice} {t : ∀ k, Fin (m k + 1) → ℕ → ℝ}
    {w : ∀ k, Fin (m k + 1) → ℝ → MonopoleFloer.Field (Φ k).datum.Slice}
    {x : ∀ k, Fin (m k + 2) → MonopoleFloer.Field (Φ k).datum.Slice}
    (hb : ∀ k, (Φ k).IsBrokenLimit t₀ (fun _ => ⊤) u (z k) (t k) (w k) (x k))
    (h0 : ∀ k, (x k (Fin.last _)).2 ≠ 0) :
    ∃ v : ℕ → M → PairSpace, (∀ n, S.pairs.IsSmooth (v n) ∧ IsGaugeEquivalent T (u n) (v n)) ∧
      S.pairs.ConvergesSmoothly univ v a ∧
      (∀ᶠ n in atTop, ∀ k, ∃ δ > 0,
        (Φ k).IsAsymptotic (v n) (x k (Fin.last _)) (max t₀ 1) δ) ∧
      ∀ k, ∃ δ > 0, ∀ j, ∃ C R : ℝ, ∀ᶠ n in atTop, ∀ s ≥ t k (Fin.last _) n + R,
        pathNormNat (Φ k).datum.frame j (fun r => (Φ k).slice (v n) ((Φ k).sign * (s + r)) -
          x k (Fin.last _)) ≤ C * Real.exp (-δ * (s - t k (Fin.last _) n)) := by
  choose f hf hf0 hfy δ hδ hd using fun k => (hb k).exists_phase (hN k) (h0 k)
  obtain ⟨ξ, hξ, hξ0, hξf⟩ := h.exists_tendstoNearM (f := fun n k => f k n) (fun n k => hf k n) hf0
  have hexp : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (t * Complex.I) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  set g : ℕ → M → ℂ := fun n p => Complex.exp (ξ n p * Complex.I)
  have hg (n : ℕ) : ContMDiff I 𝓘(ℝ, ℂ) ∞ (g n) := hexp.comp_contMDiff (hξ n)
  have hgf (n : ℕ) (k : κ) (t : ℝ) (y : (Φ k).datum.Slice) (ht : 1 ≤ (Φ k).sign * t) :
      g n ((Φ k).map (t, y)) = Complex.exp (f k n y * Complex.I) :=
    congrArg (fun r : ℝ => Complex.exp (r * Complex.I)) (hξf n k t y ht)
  have hvs (n : ℕ) : S.pairs.IsSmooth (gauge T (g n) (u n)) := MetricBundle.isSmooth_iff.2 fun x =>
    isSmoothAt_gauge (hg n x) (Complex.exp_ne_zero _) ((hu n).isSmoothAt x)
  refine ⟨fun n => gauge T (g n) (u n), fun n => ⟨hvs n, g n, hg n,
    fun p => Complex.norm_exp_ofReal_mul_I _, rfl⟩, ?_, ?_, fun k => ⟨δ k, hδ k, fun j => ?_⟩⟩
  · refine (MetricBundle.convergesSmoothly_iff isOpen_univ (fun n x _ => (hvs n).isSmoothAt x)
      fun x _ => ha.isSmoothAt x).2 fun x _ => ?_
    have h1 := tendstoSmoothlyAt_gauge ((hξ0 x).comp isOpen_univ hexp.contDiffOn trivial)
      (Complex.exp_ne_zero _) ((MetricBundle.convergesSmoothly_iff isOpen_univ
        (fun n x _ => (hu n).isSmoothAt x) fun x _ => ha.isSmoothAt x).1 hua x trivial)
    have h2 : gauge T ((fun t : ℝ => Complex.exp (t * Complex.I)) ∘ fun _ => 0) a = a := by
      refine (congrArg (gauge T · a) (funext fun _ => ?_)).trans (gauge_one a)
      simp
    rwa [h2] at h1
  · filter_upwards [eventually_all.2 hfy] with n hn k
    obtain ⟨y, hy, hzy, hyx⟩ := hn k
    obtain ⟨δ, hδ, h1⟩ := End.exists_isAsymptotic (a := u n) (hN k) (b := t₀) (c := 0) (r := t₀)
      ((hb k).isSmoothFamily_path n) ⟨((hb k).isFlowOn n).1, fun t ht =>
        ((hb k).isFlowOn n).2 t ⟨ht, le_top⟩⟩ hy hzy fun t ht =>
          ⟨(hb k).time_eq_zero n t ht le_top, by rw [(hb k).slice_eq n t ht le_top, sub_zero]⟩
    refine ⟨δ, hδ, hyx ▸ h1.gauge (hu n) hy.smooth (hg n) ?_ fun t y ht => ?_⟩
    · simpa only [one_mul] using exp_mem_gaugeGroup (hf k n) 1
    · exact hgf n k t y ht
  · obtain ⟨C, R, h1⟩ := hd k j
    refine ⟨C, max R 1, h1.mono fun n hn s hs => (pathNormNat_congr j fun r hr => ?_).trans_le
      (hn s (by linarith [le_max_left R 1]))⟩
    have hs1 : t₀ + 1 ≤ s := by linarith [le_max_right R 1, ((hb k).mem (Fin.last _) n).1]
    filter_upwards [lt_mem_nhds (show -t₀ < r by linarith [hr.1]),
      lt_mem_nhds (show -1 < r by linarith [hr.1])] with q hq hq1
    have h2 : (Φ k).sign * ((Φ k).sign * (s + q)) = s + q := by
      rw [← mul_assoc, (Φ k).sign_mul_self, one_mul]
    have h3 : 1 ≤ (Φ k).sign * ((Φ k).sign * (s + q)) := by
      rw [h2]
      linarith
    rw [(Φ k).slice_gauge (hg n) (((Φ k).mem_times _).2 (one_pos.trans_le h3)),
      (hb k).slice_eq n (s + q) (by linarith) le_top]
    simp only [hgf n k _ _ h3]

end MonopoleKnot.SpincBundle

end FurtherProofs
