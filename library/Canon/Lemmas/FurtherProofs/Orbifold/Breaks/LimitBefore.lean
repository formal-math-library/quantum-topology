/-
Families of solutions converge before the times at which they are quiet.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.QuietLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.QuietSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.QuietTimes
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CutTails
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Dimension
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Ends

/-!
# Limits before quiet times

Connections on a four-orbifold with cylindrical ends solve the perturbed equation of
anti-self-duality approximately before times which tend to infinity, and far out they have little
energy before these times.  Then they converge before these times, up to bubbles.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_limit_of_quiet`: limits of connections
  which have little energy far out.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_cut_before`: connections are cut at times
  at which they are quiet.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_limit_before`: limits before such times.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type*} [Finite κ] {N : κ → SliceDatum J} [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ}
  (W : F.Ends N ε) [SigmaCompactSpace M] {ι : Type*} {l : Ultrafilter ι} {Q : Perturbation F}
  {A : ι → M → FormSpace} {t : ι → ℝ} {R : ℝ} {ν : ℕ}

omit [T2Space M] [Finite κ] [∀ k, ConnectedSpace (N k).Slice] [SigmaCompactSpace M]
  [I.Boundaryless] in
/-- The self-dual curvature where the perturbed equation holds up to a small error. -/
private theorem norm_selfDualCurvature_le {A : M → FormSpace} (hA : F.IsConnection A) {x : M}
    {δ : ℝ} (h : ‖Q.equation A x‖ ≤ δ) (i : Fin 3) :
    ‖F.selfDualCurvature A i x‖ ≤ δ + Q.bound := by
  have h1 : F.selfDualCurvature A i x = Q.equation A x i.succ - Q.toFun A x i.succ :=
    (add_sub_cancel_right _ _).symm
  rw [h1]
  exact (norm_sub_le _ _).trans (add_le_add ((PiLp.norm_apply_le _ _).trans h)
    ((PiLp.norm_apply_le _ _).trans (enorm_le_coe.1 (Q.enorm_le x hA))))

/-- **Limits of connections with little energy far out.** -/
theorem exists_limit_of_quiet (hM : (∀ x, F.IsCalmAt l A x) ∨ HasIndexStep ν I M ∧
      ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) (hQ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun R)
    (hA : ∀ n, F.IsConnection (A n)) {u : ∀ k, (N k).CriticalClass}
    (hu : ∀ᶠ n in l, A n ∈ W.withLimits u)
    (h0 : ∀ᶠ n in l, ∀ x, R < W.time x → Q.equation (A n) x = 0)
    (hq : ∀ δ > 0, ∃ R, ∀ᶠ n in l, ∫⁻ x in {x | R < W.time x},
      F.endDensity W.time (A n) x ∂T.volume ≤ ENNReal.ofReal δ)
    (h : Q.IsApproximateSolution
      {Q | ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun R} W.time l A) :
    ∃ (B : M → FormSpace) (m : ℕ), ν ∣ m ∧ F.theory.IsField B ∧ F.IsSolution Q.toFun B ∧
      B ∈ W.withLimits u ∧ Integrable (F.chargeDensity B) T.volume ∧
      Tendsto (fun n => F.charge (A n)) l (𝓝 (F.charge B + m / 4)) ∧
      (m = 0 → ∀ δ > 0, ∀ᶠ n in l, ∃ g ∈ F.gaugeGroup,
        T.IsClose ∅ (F.gaugeTransform g (A n)) B δ) := by
  have hΦ := W.isEndSystem
  have (k : κ) : ConnectedSpace (W.toEnd k).toEnd.Slice :=
    inferInstanceAs (ConnectedSpace (N k).Slice)
  obtain ⟨𝓑, -, hqe⟩ := hΦ.exists_hasQuietEnds (Φ := W.toEnd) hN hW
  obtain ⟨ε₁, hε₁, htails⟩ := (hqe Q R hQ).exists_hasQuietTails hΦ.contMDiff.continuous
  refine W.exists_limit hM hN hQ (hqe Q R hQ) hu h
    (htails hA ⟨R, h0.mono fun n hn => ⟨Q, hQ, hn⟩⟩ ?_)
    ⟨0 + Q.bound, R, h0.mono fun n hn x hx i => norm_selfDualCurvature_le (hA n) ?_ i⟩
  · simpa only [ENNReal.ofReal_coe_nnreal] using hq ε₁ hε₁
  · rw [hn x hx, norm_zero]

omit [SigmaCompactSpace M] in
/-- **Connections are cut at quiet times.**  The new ones are quiet at the ends and have limits
there, and before the times `t n` they are the given ones. -/
theorem exists_cut_before (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) (hQ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun R)
    (ht : Tendsto t l atTop) (hA : ∀ n, F.IsConnection (A n))
    (h0 : ∀ r, ∀ᶠ n in l, ∀ x, R < W.time x → W.time x < t n + r → Q.equation (A n) x = 0)
    (hE : ∃ C : ℝ≥0, ∀ᶠ n in l,
      ∫⁻ x in {x | W.time x ≤ t n}, F.endDensity W.time (A n) x ∂T.volume ≤ C)
    (hq : ∀ δ > 0, ∃ R, ∀ r, ∀ᶠ n in l, ∫⁻ x in {x | R < W.time x ∧ W.time x < t n + r},
      F.endDensity W.time (A n) x ∂T.volume ≤ ENNReal.ofReal δ) :
    ∃ (u : ∀ k, (N k).CriticalClass) (𝓑 : Set (M → FormSpace)) (A' : ι → M → FormSpace),
      Q.HasQuietEnds {Q | ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun R} W.time 𝓑 ∧
      Q.HasQuietTails W.time 𝓑 l A' ∧ (∀ n, F.IsConnection (A' n)) ∧
      (∀ n x, W.time x ≤ t n → A' n x = A n x) ∧
      (∃ C : ℝ≥0, ∀ᶠ n in l, ∫⁻ x, F.endDensity W.time (A' n) x ∂T.volume ≤ C) ∧
      (∀ᶠ n in l, F.theory.IsField (A' n) ∧ A' n ∈ W.withLimits u) ∧
      (∃ Λ r, ∀ᶠ n in l, ∀ x, r < W.time x → ∀ i, ‖F.selfDualCurvature (A' n) i x‖ ≤ Λ) ∧
      (∀ c, Tendsto (fun n => F.charge (A' n)) l (𝓝 c) → Tendsto (fun n => (Real.pi ^ 2)⁻¹ *
        ∫ x in {x | W.time x ≤ t n}, F.chargeDensity (A n) x ∂T.volume) l (𝓝 c)) ∧
      ∀ δ > 0, ∃ R, ∀ᶠ n in l, ∀ k r, R ≤ ε k * r → ε k * r ≤ t n →
        (N k).IsNear δ ((W.toEnd k).slice (A n) r) (u k) := by
  have hΦ := W.isEndSystem
  have (k : κ) : ConnectedSpace (W.toEnd k).toEnd.Slice :=
    inferInstanceAs (ConnectedSpace (N k).Slice)
  obtain ⟨u, A', hA'⟩ := hΦ.exists_isQuietCut (Φ := W.toEnd) hN hQ hA ht (fun r => by
    filter_upwards [h0 r, ht.eventually_ge_atTop (R + r)] with n hn hR x hx
    obtain ⟨h1, h2⟩ := abs_lt.1 hx
    exact hn x (by linarith) (by linarith)) fun r => by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (W.tendsto_lintegral_of_quiet ht hq r) (fun _ => zero_le) fun n => ?_
      exact lintegral_mono_set fun x (hx : |W.time x - t n| < r) => hx.le
  have hτ : Continuous W.time := hΦ.contMDiff.continuous
  have hloc {n : ι} {x : M} (hx : W.time x < t n) : A' n =ᶠ[𝓝 x] A n :=
    (hτ.continuousAt.eventually_lt continuousAt_const hx).mono fun y hy => hA'.apply_eq hy.le
  obtain ⟨𝓑, h𝓑, hqe⟩ := hΦ.exists_hasQuietEnds (Φ := W.toEnd) hN hW
  refine ⟨u, 𝓑, A', hqe Q R hQ, hA'.hasQuietTails hQ h𝓑 hΦ hA ht h0 fun δ hδ => by
      simpa only [ENNReal.ofReal_coe_nnreal] using hq δ hδ, hA'.isConnection,
    fun n x => hA'.apply_eq, ?_, ?_, ⟨1 + Q.bound, R, ?_⟩, fun c hc => hΦ.tendsto_charge_before ht
      hA'.isConnection (fun n x => hA'.apply_eq) hc (hA'.tendsto_charge hΦ hQ ht), fun δ hδ =>
        W.exists_isNear_before hN ht hA ⟨max R 0, fun r => ?_⟩ hq (u := u) (fun δ hδ => ?_) hδ⟩
  · obtain ⟨C, hC⟩ := hE
    refine ⟨C + 1, ?_⟩
    filter_upwards [hC, (hA'.tendsto_energy hΦ hQ ht).eventually_le_const one_pos] with n h1 h2
    have h3 : {x | W.time x < t n} ∪ {x | t n ≤ W.time x} = univ :=
      eq_univ_of_forall fun x => lt_or_ge (W.time x) (t n)
    rw [← setLIntegral_univ, ← h3, ENNReal.coe_add]
    refine (lintegral_union_le _ _ _).trans (add_le_add (le_trans (le_of_eq ?_)
      ((lintegral_mono_set fun x (hx : W.time x < t n) => hx.le).trans h1)) h2)
    refine setLIntegral_congr_fun (measurableSet_lt hτ.measurable measurable_const) fun x hx => ?_
    simp only [endDensity, energyDensity, curvature_congr (hloc hx)]
  · filter_upwards [hA'.mem_withLimits, hA'.isConstantAfter] with n hn hc
    exact ⟨⟨hA'.isConnection n, W.exists_norm_le (hA'.isConnection n) hc⟩, hn⟩
  · filter_upwards [h0 0, hA'.norm_le one_pos] with n hn hn' x hx i
    rcases lt_or_ge (W.time x) (t n) with hxt | hxt
    · have h2 : F.selfDualCurvature (A' n) i x = F.selfDualCurvature (A n) i x := by
        simp only [selfDualCurvature, curvature_congr (hloc hxt)]
      rw [h2]
      exact norm_selfDualCurvature_le (hA n)
        (by rw [hn x hx (by linarith), norm_zero]; exact zero_le_one) i
    · exact norm_selfDualCurvature_le (hA'.isConnection n) (hn' x hxt).1 i
  · filter_upwards [h0 r] with n hn k s y hs hs' i
    obtain ⟨hR, h0⟩ := max_lt_iff.1 hs
    have h2 : W.time ((W.toEnd k).toEnd.map (s, y)) = ε k * s := W.time_map k h0
    have h1 := hn ((W.toEnd k).toEnd.map (s, y)) (by rwa [h2]) (by rwa [h2])
    rw [Perturbation.equation, Pi.add_apply, hQ k _ (hA n) s y hR] at h1
    exact congrArg (fun a : FormSpace => a i.succ) h1
  · filter_upwards [hA'.exists_near hδ, ht.eventually_gt_atTop 0] with n hn h0 k s hs
    obtain ⟨X, hX, g, hg, h1⟩ := hn k s hs.ge
    have h2 : (W.toEnd k).slice (A' n) s = (W.toEnd k).slice (A n) s := funext fun y =>
      PiLp.ext fun i => congrArg (fun v : FormSpace => v i.succ)
        (hA'.apply_eq ((W.time_map k (p := (s, y)) (h0.trans_eq hs.symm)).trans_le hs.le))
    exact ⟨X, hX, g, hg, h2 ▸ h1⟩

/-- **Limits before quiet times.**  It is enough that connections with bounded energy which agree
with the connections `A n` before the times `t n` are approximate solutions. -/
theorem exists_limit_before (hM : (∀ x, F.IsCalmAt l A x) ∨ HasIndexStep ν I M ∧
      ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) (hQ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun R)
    (ht : Tendsto t l atTop) (hA : ∀ n, F.IsConnection (A n))
    (h0 : ∀ r, ∀ᶠ n in l, ∀ x, R < W.time x → W.time x < t n + r → Q.equation (A n) x = 0)
    (hE : ∃ C : ℝ≥0, ∀ᶠ n in l,
      ∫⁻ x in {x | W.time x ≤ t n}, F.endDensity W.time (A n) x ∂T.volume ≤ C)
    (hq : ∀ δ > 0, ∃ R, ∀ r, ∀ᶠ n in l, ∫⁻ x in {x | R < W.time x ∧ W.time x < t n + r},
      F.endDensity W.time (A n) x ∂T.volume ≤ ENNReal.ofReal δ)
    (h : ∀ A' : ι → M → FormSpace, (∀ n, F.IsConnection (A' n)) →
      (∀ n x, W.time x ≤ t n → A' n x = A n x) →
      (∃ C : ℝ≥0, ∀ᶠ n in l, ∫⁻ x, F.endDensity W.time (A' n) x ∂T.volume ≤ C) →
        Q.IsApproximateSolution {Q | ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun R} W.time l A') :
    ∃ (u : ∀ k, (N k).CriticalClass) (B : M → FormSpace) (m : ℕ), ν ∣ m ∧ F.theory.IsField B ∧
      F.IsSolution Q.toFun B ∧ B ∈ W.withLimits u ∧ Integrable (F.chargeDensity B) T.volume ∧
      Tendsto (fun n => (Real.pi ^ 2)⁻¹ *
        ∫ x in {x | W.time x ≤ t n}, F.chargeDensity (A n) x ∂T.volume) l
          (𝓝 (F.charge B + m / 4)) ∧
      (∀ δ > 0, ∃ R, ∀ᶠ n in l, ∀ k r, R ≤ ε k * r → ε k * r ≤ t n →
        (N k).IsNear δ ((W.toEnd k).slice (A n) r) (u k)) ∧
      (m = 0 → ∀ δ > 0, ∀ᶠ n in l, ∃ A', F.theory.IsField A' ∧
        (∀ x, W.time x ≤ t n → A' x = A n x) ∧ ∃ g ∈ F.gaugeGroup,
          T.IsClose ∅ (F.gaugeTransform g A') B δ) := by
  obtain ⟨u, 𝓑, A', hqe, hqt, hA', hAA, hE, hu, hF, hc, hn⟩ :=
    W.exists_cut_before hW hN hQ ht hA h0 hE hq
  have hcalm (x : M) (hx : F.IsCalmAt l A x) : F.IsCalmAt l A' x :=
    hx.congr ((isOpen_lt W.isEndSystem.contMDiff.continuous continuous_const).mem_nhds
      (lt_add_one (W.time x))) ((ht.eventually_ge_atTop (W.time x + 1)).mono fun n hn y hy =>
        hAA n y ((le_of_lt hy).trans hn))
  obtain ⟨B, m, hνm, hB, hBs, hBu, hBi, hBc, hm⟩ := W.exists_limit
    (hM.imp_left fun h x => hcalm x (h x)) hN hQ hqe (hu.mono fun n hn => hn.2) (h A' hA' hAA hE)
    hqt hF
  exact ⟨u, B, m, hνm, hB, hBs, hBu, hBi, hc _ hBc, hn, fun hm0 δ hδ => (hu.and (hm hm0 δ hδ)).mono
    fun n hn => ⟨A' n, hn.1.1, hAA n, hn.2⟩⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends
