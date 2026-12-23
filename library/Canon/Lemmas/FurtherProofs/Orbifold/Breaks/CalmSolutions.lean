/-
Solutions and near solutions on four-orbifolds whose energy does not concentrate.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.InnerLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.NearSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.ParameterLimits

/-!
# Solutions whose energy does not concentrate

On a four-orbifold with cylindrical ends connections solve the equations of a family up to later and
later times.  If their energy does not concentrate, they have limits before these times, and there
are no bubbles.  No condition on the strata or on the index is needed.  The same holds for one
parameter if the equation holds off a compact set only, and on this set up to errors which tend to
zero in Lebesgue spaces.

## Main results

* `FurtherProofs.Orbifold.Family.IsAdapted.exists_isLimitBefore_of_isCalmAt`: solutions.
* `FurtherProofs.Orbifold.Family.IsAdapted.exists_isNearUntil_of_isCalmAt`: near solutions.
-/

open scoped Topology ENNReal NNReal
open Set MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ]
  {N : κ → SliceDatum J} [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ} {W : F.Ends N ε}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {ι : Type*}
  {l : Ultrafilter ι} {t : ι → ℝ} {l₀ : Λ} {Z : Λ → (M → FormSpace) → Φ}

/-- **Solutions whose energy does not concentrate** have limits before quiet times, with no
bubbles. -/
theorem Family.IsAdapted.exists_isLimitBefore_of_isCalmAt [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    {z : ι → Λ × (M → FormSpace)} (hP : P.IsAdapted W)
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) (hl : Tendsto (fun n => (z n).1) l (𝓝 l₀))
    (hz : ∀ n, F.IsConnection (z n).2)
    (h0 : ∀ r, ∀ᶠ n in l, ∀ x, W.time x < t n + r → (P.problem Z).equation (z n) x = 0)
    (hq : W.IsQuietUntil l (fun n => (z n).2) t) (hF : ∀ y, F.IsCalmAt l (fun n => (z n).2) y) :
    ∃ u B, W.IsLimitBefore (P.problem Z) l z t (l₀, B) u 0 := by
  obtain ⟨u, B, m, hm, h⟩ := hP.exists_isLimitBefore_of_isSmallOn (ν := 0) (.inl hF) hW hN hl
    hq.tendsto hz isCompact_empty (fun r => (h0 r).mono fun n hn x _ => hn x)
    (MetricFrame.isSmallOn_of_forall (fun _ _ => .of_forall fun _ _ h => h.elim) one_pos)
    hq.exists_lintegral_le fun δ hδ => hq.exists_lintegral_lt_le hδ
  exact ⟨u, B, zero_dvd_iff.1 hm ▸ h⟩

/-- **Near solutions whose energy does not concentrate** have a limit before quiet times, and no
charge is lost there. -/
theorem Family.IsAdapted.exists_isNearUntil_of_isCalmAt {A : ι → M → FormSpace} {D : Set M}
    (hP : P.IsAdapted W) (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) (hA : ∀ n, F.IsConnection (A n)) (hD : IsCompact D)
    (h0 : ∀ r, ∀ᶠ n in l, ∀ x ∉ D, W.time x < t n + r → (P.problem Z).equation (l₀, A n) x = 0)
    (hD0 : ∀ p ∈ errorExponents, Tendsto (fun n =>
      eLpNorm ((P.problem Z).equation (l₀, A n)) p (T.volume.restrict D)) l (𝓝 0))
    (hq : W.IsQuietUntil l A t) (hF : ∀ x, F.IsCalmAt l A x) :
    ∃ u B, F.theory.IsField B ∧ (P.problem Z).equation (l₀, B) = 0 ∧ B ∈ W.withLimits u ∧
      W.IsNearUntil l A t u (F.charge B) := by
  have hΦ := W.isEndSystem
  have hτ := hΦ.contMDiff.continuous
  set G := P.metric l₀
  have hG1 (x : M) (hx : x ∉ P.core) : G.toFun x = 1 := P.metric_eq_one l₀ hx
  obtain ⟨R, hR, hG, Q, hcore, hDR, hQ, hQs⟩ := hP.exists_perturbation l₀ hD
  set W₀ := W.stretch hR hG
  have hB (n : ι) : (F.stretch G).IsConnection (G.components (A n)) :=
    (F.isConnection_components G).2 (hA n)
  have heq (n : ι) (x : M) : Q.equation (G.components (A n)) x =
      (P.problem Z).equation (l₀, A n) x := P.equation_components hQ (A n) x
  have hFG (x : M) := (isCalmAt_stretch_iff hA P.isCompact_core hG1).2 (hF x)
  have hτ₀ := W₀.isEndSystem.contMDiff.continuous
  -- the energy for the metric `G`
  have hE : ∃ C : ℝ≥0, ∀ᶠ n in l, ∫⁻ x in {x | W₀.time x ≤ t n - R},
      (F.stretch G).endDensity W₀.time (G.components (A n)) x ∂(T.stretch G).volume ≤ C := by
    obtain ⟨C, hC⟩ := hq.exists_lintegral_le
    obtain ⟨C₁, hC₁⟩ := exists_lintegral_le_of_isCalmAt (hΦ.isCompact_le R) fun x _ => hFG x
    obtain ⟨C₂, -, hC₂⟩ := W.exists_lintegral_stretch_le_of_lt hR hG
    refine ⟨C₁ + C₂ * C, ?_⟩
    filter_upwards [hC, hC₁] with n h1 h2
    have h3 : {x | W₀.time x ≤ t n - R} ⊆
        {x | W.time x ≤ R} ∪ {x | R < W.time x ∧ W.time x ≤ t n} := fun x hx =>
      (le_or_gt (W.time x) R).imp id fun h => ⟨h, (sub_le_sub_iff_right R).1 hx⟩
    refine (lintegral_mono_set h3).trans ((lintegral_union_le _ _ _).trans ?_)
    push_cast
    refine add_le_add ((lintegral_mono fun x =>
      ((F.stretch G).isEnergyPart_endDensity _).le _ x).trans h2) ((hC₂ (A n) _ (hA n)
        (hτ.measurable measurableSet_Ioc) fun x hx => hx.1).trans ?_)
    gcongr
    exact (lintegral_mono_set fun x hx => hx.2).trans h1
  -- the connections are cut
  have ht : Tendsto (fun n => t n - R) l atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-R) hq.tendsto
  obtain ⟨u, 𝓑, A', hqe, hqt, hA', hAA, -, hu, -, hc, hn⟩ := W₀.exists_cut_before (l := l)
    (A := fun n => G.components (A n)) (t := fun n => t n - R)
    (fun U hU hne => W.exists_time_stretch_pos hR hG (isClopenOnStrata hU) (hW U hU hne)) hN hQs
    ht hB (fun r => (h0 r).mono fun n hn x hx hxr => (heq n x).trans
      (hn x (fun h => (hDR x h).not_gt (sub_pos.1 hx)) (by
        have h1 : W.time x - R < t n - R + r := hxr
        linarith))) hE
    fun δ hδ => W.exists_forall_lintegral_stretch_le hR hG hA
      (fun δ hδ => hq.exists_lintegral_lt_le hδ) hδ
  have hF' (x : M) : (F.stretch G).IsCalmAt l A' x :=
    (hFG x).congr ((isOpen_lt hτ₀ continuous_const).mem_nhds (lt_add_one (W₀.time x)))
      ((ht.eventually_ge_atTop (W₀.time x + 1)).mono fun n hn y hy =>
        hAA n y ((le_of_lt hy).trans hn))
  have herr (p : ℝ≥0∞) (hp : p ∈ errorExponents) :
      Tendsto (fun n => eLpNorm (Q.equation (A' n)) p (T.stretch G).volume) l (𝓝 0) := by
    obtain ⟨hp1, hpt⟩ := one_le_and_ne_top hp
    obtain ⟨s, hs⟩ := hqt.exists_tendsto
    obtain ⟨S, hS⟩ := Q.exists_toFun_eq_of_le W₀.isEndSystem hQs
    obtain ⟨v, -, hv, -⟩ := G.exists_volume_le P.isCompact_core hG1
    have h1 := (ENNReal.Tendsto.const_mul (a := (v : ℝ≥0∞) ^ (1 / p).toReal) (hD0 p hp)
      (.inr (by finiteness))).add (hs p hp)
    rw [mul_zero, add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [h0 0, ht.eventually_gt_atTop (max S s)] with n hn hn'
    obtain ⟨hnS, hns⟩ := max_lt_iff.1 hn'
    have hm : MeasurableSet {x | W₀.time x ≤ s} := measurableSet_le hτ₀.measurable measurable_const
    have h2 (x : M) (hx : W₀.time x ≤ s) :
        Q.equation (A' n) x = (P.problem Z).equation (l₀, A n) x := by
      have h2 : A' n =ᶠ[𝓝 x] G.components (A n) := by
        filter_upwards [(isOpen_lt hτ₀ continuous_const).mem_nhds (hx.trans_lt hns)] with y hy
        exact hAA n y (le_of_lt hy)
      refine Eq.trans (congrArg₂ (· + ·) ?_ (hS _ (A' n) _ (hB n) (hA' n) hnS.le
        (fun y hy => hAA n y hy.le) x (hx.trans_lt hns))) (heq n x)
      simp only [PropertyP.selfDualForm, selfDualCurvature, curvature_congr h2]
    have h3 := PropertyP.eLpNorm_restrict_union_le (μ := (T.stretch G).volume) hp1 hpt
      (Q.equation (A' n)) {x | W₀.time x ≤ s} {x | s < W₀.time x}
    have h4 : {x | W₀.time x ≤ s} ∪ {x | s < W₀.time x} = univ :=
      eq_univ_of_forall fun x => le_or_gt (W₀.time x) s
    rw [h4, Measure.restrict_univ] at h3
    refine h3.trans (add_le_add ?_ le_rfl)
    set f := {x | W₀.time x ≤ s}.indicator ((P.problem Z).equation (l₀, A n))
    have hf : Function.support f ⊆ D := fun x hx => by_contra fun hxD =>
      hx (indicator_apply_eq_zero.2 fun (h : W.time x - R ≤ s) => hn x hxD (by linarith))
    calc _ = eLpNorm ((P.problem Z).equation (l₀, A n)) p
          ((T.stretch G).volume.restrict {x | W₀.time x ≤ s}) :=
        eLpNorm_congr_ae ((ae_restrict_mem hm).mono h2)
      _ = eLpNorm f p (T.stretch G).volume := (eLpNorm_indicator_eq_eLpNorm_restrict hm).symm
      _ = eLpNorm f p ((T.stretch G).volume.restrict D) :=
        (eLpNorm_restrict_eq_of_support_subset hf).symm
      _ ≤ eLpNorm ((P.problem Z).equation (l₀, A n)) p ((T.stretch G).volume.restrict D) :=
        eLpNorm_indicator_le _
      _ ≤ eLpNorm ((P.problem Z).equation (l₀, A n)) p ((v : ℝ≥0∞) • T.volume.restrict D) :=
        eLpNorm_mono_measure _ ((Measure.restrict_mono subset_rfl hv).trans_eq
          (Measure.restrict_smul _ _ _))
      _ ≤ _ := eLpNorm_smul_measure_le _ _ _ _
  -- their limit
  obtain ⟨B, hB', hBs, hBu, hBi, hBc⟩ := W₀.exists_limit_of_isCalmAt hN hQs hqe hA'
    (hu.mono fun n hn => hn.2) hF' hqt herr
  obtain ⟨B, rfl⟩ : ∃ B', B = G.components B' := ⟨_, (G.components_components_inv B).symm⟩
  obtain ⟨hB', hBe, hBu, -⟩ := P.isSolution_of_components (C := Z) hR hG hQ hB' hBs hBu hBi
  refine ⟨u, B, hB', hBe, hBu, hq,
    fun hδ => W.exists_forall_isNear_of_stretch hR hG (hn _ hδ), ?_⟩
  have h1 := hc _ hBc
  rw [charge_stretch G hB'.1] at h1
  refine h1.congr fun n => ?_
  have h2 : {x | W₀.time x ≤ t n - R} = {x | W.time x ≤ t n} :=
    Set.ext fun x => sub_le_sub_iff_right R
  rw [h2, setIntegral_chargeDensity_stretch G (hA n)
    (measurableSet_le hτ.measurable measurable_const)]

end FurtherProofs.Orbifold
