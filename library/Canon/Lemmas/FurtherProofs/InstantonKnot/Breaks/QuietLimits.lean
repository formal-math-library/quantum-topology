/-
Approximate solutions which lose nothing on the ends of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.SolutionCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.EndExtension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.QuietCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.UniformClose
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.FarGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothJet
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.RestrictLimit

/-!
# Limits of approximate solutions with given limits at the ends

A family of approximate solutions of the perturbed equation of anti-self-duality with given limits
at the ends is considered along an ultrafilter.  If it loses nothing on the ends, then it converges
to a solution with these limits, up to bubbles.  Without bubbles the transforms converge uniformly.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_limit`: the limit.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)

/-- A connection which is changed on a bounded set has the same limits. -/
private theorem mem_withLimits_of_eq {A A' : M → FormSpace} {u : ∀ k, (N k).CriticalClass}
    (hA : A ∈ W.withLimits u) (hA' : F.IsConnection A') {w : M → ℍ[ℝ]} {t : ℝ}
    (hw : ∀ x, t < W.time x → (F.IsSmoothAt w x ∧ ‖w x‖ = 1) ∧ A' x = F.gaugeTransform w A x) :
    A' ∈ W.withLimits u := by
  obtain ⟨A₀, R, -, ⟨v, hv, hn⟩, hc⟩ := hA
  have h0 (x : M) (hx : t < W.time x) : w x ≠ 0 :=
    norm_ne_zero_iff.1 ((hw x hx).1.2.trans_ne one_ne_zero)
  have h1 (x : M) (hx : t < W.time x) :
      F.gaugeTransform ((fun y => (w y)⁻¹) * v) A' x = F.gaugeTransform v A x :=
    gaugeTransform_inv_mul (hw x hx).1.1 (h0 x hx) (hv.1.isSmoothAt x) (hw x hx).2
  obtain ⟨C, hC⟩ := hn.exists_norm_le
  refine mem_withLimits_of_far W.isEndSystem hA' hc (t := t) (C := C)
    (w := (fun y => (w y)⁻¹) * v) (fun x hx => ⟨⟨isSmoothAt_mul (isSmoothAt_inv (hw x hx).1.1
      (h0 x hx)) (hv.1.isSmoothAt x), ?_⟩, ?_⟩) ((memLp_congr_ae ((ae_restrict_mem (isOpen_lt
        continuous_const W.isEndSystem.contMDiff.continuous).measurableSet).mono fun x hx => ?_)).2
          (hn.memLp_two.restrict _))
  · rw [Pi.mul_apply, norm_mul, norm_inv, (hw x hx).1.2, hv.2 x, inv_one, one_mul]
  · rw [h1 x hx]
    exact hC x
  · simp only [h1 x hx]

variable [Finite κ] [SigmaCompactSpace M] {ι : Type*} {l : Ultrafilter ι} {Q : Perturbation F}
  {𝓠 : Set (Perturbation F)} {𝓑 : Set (M → FormSpace)} {A : ι → M → FormSpace}

/-- Without bubbles the connections converge uniformly. -/
private theorem exists_isClose [Nonempty M] {ε₀ : ℝ}
    (hA : Q.IsApproximateSolution 𝓠 W.time ε₀ l A) (hq : Q.HasQuietTails W.time 𝓑 l A)
    (hF : ∃ Λ r, ∀ᶠ n in l, ∀ x, r < W.time x → ∀ i, ‖F.selfDualCurvature (A n) i x‖ ≤ Λ)
    {B : M → FormSpace} (hB : Q.IsQuietLimit W.time ε₀ l A ∅ B) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ n in l, ∃ g ∈ F.gaugeGroup, T.IsClose ∅ (F.gaugeTransform g (A n)) B δ := by
  have hE := T.finrank_eq
  have h := W.isEndSystem
  obtain ⟨hBc, hB0⟩ := Perturbation.isSolution_iff.1 hB.isSolution
  -- the self-dual curvature is bounded
  obtain ⟨Λ, hΛ⟩ := hA.exists_forall
  obtain ⟨Λ', r, hr⟩ := hF
  replace hΛ (x : M) := hΛ x fun δ hδ => hB.exists_lintegral_le x (notMem_empty x) δ hδ
  have h1 : ∀ᶠ n in l, ∀ x i, ‖F.selfDualCurvature (A n) i x‖ ≤ max Λ Λ' := by
    have h2 : ∀ᶠ n in l, ∀ x ∈ {x | W.time x ≤ r}, ∀ i, ‖F.selfDualCurvature (A n) i x‖ ≤ Λ := by
      refine (h.isCompact_le r).induction_on (p := fun S => ∀ᶠ n in l, ∀ x ∈ S, ∀ i,
        ‖F.selfDualCurvature (A n) i x‖ ≤ Λ) (by simp) (fun S S' hS h => h.mono fun n hn x hx =>
          hn x (hS hx)) (fun S S' h h' => (h.and h').mono fun n hn x hx => hx.elim (hn.1 x)
            (hn.2 x)) fun x _ => ?_
      obtain ⟨V, hV, hn, -⟩ := hΛ x
      exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, hn⟩
    filter_upwards [h2, hr] with n hn hn' x i
    exact (le_or_gt (W.time x) r).elim (fun hx => (hn x hx i).trans (le_max_left _ _))
      fun hx => (hn' x hx i).trans (le_max_right _ _)
  -- the error tends to zero
  have h2 : Tendsto (fun n => eLpNorm (Q.equation (A n)) 2 T.volume) l (𝓝 0) := by
    obtain ⟨t, ht⟩ := hq.exists_tendsto
    have h3 := (PropertyP.tendsto_eLpNorm_restrict one_le_two ENNReal.ofNat_ne_top
      (h.isCompact_le t) fun x _ => (hΛ x).imp fun V hV => ⟨hV.1, hV.2.2 2 (by simp)⟩).add
        (ht 2 (by simp))
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
      fun n => ?_
    have h4 := PropertyP.eLpNorm_restrict_union_le (μ := T.volume) one_le_two ENNReal.ofNat_ne_top
      (Q.equation (A n)) {x | W.time x ≤ t} {x | t < W.time x}
    have h5 : {x | W.time x ≤ t} ∪ {x | t < W.time x} = univ :=
      eq_univ_of_forall fun x => le_or_gt (W.time x) t
    rwa [h5, Measure.restrict_univ] at h4
  -- the constants of the estimates at the limit
  obtain ⟨S, hS⟩ := h.exists_isSobolevPiece_univ
  obtain ⟨C, hC⟩ := h.exists_isCurvatureBound fun k => (W.toEnd k).isSliceBundle_imaginaryForms
  obtain ⟨L, hL⟩ := Q.exists_norm_selfDualCurvature_le hBc h.isCompact_le (R := 0)
    fun x _ => congrFun hB0 x
  obtain ⟨D, hD⟩ := hB.exists_norm_le
  obtain ⟨G, hG⟩ := hB.exists_hasGap
  obtain ⟨K, hK⟩ := Q.exists_isSliceBound hC (F.imaginaryForms.isEmbedded hS) D L G
  obtain ⟨χ, hχ⟩ := h.exists_isSlowCutoff
  obtain ⟨η, hη, hc⟩ := Q.exists_forall_isClose hE hχ h (fun k => (W.toEnd k).isIdentification) K
    (max Λ Λ') hδ
  obtain ⟨K', -, hn⟩ := hB.exists_isClose (ENNReal.coe_pos.2 hη)
  filter_upwards [hn, h1, ENNReal.tendsto_nhds_zero.1 h2 η (ENNReal.coe_pos.2 hη)]
    with n ⟨g, hg, hgB⟩ hn hn'
  have hAn := hA.isConnection n
  obtain ⟨v, hv, hvB⟩ := hc _ B (hAn.gaugeTransform hg) hBc (hK B hD hL hG)
    ((eLpNorm_congr_norm_ae (ae_of_all _ (Q.norm_equation_gaugeTransform hAn hg))).trans_le hn')
    (by simp [hB0]) hgB.eLpNorm_le fun x i => by
      rw [selfDualCurvature_gaugeTransform (hAn.1.isDiffAt x) (hg.1.isSmoothAt x)
        (ne_zero_of_mem_gaugeGroup hg x)]
      simpa [hg.2 x] using hn x i
  exact ⟨g * v, mul_mem hg hv, by rwa [gaugeTransform_mul hg hv]⟩

/-- **Approximate solutions which lose nothing on the ends** have a limit, up to bubbles. -/
theorem exists_limit [∀ k, ConnectedSpace (N k).Slice]
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) {R : ℝ} (hQR : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun R)
    (hQ : Q.HasQuietEnds 𝓠 W.time 𝓑) {u : ∀ k, (N k).CriticalClass}
    (hu : ∀ᶠ n in l, A n ∈ W.withLimits u)
    (hA : ∀ ε > 0, Q.IsApproximateSolution 𝓠 W.time ε l A) (hq : Q.HasQuietTails W.time 𝓑 l A)
    (hF : ∃ Λ r, ∀ᶠ n in l, ∀ x, r < W.time x → ∀ i, ‖F.selfDualCurvature (A n) i x‖ ≤ Λ) :
    ∃ (B : M → FormSpace) (m : ℕ), F.theory.IsField B ∧ F.IsSolution Q.toFun B ∧
      B ∈ W.withLimits u ∧ Integrable (F.chargeDensity B) T.volume ∧
      Tendsto (fun n => F.charge (A n)) l (𝓝 (F.charge B + m)) ∧
      (m = 0 → ∀ δ > 0, ∀ᶠ n in l, ∃ g ∈ F.gaugeGroup,
        T.IsClose ∅ (F.gaugeTransform g (A n)) B δ) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · obtain ⟨n, hn⟩ := hu.exists
    have h1 (n' : ι) : A n' = A n := Subsingleton.elim _ _
    have hAn := (hA 1 one_pos).isConnection n
    refine ⟨A n, 0, ⟨hAn, 0, isEmptyElim⟩, ⟨hAn, fun _ => isEmptyElim⟩, hn, ?_,
      by simp [h1], fun _ δ _ => .of_forall fun n' => ⟨1, one_mem _, ?_⟩⟩
    · rw [Subsingleton.elim (F.chargeDensity (A n)) 0]
      exact integrable_zero _ _ _
    · rw [gaugeTransform_one, h1 n']
      exact .refl _ _ _
  have hE := T.finrank_eq
  have h := W.isEndSystem
  obtain ⟨ε₁, hε₁, hc⟩ := exists_isConcentration F W.time
  have hε₀ : 0 < min ε₁ (1 / 5) := lt_min hε₁ (by norm_num)
  replace hA := hA _ hε₀
  obtain ⟨S, hS⟩ := hc _ ⟨hε₀, min_le_left _ _⟩ hA
  obtain ⟨C, hC⟩ := h.exists_isCurvatureBound fun k => (W.toEnd k).isSliceBundle_imaginaryForms
  obtain ⟨B, hB⟩ := hQ.exists_isQuietLimit h hE hC hA hq hS fun x _ =>
    h.hasOuterExtension hW (fun k => (W.toEnd k).isIdentification) x
  have hBc := hB.isSolution.isConnection
  -- the limit has the limits `u` at the ends
  have hBu : B ∈ W.withLimits u := by
    obtain ⟨b, hb⟩ := (hS.finite.image W.time).bddAbove
    obtain ⟨K, Z, -, -, hZ, hn⟩ := hB.exists_isCutNear 1 one_pos {x | W.time x < b + 1}
      ((isOpen_lt h.contMDiff.continuous continuous_const).mem_nhdsSet.2 fun x hx =>
        (hb (mem_image_of_mem _ hx)).trans_lt (lt_add_one b))
    obtain ⟨n, ⟨A', hA'⟩, hAn⟩ := (hn.and hu).exists
    obtain ⟨w, hw⟩ := hA'.exists_gauge
    obtain ⟨A₀, R', hA₀, hn, hc⟩ := W.mem_withLimits_of_eq hAn hA'.isConnection (w := w)
      (t := b + 1) fun x hx => hw x fun hxZ => (hZ hxZ).not_gt hx
    exact ⟨A₀, R', hA₀, (hA'.inClass hBc ENNReal.one_ne_top).symm.trans hn, hc⟩
  have hBs (k : κ) : ∃ R, (W.toEnd k).IsSolutionAfter B R :=
    ⟨R, (hQR k).isSolutionAfter hB.isSolution⟩
  have hBi := integrable_chargeDensity hN hBc hBu hBs
  obtain ⟨m, hm, hmn⟩ := hB.exists_charge_eq h hE hA hε₀ (min_le_right _ _)
    (hasBoundedEnergy hBc hBu hBs) hBi
  refine ⟨B, m, ⟨hBc, hB.exists_norm_le⟩, hB.isSolution, hBu, hBi,
    tendsto_nhds_of_eventually_eq ?_, fun hm0 δ hδ => ?_⟩
  · filter_upwards [hmn, hu, hq.exists_eq] with n hn hu ⟨R', hR'⟩
    refine hn (integrable_chargeDensity hN (hA.isConnection n) hu fun k => ⟨max (max R R') 0,
      fun t y ht i => ?_⟩)
    obtain ⟨⟨h1, h2⟩, h3⟩ := (max_lt_iff.1 ht).imp_left max_lt_iff.1
    have h4 := hR' ((W.toEnd k).toEnd.map (t, y))
      (h2.trans_eq (h.apply_map k (t, y) (((W.toEnd k).toEnd.mem_source_map (t, y)).2 h3)).symm)
    rw [Perturbation.equation, Pi.add_apply, hQR k _ (hA.isConnection n) t y h1] at h4
    exact congrArg (fun a : FormSpace => a i.succ) h4
  · obtain rfl := hm.1 hm0
    exact W.exists_isClose hA hq hF hB hδ

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
