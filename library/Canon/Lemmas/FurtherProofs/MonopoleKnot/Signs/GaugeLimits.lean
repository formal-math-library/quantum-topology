/-
Limits of gauge transformations between fields which tend to monopoles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.CircleLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Convergence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.LimitTransforms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.BoundedSolutions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.SmallTransforms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Limits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Ends

/-!
# Limits of gauge transformations

If a gauge transformation carries a field which tends to monopoles at the ends of a four-manifold to
another such field, it tends to gauge transformations of the slices between these monopoles.  So its
action on pairs is a limit of the actions of gauge transformations which do not depend on the time
far out.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_norm_turnJets_sub_le`
-/

open scoped Manifold ContDiff Topology ENNReal NNReal Quaternion
open Set Filter Manifold MeasureTheory MonopoleFloer WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4}

private theorem turn_turn_inv (g : boundedGaugeGroup T) (u : M → PairSpace) :
    turn g (turn g⁻¹ u) = u := by
  funext x
  rw [turn_apply, turn_apply, map_sub, gaugeForm_coe_inv]
  have h1 : turnPair (g.1 x) (turnPair (g⁻¹.1 x) (u x)) = u x := turnPair_turnPair_inv (g.1 x) (u x)
  rw [h1]
  refine ofLp_injective 2 (Prod.ext ?_ ?_)
  · exact (congrArg (· - gaugeForm T _ x) (sub_neg_eq_add _ _)).trans (add_sub_cancel_right _ _)
  · refine (congrArg (· - (0 : ℍ[ℝ])) (congrArg ((u x).snd - ·) (map_zero _))).trans ?_
    exact (sub_zero _).trans (sub_zero _)

private theorem turn_sub_turn (g : boundedGaugeGroup T) (u w : M → PairSpace) (x : M) :
    turn g u x - turn g w x = turnPair (g.1 x) (u x - w x) := by
  rw [turn_apply, turn_apply, sub_sub_sub_cancel_right, map_sub]

/-- The difference of two gauge transformations in terms of the transforms. -/
private theorem norm_le_of_gauge (g : boundedGaugeGroup T) {σ : M → ℂ} {x : M}
    (hσ : MDifferentiableAt I 𝓘(ℝ, ℂ) σ x) (h0 : σ x ≠ 0) (v v₀ : M → PairSpace) :
    ‖gaugeForm T (fun y => (g⁻¹.1 y : ℂ) * σ y) x‖ ≤
        ‖v x - v₀ x‖ + ‖turn g v x - gauge T σ v₀ x‖ ∧
      ‖(v₀ x).snd‖ * ‖(g⁻¹.1 x : ℂ) * σ x - 1‖ ≤
        ‖v x - v₀ x‖ + ‖turn g v x - gauge T σ v₀ x‖ := by
  constructor
  · rw [gaugeForm_mul (g⁻¹.2.1.mdifferentiableAt (by simp)) hσ (g⁻¹.1 x).coe_ne_zero h0,
      gaugeForm_coe_inv]
    have h1 : -gaugeForm T (fun y => (g.1 y : ℂ)) x + gaugeForm T σ x =
        (turn g v x - gauge T σ v₀ x).fst - (v x - v₀ x).fst := by
      show _ = (v x).fst - gaugeForm T (fun y => (g.1 y : ℂ)) x - ((v₀ x).fst - gaugeForm T σ x) -
        ((v x).fst - (v₀ x).fst)
      abel
    rw [h1, add_comm]
    exact norm_sub_le_of_le (WithLp.norm_fst_le _ _) (WithLp.norm_fst_le _ _)
  · have h1 : (turn g v x - gauge T σ v₀ x).snd = phase (g.1 x) (v x - v₀ x).snd +
        phase (g.1 x - σ x) (v₀ x).snd := by
      show phase (g.1 x) (v x).snd - phase (σ x) (v₀ x).snd =
        phase (g.1 x) ((v x).snd - (v₀ x).snd) + _
      rw [map_sub, map_sub, LinearMap.sub_apply]
      abel
    have h2 : ‖(g⁻¹.1 x : ℂ) * σ x - 1‖ = ‖(g.1 x : ℂ) - σ x‖ := by
      have h3 : (g⁻¹.1 x : ℂ) * σ x - 1 = (g⁻¹.1 x : ℂ) * (σ x - g.1 x) := by
        have h4 : (g⁻¹.1 x : ℂ) * g.1 x = 1 := by
          have h5 : g⁻¹.1 x * g.1 x = 1 := inv_mul_cancel (g.1 x)
          rw [← Circle.coe_mul, h5, Circle.coe_one]
        rw [mul_sub, h4]
      rw [h3, norm_mul, Circle.norm_coe, one_mul, norm_sub_rev]
    rw [h2, ← norm_phase, eq_sub_of_add_eq' h1.symm, add_comm]
    refine norm_sub_le_of_le (WithLp.norm_snd_le _ _) ?_
    rw [norm_phase, Circle.norm_coe, mul_one]
    exact WithLp.norm_snd_le _ _

namespace SpincBundle

variable [FiniteDimensional ℝ E] {S : SpincBundle T} {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ}
  {W : S.Ends N ε} {B B' : ∀ k, (N k).Monopole} {v : M → PairSpace}

/-- Transforms of fields which are constant far out. -/
private theorem Ends.gauge_map_eq {v₀ v₁ : M → PairSpace} {R : ℝ} (k : κ)
    (hB : ∀ t, R < ε k * t → (W.toEnd k).time v₀ t = 0 ∧ (W.toEnd k).slice v₀ t = (B k).1)
    (hB₁ : ∀ t, R < ε k * t → (W.toEnd k).time v₁ t = 0 ∧ (W.toEnd k).slice v₁ t = (B' k).1)
    {σ : M → ℂ} (hσ : ContMDiff I 𝓘(ℝ, ℂ) ∞ σ) {s : (N k).Slice → ℂ}
    (hs : gaugeField (N k).isLocalFrameOn (N k).field s (B k).1 = (B' k).1)
    (hσs : ∀ t y, 1 ≤ ε k * t → σ (W.map k (t, y)) = s y) {t : ℝ} (ht : R < ε k * t)
    (ht1 : 1 < ε k * t) (y : (N k).Slice) :
    gauge T σ v₀ (W.map k (t, y)) = v₁ (W.map k (t, y)) := by
  have hmem : t ∈ (W.toEnd k).times := one_pos.trans ht1
  have h1 : (W.toEnd k).time (gauge T σ v₀) t y = 0 := by
    have h2 : (fun q => σ (W.map k (q, y))) =ᶠ[𝓝 t] fun _ => s y := by
      filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds
        ht1] with q hq using hσs q y (le_of_lt hq)
    refine ((W.toEnd k).toNeck.time_gauge hσ hmem y).trans ?_
    have h3 : deriv (fun q => σ ((W.toEnd k).map (q, y))) t = 0 :=
      h2.deriv_eq.trans (deriv_const _ _)
    rw [(hB t ht).1, h3, mul_zero, Complex.zero_im]
    exact sub_zero _
  have h2 : (W.toEnd k).slice (gauge T σ v₀) t = (B' k).1 := by
    refine (Neck.slice_gauge hσ hmem).trans ?_
    rw [(hB t ht).2, ← hs]
    exact congrArg (gaugeField _ _ · _) (funext fun y => hσs t y ht1.le)
  refine ((W.toEnd k).toPath_time_slice _ (t, y)).symm.trans
    (Eq.trans ?_ ((W.toEnd k).toPath_time_slice _ (t, y)))
  simp only [toPath, h1, h2, (hB₁ t ht).1, (hB₁ t ht).2]
  rfl

/-- Gauge transformations of the slices as a function on the four-manifold. -/
private theorem Ends.exists_contMDiff_eq (W : S.Ends N ε) {s : ∀ k, (N k).Slice → ℂ}
    (hs : ∀ k, s k ∈ gaugeGroup (N k).Slice) : ∃ σ : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ σ ∧
      ∀ k t y, 1 ≤ ε k * t → σ (W.map k (t, y)) = s k y := by
  obtain ⟨ξ, hξ, hξs⟩ := SpincBundle.exists_contMDiff_eq (Φ := W.toEnd) W.isEndSystem
    (f := fun k y => (s k y).re) fun k => Complex.reCLM.contDiff.comp_contMDiff (hs k).1
  obtain ⟨ζ, hζ, hζs⟩ := SpincBundle.exists_contMDiff_eq (Φ := W.toEnd) W.isEndSystem
    (f := fun k y => (s k y).im) fun k => Complex.imCLM.contDiff.comp_contMDiff (hs k).1
  refine ⟨fun x => ξ x + ζ x * Complex.I, ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).comp_contMDiff
      (hξ.prodMk_space hζ), fun k t y ht => ?_⟩
  have h2 : ξ (W.map k (t, y)) = (s k y).re := hξs k t y ht
  have h3 : ζ (W.map k (t, y)) = (s k y).im := hζs k t y ht
  show (ξ (W.map k (t, y)) : ℂ) + ζ (W.map k (t, y)) * Complex.I = _
  rw [h2, h3, Complex.re_add_im]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The limits of fields which are gauge equivalent are gauge equivalent. -/
private theorem Ends.exists_gaugeField_eq (hv : S.pairs.IsSmooth v) (hvB : v ∈ W.near B)
    (g : boundedGaugeGroup T) (hg : turn g v ∈ W.near B') (k : κ) :
    ∃ s ∈ gaugeGroup (N k).Slice,
      gaugeField (N k).isLocalFrameOn (N k).field s (B k).1 = (B' k).1 := by
  obtain ⟨v₀, R, hv₀, h, hB⟩ := hvB
  obtain ⟨v₁, R₁, hv₁, h₁, hB₁⟩ := hg
  have hu : S.pairs.IsSmooth (turn g⁻¹ v₁) :=
    isSmooth_gauge hv₁ g⁻¹.2.1 fun x => (g⁻¹.1 x).norm_coe
  have h2 : MemLp (fun x => v x - turn g⁻¹ v₁ x) 2 T.volume := by
    refine h₁.memLp_two.of_le (hv.sub hu).stronglyMeasurable.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [← norm_turnPair_apply (g.1 x), ← turn_sub_turn, turn_turn_inv]
  refine (W.toEnd k).exists_gaugeField_eq hu hv₀ (by
    simpa [Pi.sub_def] using h2.sub h.memLp_two) (B k).2.smooth (B' k).2.smooth one_pos
      (End.isAsymptotic_of_eq (hB k) 1) one_pos g.2.1 (fun x => (g.1 x).norm_coe) (r := R₁) ?_
  exact (congrArg (fun w => (W.toEnd k).IsAsymptotic w (B' k).1 R₁ 1) (turn_turn_inv g v₁)).mpr
    (End.isAsymptotic_of_eq (hB₁ k) 1)

/-- The quotient of a gauge transformation and its limits tends to one. -/
private theorem Ends.exists_transition (hvB : v ∈ W.near B) (g : boundedGaugeGroup T)
    (hg : turn g v ∈ W.near B') {s : ∀ k, (N k).Slice → ℂ} (hs : ∀ k, s k ∈ gaugeGroup (N k).Slice)
    (hsB : ∀ k, gaugeField (N k).isLocalFrameOn (N k).field (s k) (B k).1 = (B' k).1) {σ : M → ℂ}
    (hσ : ContMDiff I 𝓘(ℝ, ℂ) ∞ σ)
    (hσs : ∀ k t y, 1 ≤ ε k * t → σ (W.map k (t, y)) = s k y) :
    ∃ (R C : ℝ) (p : M → ℝ), 0 ≤ R ∧ MemLp p 2 T.volume ∧ MemLp p 4 T.volume ∧ (∀ x, p x ≤ C) ∧
      (∀ x, R < W.time x → ‖σ x‖ = 1 ∧ ‖gaugeForm T (fun y => (g⁻¹.1 y : ℂ) * σ y) x‖ ≤ p x) ∧
      ∀ k t y, R < ε k * t → ‖(B k).1.2 y‖ * ‖(g⁻¹.1 (W.map k (t, y)) : ℂ) *
        σ (W.map k (t, y)) - 1‖ ≤ p (W.map k (t, y)) := by
  obtain ⟨v₀, R, hv₀, h, hB⟩ := hvB
  obtain ⟨v₁, R₁, hv₁, h₁, hB₁⟩ := hg
  obtain ⟨C, hC⟩ := h.exists_norm_le
  obtain ⟨C₁, hC₁⟩ := h₁.exists_norm_le
  have hmap (k : κ) (t : ℝ) (y : (N k).Slice) (ht : max 1 (max R R₁) < ε k * t) :
      ‖σ (W.map k (t, y))‖ = 1 ∧ gauge T σ v₀ (W.map k (t, y)) = v₁ (W.map k (t, y)) := by
    obtain ⟨ht1, ht⟩ := max_lt_iff.1 ht
    rw [hσs k t y ht1.le]
    exact ⟨(hs k).2 y, Ends.gauge_map_eq k (R := max R R₁) (fun t ht => hB k t (max_lt_iff.1 ht).1)
      (fun t ht => hB₁ k t (max_lt_iff.1 ht).2) hσ (hsB k) (hσs k) ht ht1 y⟩
  have hle (x : M) (hx : ‖σ x‖ = 1 ∧ gauge T σ v₀ x = v₁ x) := hx.2 ▸ norm_le_of_gauge g
    (hσ.mdifferentiableAt (x := x) (by simp)) (norm_ne_zero_iff.1 (hx.1.trans_ne one_ne_zero)) v v₀
  have hR : 0 ≤ max 1 (max R R₁) := zero_le_one.trans (le_max_left _ _)
  refine ⟨max 1 (max R R₁), C + C₁, fun x => ‖v x - v₀ x‖ + ‖turn g v x - v₁ x‖, hR,
    h.memLp_two.norm.add h₁.memLp_two.norm, h.memLp_four.norm.add h₁.memLp_four.norm,
    fun x => add_le_add (hC x) (hC₁ x), fun x hx => ?_, fun k t y ht => ?_⟩
  · obtain ⟨k, ⟨t, y⟩, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hR.trans_lt hx)
    have h2 := hmap k t y (hx.trans_eq (W.isEndSystem.apply_map k _ hp))
    exact ⟨h2.1, (hle _ h2).1⟩
  · have h2 : ‖(v₀ (W.map k (t, y))).snd‖ = ‖(B k).1.2 y‖ := by
      refine (congrArg (fun p : PairSpace => ‖p.snd‖)
        ((W.toEnd k).toPath_time_slice v₀ (t, y)).symm).trans ((norm_toSpinor (N k).isLocalFrameOn
          (N k).contMDiff_field (N k).field_ne_zero).trans ?_)
      rw [← (hB k t (max_lt_iff.1 (max_lt_iff.1 ht).2).1).2]
    exact h2 ▸ (hle _ (hmap k t y ht)).2

variable [Finite κ]

/-- A gauge transformation between two fields which tend to monopoles is near gauge transformations
which are equal to those of the slices far out. -/
private theorem Ends.exists_boundedGaugeGroup_mul (hv : S.pairs.IsSmooth v) (hvB : v ∈ W.near B)
    (g : boundedGaugeGroup T) (hg : turn g v ∈ W.near B') :
    ∃ s : ∀ k, gaugeGroup (N k).Slice,
      (∀ k, (B' k).1 = gaugeField (N k).isLocalFrameOn (N k).field (s k).1 (B k).1) ∧
      ∀ δ : ℝ≥0, 0 < δ → ∃ h : boundedGaugeGroup T,
        (∃ R, ∀ k t y, R < ε k * t → ((g * h).1 (W.map k (t, y)) : ℂ) = (s k).1 y) ∧
        (∀ x, ‖(h.1 x : ℂ) - 1‖ ≤ δ) ∧
          eLpNorm (gaugeForm T fun x => (h.1 x : ℂ)) 4 T.volume ≤ δ := by
  choose s hs hsB using Ends.exists_gaugeField_eq hv hvB g hg
  obtain ⟨σ, hσ, hσs⟩ := W.exists_contMDiff_eq hs
  obtain ⟨R, C, p, hR, hp2, hp4, hC, h1, h2⟩ := Ends.exists_transition hvB g hg hs hsB hσ hσs
  have hq : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => (g⁻¹.1 y : ℂ) * σ y :=
    contDiff_mul.comp_contMDiff (g⁻¹.2.1.prodMk_space hσ)
  have hq1 (x : M) (hx : R < W.time x) : ‖(g⁻¹.1 x : ℂ) * σ x‖ = 1 := by
    rw [norm_mul, Circle.norm_coe, one_mul, (h1 x hx).1]
  obtain ⟨h3, h4⟩ := tendsto_sub_one_of_potential W.isEndSystem
    (ℓ := fun k (y : (N k).Slice) => ‖(B k).1.2 y‖) (fun k => (B k).2.smooth.2.continuous.norm)
    (fun k U hU hU' => by
      obtain ⟨y, hy⟩ := Function.ne_iff.1 (B k).2.spinor_ne_zero
      exact ⟨y, hU.eq_univ hU' ▸ mem_univ y, norm_ne_zero_iff.2 hy⟩) hq hR hq1 hp2 hC
    (fun x hx => (h1 x hx).2) fun k t y ht => (congrArg (· * _) (abs_norm _)).trans_le (h2 k t y ht)
  refine ⟨fun k => ⟨s k, hs k⟩, fun k => (hsB k).symm, fun δ hδ => ?_⟩
  obtain ⟨h, ⟨r, hr⟩, h5, h6⟩ := exists_boundedGaugeGroup_eq W.isEndSystem hq hq1 h3 h4 hp4 hC
    (fun x hx => (h1 x hx).2) hδ
  refine ⟨h, ⟨max 1 r, fun k t y ht => ?_⟩, h5, h6⟩
  obtain ⟨ht1, htr⟩ := max_lt_iff.1 ht
  have h8 := hr (W.map k (t, y)) (htr.trans_eq (W.isEndSystem.apply_map k (t, y)
    ((W.mem_source_map k (t, y)).2 (one_pos.trans ht1))).symm)
  have h9 : (g.1 (W.map k (t, y)) : ℂ) * g⁻¹.1 (W.map k (t, y)) = 1 := by
    have h9 : g.1 (W.map k (t, y)) * g⁻¹.1 (W.map k (t, y)) = 1 := mul_inv_cancel _
    rw [← Circle.coe_mul, h9, Circle.coe_one]
  refine (Circle.coe_mul (g.1 (W.map k (t, y))) (h.1 (W.map k (t, y)))).trans ?_
  rw [h8, ← mul_assoc, h9, one_mul, hσs k t y ht1.le]

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **Limits of gauge transformations.**  A gauge transformation between two fields which tend to
monopoles tends to gauge transformations of the slices: its action is a limit of the actions of
gauge transformations which are equal to these far out. -/
theorem Ends.exists_norm_turnJets_sub_le (hv : S.pairs.IsSmooth v) (hvB : v ∈ W.near B)
    (g : boundedGaugeGroup T) (hg : turn g v ∈ W.near B') :
    ∃ s : ∀ k, gaugeGroup (N k).Slice,
      (∀ k, (B' k).1 = gaugeField (N k).isLocalFrameOn (N k).field (s k).1 (B k).1) ∧
      ∀ δ > 0, ∃ g' : boundedGaugeGroup T,
        (∃ R, ∀ k t y, R < ε k * t → (g'.1 (W.map k (t, y)) : ℂ) = (s k).1 y) ∧
        ‖(turnJets S g' : S.pairs.jets →L[ℝ] S.pairs.jets) - turnJets S g‖ ≤ δ ∧
        ∀ f, ‖turnLp g' f - turnLp g f‖ ≤ δ * ‖f‖ := by
  obtain ⟨s, hs, h1⟩ := Ends.exists_boundedGaugeGroup_mul hv hvB g hg
  obtain ⟨D, hD⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  refine ⟨s, hs, fun δ hδ => ?_⟩
  obtain ⟨η, hη, h2⟩ := exists_norm_turnJets_mul_sub_le (S.pairs.isEmbedded hD) g hδ
  obtain ⟨h, hR, h3, h4⟩ := h1 η hη
  exact ⟨g * h, hR, h2 h h3 h4⟩

end SpincBundle

end FurtherProofs.MonopoleKnot
