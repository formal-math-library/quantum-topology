/-
Gauge transformations between connections with limits are limits of ones which are constant far out.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CalmEnd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.GaugeCutoff
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.UniqueLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Dimension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends

/-!
# Gauge transformations between connections with limits

Let a gauge transformation with bounded derivatives carry a connection near critical connections of
the slices to one near other such connections.  Then it tends to gauge transformations of the slices
which carry the one limit to the other.  Its actions on the one-forms are limits, in the norm of
operators, of those of gauge transformations which do not depend on the time far out.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_gaugeLimits`: the limits.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isNearOne_mul_eq`: factors near the
  identity, after which the gauge transformation is constant far out.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_norm_conjugateJets_sub_le`: the
  approximation of the actions on one-forms.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- Gauge transformations of the slices are extended to the ends. -/
private theorem exists_gaugeTransform_map_eq (W : F.Ends N ε) {A₀ A₁ : M → FormSpace} {R : ℝ}
    {B B' : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h₀ : ∀ k t y, R < ε k * t → A₀ ((W.endAt k).map (t, y)) = liftForm (B k y))
    (h₁ : ∀ k t y, R < ε k * t → A₁ ((W.endAt k).map (t, y)) = liftForm (B' k y))
    {v : ∀ k, (N k).Slice → ℍ[ℝ]} (hv : ∀ k, v k ∈ (N k).bundle.gaugeGroup)
    (hvB : ∀ k, (N k).bundle.gaugeTransform (v k) (B' k) = B k) :
    ∃ w : M → ℍ[ℝ], ∀ k t y, max R 0 < ε k * t → w ((W.endAt k).map (t, y)) = v k y ∧
      F.IsSmoothAt w ((W.endAt k).map (t, y)) ∧
        F.gaugeTransform w A₁ ((W.endAt k).map (t, y)) = A₀ ((W.endAt k).map (t, y)) := by
  obtain ⟨w, hw⟩ := W.isEndSystem.exists_map_eq_apply fun k p => v k p.2
  refine ⟨w, fun k t y ht => ?_⟩
  obtain ⟨h1, h2⟩ := max_lt_iff.1 ht
  have h4 := ((W.endAt k).mem_source_map (t, y)).2 h2
  have h5 : w ∘ (W.endAt k).map =ᶠ[𝓝 (t, y)] fun q => v k q.2 := by
    filter_upwards [(W.endAt k).map.open_source.mem_nhds h4] with q hq using hw k q hq
  exact ⟨h5.eq_of_nhds, (W.toEnd k).isSmoothAt_of_eventuallyEq h4 (hv k).1 h5,
    ((W.toEnd k).gaugeTransform_map_eq h4 (hv k).1 h5 (h₁ k t y h1)).trans
      ((congrArg (fun b => liftForm (b y)) (hvB k)).trans (h₀ k t y h1).symm)⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M] [J.Boundaryless]

/-- **Gauge transformations between connections with limits** tend to gauge transformations of the
slices. -/
theorem exists_gaugeLimits (W : F.Ends N ε) (hN : ∀ k, (N k).term.IsRegular)
    {B B' : ∀ k, {B // (N k).term.IsCritical B}} {A : M → FormSpace} (hA : A ∈ W.near B)
    {u : M → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup) {K : ℝ≥0} (hK : ∀ x i, ‖F.deriv i u x‖ ≤ K)
    (hA' : F.gaugeTransform u A ∈ W.near B') (k : κ) : ∃ v ∈ (N k).bundle.gaugeGroup,
      (N k).bundle.gaugeTransform v (B k).1 = (B' k).1 ∧
        ∀ δ > 0, ∃ c, ∀ t y, c < ε k * t → ‖u ((W.endAt k).map (t, y)) - v y‖ ≤ δ := by
  have hx : (fun k => (⟦B k⟧ : (N k).CriticalClass)) = fun k => ⟦B' k⟧ := by
    obtain ⟨A₁, R₁, hA₁, hn', hB'⟩ := hA'
    exact eq_of_mem_withLimits (W.near_subset B hA)
      ⟨A₁, R₁, hA₁, ⟨u, hu, hn'⟩, fun k => ⟨B' k, rfl, hB' k⟩⟩
  obtain ⟨A₀, R₀, hA₀, hn, hB⟩ := hA
  obtain ⟨A₁, R₁, hA₁, hn', hB'⟩ := hA'
  obtain ⟨C, hC⟩ := (hN k).exists_hasGap (B' k).2
  exact exists_gaugeLimit hu hK (R := max R₀ R₁)
    (fun t y ht => hB k t y ((le_max_left _ _).trans_lt ht))
    (fun t y ht => hB' k t y ((le_max_right _ _).trans_lt ht))
    ((isNear_gaugeTransform hn.symm hu).trans hn').memLp_four hC (B' k).2.1
      (Quotient.exact (congrFun hx k))

variable [Finite κ]

/-- **Gauge transformations between connections with limits** are constant far out, up to factors
near the identity. -/
theorem exists_isNearOne_mul_eq (W : F.Ends N ε) (hN : ∀ k, (N k).term.IsRegular)
    {B B' : ∀ k, {B // (N k).term.IsCritical B}} {A : M → FormSpace} (hA : A ∈ W.near B)
    (g : F.boundedGaugeGroup) (hg : F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A ∈ W.near B') :
    ∃ s : ∀ k, (N k).bundle.gaugeGroup,
      (∀ k, (B' k).1 = (N k).bundle.gaugeTransform (fun y => ((s k).1 y)⁻¹) (B k).1) ∧
      ∀ η : ℝ≥0, 0 < η → ∃ w : F.boundedGaugeGroup, F.IsNearOne η w.1.1 ∧ ∃ R, ∀ k t y,
        R < ε k * t → w.1.1 ((W.endAt k).map (t, y)) * g.1.1 ((W.endAt k).map (t, y)) =
          (s k).1 y := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, ∀ x i, ‖F.deriv i (fun x => (g.1.1 x)⁻¹) x‖ ≤ K := (g⁻¹).2
  have hu := inv_mem_gaugeGroup g.1.2
  choose v hv hvB hvu using W.exists_gaugeLimits hN hA hu hK hg
  have hv' (k : κ) := inv_mem_gaugeGroup (hv k)
  have hvB' (k : κ) : (N k).bundle.gaugeTransform (fun y => (v k y)⁻¹) (B' k).1 = (B k).1 := by
    rw [← hvB k, ← gaugeTransform_mul (hv k) (hv' k),
      show (v k * fun y => (v k y)⁻¹) = 1 from funext fun y =>
        mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup (hv k) y), gaugeTransform_one]
  obtain ⟨A₀, R₀, hA₀, hn, hB⟩ := hA
  obtain ⟨A₁, R₁, hA₁, hn', hB'⟩ := hg
  obtain ⟨w, hw⟩ := W.exists_gaugeTransform_map_eq (R := max R₀ R₁)
    (fun k t y ht => hB k t y ((le_max_left _ _).trans_lt ht))
    (fun k t y ht => hB' k t y ((le_max_right _ _).trans_lt ht)) hv' hvB'
  have hfar {p : M → Prop} {R : ℝ} (h : ∀ k t y, R < ε k * t → p ((W.endAt k).map (t, y)))
      (x : M) (hx : max R 0 < W.time x) : p x := by
    obtain ⟨k, q, hq, rfl⟩ := W.isEndSystem.exists_map_eq ((le_max_right _ _).trans_lt hx)
    exact h k q.1 q.2 ((le_max_left _ _).trans_lt (hx.trans_eq (W.isEndSystem.apply_map k q hq)))
  refine ⟨fun k => ⟨_, hv' k⟩, fun k => ?_, fun η hη => ?_⟩
  · refine (hvB k).symm.trans (congrArg (fun w => (N k).bundle.gaugeTransform w (B k).1) ?_)
    exact funext fun y => (inv_inv (v k y)).symm
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, ∀ x, ‖A₁ x‖ ≤ a := by
    obtain ⟨a, ha⟩ := IsEndSystem.exists_norm_le_of_isConnection (Φ := W.toEnd) W.isEndSystem hA₁
      (fun k => (B' k).2.1) hB'
    exact ⟨a.toNNReal, fun x => (ha x).trans (Real.le_coe_toNNReal a)⟩
  obtain ⟨z, hz, c, hc⟩ := exists_boundedGaugeGroup_eq (q := w * fun x => (g.1.1 x)⁻¹)
    W.isEndSystem hA₁ ha ((isNear_gaugeTransform hn.symm hu).trans hn')
    (hfar (R := max (max R₀ R₁) 0) fun k t y ht => by
      obtain ⟨h1, h2, h3⟩ := hw k t y ht
      refine ⟨isSmoothAt_mul h2 (hu.1.isSmoothAt _), ?_, ?_⟩
      · rw [Pi.mul_apply, norm_mul, h1, hu.2, mul_one, (hv' k).2]
      · rw [gaugeTransform_mul_apply h2.isDiffAt (hu.1.isDiffAt _)
          (h1 ▸ ne_zero_of_mem_gaugeGroup (hv' k) y)]
        exact PiLp.ext fun i => by rw [gaugeTransform_apply, h3, gaugeTransform_apply])
    (fun δ hδ => by
      choose c hc using fun k => hvu k δ hδ
      obtain ⟨C, hC⟩ := (finite_range c).bddAbove
      refine ⟨_, hfar (R := max C (max (max R₀ R₁) 0)) fun k t y ht => ?_⟩
      obtain ⟨h1, h2⟩ := max_lt_iff.1 ht
      have h3 : v k y ≠ 0 := ne_zero_of_mem_gaugeGroup (hv k) y
      rw [Pi.mul_apply, (hw k t y h2).1, ← inv_mul_cancel₀ h3, ← mul_sub, norm_mul, (hv' k).2,
        one_mul]
      exact hc k t y ((hC (mem_range_self k)).trans_lt h1)) hη
  refine ⟨z, hz, max (max c 0) (max (max R₀ R₁) 0), fun k t y ht => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ : (c < ε k * t ∧ 0 < ε k * t) ∧ max (max R₀ R₁) 0 < ε k * t := by
    simpa only [max_lt_iff] using ht
  have h4 : c < W.time ((W.endAt k).map (t, y)) := h1.trans_eq
    (W.isEndSystem.apply_map k (t, y) (((W.endAt k).mem_source_map (t, y)).2 h2)).symm
  rw [hc _ h4, Pi.mul_apply, (hw k t y h3).1, mul_assoc,
    inv_mul_cancel₀ (ne_zero_of_mem_gaugeGroup g.1.2 _), mul_one]

/-- **The action of gauge transformations between connections with limits** on one-forms is the
limit of those of gauge transformations which do not depend on the time far out. -/
theorem exists_norm_conjugateJets_sub_le [BoundarylessManifold I M] (W : F.Ends N ε)
    (hN : ∀ k, (N k).term.IsRegular)
    {B B' : ∀ k, {B // (N k).term.IsCritical B}} {A : M → FormSpace} (hA : A ∈ W.near B)
    (g : F.boundedGaugeGroup) (hg : F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A ∈ W.near B') :
    ∃ s : ∀ k, (N k).bundle.gaugeGroup,
      (∀ k, (B' k).1 = (N k).bundle.gaugeTransform (fun y => ((s k).1 y)⁻¹) (B k).1) ∧
      ∀ δ > 0, ∃ g' : F.boundedGaugeGroup,
        (∃ R, ∀ k t y, R < ε k * t → g'.1.1 ((W.endAt k).map (t, y)) = (s k).1 y) ∧
        ‖(conjugateJets g' : F.imaginaryForms.jets →L[ℝ] F.imaginaryForms.jets) -
          conjugateJets g‖ ≤ δ ∧
        ∀ f, ‖conjugateLp g'.1 f - conjugateLp g.1 f‖ ≤ δ * ‖f‖ := by
  obtain ⟨s, hs, h⟩ := W.exists_isNearOne_mul_eq hN hA g hg
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  refine ⟨s, hs, fun δ hδ => ?_⟩
  obtain ⟨η, hη, h'⟩ :=
    QuaternionBundle.exists_norm_conjugateJets_sub_le (F.imaginaryForms.isEmbedded hC) g hδ
  obtain ⟨w, hw, hR⟩ := h η hη
  exact ⟨w * g, hR, h' w hw⟩

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
