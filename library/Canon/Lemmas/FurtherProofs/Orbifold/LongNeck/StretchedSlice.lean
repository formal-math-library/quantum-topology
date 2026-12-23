/-
Gauge fixing near glued connections on long necks of orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.GluedMetricBound
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.GluedSlicewise
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.MatchedGlue
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Stretching
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.UniformTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.SlowCutoff

/-!
# Gauge fixing on long necks of orbifolds

Two matched solutions on the halves of orbifolds with longer and longer necks are glued.  Then
approximate solutions near the glued connections are carried by gauge transformations to sums with
small forms in the slices, and the radius does not depend on the length of the neck.

## Main results

* `FurtherProofs.Orbifold.LongNeck.IsStretching.exists_isMetricBound`: the constants.
* `FurtherProofs.Orbifold.LongNeck.IsStretching.exists_eventually_isGaugeEquivalent`: the
  gauge transformations.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm neckSlope toForm)
open FurtherProofs.InstantonKnot.QuaternionBundle (metricRadius metricRadius_pos)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] {E₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*}
  [TopologicalSpace R] [OrbifoldSpace I₂ R] [MeasurableSpace R] [BorelSpace R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, OrbifoldSpace I (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ} {Λ' Λ'' Φ' Φ'' : Type*}
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']
  [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ'']
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Q' : Family F' Λ'} {Q'' : Family F'' Λ''}
  {Q : ∀ i, Family (F i) (Λ' × Λ'')} {c' : Λ' → (L → FormSpace) → Φ'}
  {c'' : Λ'' → (R → FormSpace) → Φ''} {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}
  {z' : Λ' × (L → FormSpace)} {z'' : Λ'' × (R → FormSpace)}

namespace IsStretching

variable (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c)
include h

omit [J.Boundaryless] in
/-- The metrics on long necks are given on both halves. -/
theorem isHalfMetric [l.NeBot] (i : ι) (m : Λ' × Λ'') :
    (X i).IsHalfMetric ((Q i).metric m) (Q'.metric m.1) ∧
      (X i).swap.IsHalfMetric ((Q i).metric m) (Q''.metric m.2) := by
  obtain ⟨h1, h2⟩ := isSlicewise_of_isGluedProblem h.isGluedProblem h.tendsto h.joinsEnds
  exact ⟨⟨(h.isGluedProblem i).left.metric_eq m, h1.metric_eq_one m.1⟩,
    (h.isGluedProblem i).right.metric_eq m, h2.metric_eq_one m.2⟩

omit h

variable [T2Space L] [T2Space R]

/-- Matched connections on the halves are close to each other in the middle of long necks. -/
private theorem eventually_norm_sub_le (hr : Tendsto r l atTop)
    (hX : ∀ i, (X i).JoinsEnds (F i) W' W'') {a : L → FormSpace} {b : R → FormSpace}
    (hab : W'.AreMatched W'' a b) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ y, |(X i).time y| ≤ r i / 2 →
      ‖b ((X i).right.symm y) - a ((X i).left.symm y)‖ ≤ δ := by
  obtain ⟨⟨_, -, h1⟩, _, -, h2⟩ := hab.exists_isNear_glue hr hX
  filter_upwards [h1 (δ / 2) (half_pos hδ), h2 (δ / 2) (half_pos hδ)] with
    i ⟨d, _, _, hd, h3⟩ ⟨d', _, _, hd', h4⟩ y hy
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  obtain ⟨h5, h6⟩ := (X i).apply_left_symm (y := y) (by linarith [(X i).pos])
  obtain ⟨h7, h8⟩ := (X i).swap.apply_left_symm (y := y) (by
    rw [swap_time]
    linarith [(X i).pos])
  rw [swap_time] at h8
  have h9 := h3 _ (h6.trans_lt (by linarith [(X i).pos]))
  have h10 := h4 _ (h8.trans_lt (by linarith [(X i).pos]))
  rw [(X i).left.right_inv h5] at h9
  rw [(X i).swap.left.right_inv h7] at h10
  have h11 : b ((X i).right.symm y) = _ := eq_sub_of_add_eq h10.symm
  rw [h11, eq_sub_of_add_eq h9.symm, sub_sub_sub_cancel_left, ← add_halves δ]
  exact norm_sub_le_of_le ((toForm.norm_map _).trans_le (hd _))
    ((toForm.norm_map _).trans_le (hd' _))

variable [Finite η] [Finite κ] [Finite κ']
include h

variable (hz' : (Q'.problem c').IsSolution z') (hz'' : (Q''.problem c'').IsSolution z'')
  (hab : W'.AreMatched W'' z'.2 z''.2) {C' C'' : ℝ≥0} (hC' : F'.HasGap z'.2 C')
  (hC'' : F''.HasGap z''.2 C'') {m : ι → Λ' × Λ''} (hm : Tendsto m l (𝓝 (z'.1, z''.1)))
include hz' hz'' hab hC' hC'' hm

/-- **The constants near glued solutions** do not depend on the length of the neck. -/
theorem exists_isMetricBound : ∃ C, ∀ᶠ i in l,
    (F i).IsMetricBound ((Q i).metric (m i)) ((X i).glue z'.2 z''.2) C := by
  obtain rfl | _ := l.eq_or_neBot
  · exact ⟨0, eventually_bot⟩
  obtain ⟨D', hD'⟩ := Family.exists_eventually_isMetricBound W' hz' hC'
  obtain ⟨D'', hD''⟩ := Family.exists_eventually_isMetricBound W'' hz'' hC''
  set D := max D' D''
  set δ : ℝ := (1 + 16 * (D : ℝ))⁻¹ with hδ
  have hD : (0 : ℝ) ≤ D := D.2
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h1 : Tendsto (fun i => neckSlope / (r i - 2)) l (𝓝 0) :=
    (tendsto_atTop_add_const_right l (-2) h.tendsto).const_div_atTop neckSlope
  refine ⟨neckBound D, ?_⟩
  filter_upwards [(continuous_fst.tendsto _).comp hm |>.eventually hD',
    (continuous_snd.tendsto _).comp hm |>.eventually hD'',
    eventually_norm_sub_le h.tendsto h.joinsEnds hab hδ0, h1.eventually_le_const hδ0,
    h.tendsto.eventually_gt_atTop (neckSlope + 3)] with i h2 h3 h4 h5 h6
  refine isMetricBound_glue (h.isHalfMetric i (m i)).1 (h.isHalfMetric i (m i)).2
    (h.joinsEnds i).isIdentification_left (h.joinsEnds i).isIdentification_right hz'.isField.1
      hz''.isField.1 (h2.mono (le_max_left _ _)) (h3.mono (le_max_right _ _)) h4 ⟨hδ0.le, hδ1⟩ h6 ?_
  have h7 : 16 * (D : ℝ) * δ ≤ 1 := by
    rw [hδ, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h5 hD]

/-- **Approximate solutions near glued solutions** are equivalent to sums with small forms in the
slices, within a radius which does not depend on the length of the neck. -/
theorem exists_eventually_isGaugeEquivalent {δ : ℝ≥0} (hδ : 0 < δ) : ∃ ρ : ℝ≥0, 0 < ρ ∧
    ∀ᶠ i in l, eLpNorm (((Q i).problem (c i)).equation (m i, (X i).glue z'.2 z''.2)) 2
      (T i).volume ≤ ρ → ∀ B, (F i).IsConnection B →
        eLpNorm (((Q i).problem (c i)).equation (m i, B)) 2 (T i).volume ≤ ρ →
          eLpNorm (B - (X i).glue z'.2 z''.2) 2 (T i).volume ≤ ρ →
            eLpNorm (B - (X i).glue z'.2 z''.2) 4 (T i).volume ≤ ρ →
              ∃ (J : (F i).imaginaryForms.jets) (w : M i → ImaginaryForm 4), ‖J‖ ≤ δ ∧
                (F i).imaginaryForms.IsJet J.1 w ∧
                  (F i).IsGaugeEquivalent B ((X i).glue z'.2 z''.2 + fun x => toForm (w x)) ∧
                    (F i).theory.fixing ((Q i).metric (m i)) ((X i).glue z'.2 z''.2)
                      (fun x => toForm (w x)) = 0 := by
  obtain ⟨C, hC⟩ := h.exists_isMetricBound hz' hz'' hab hC' hC'' hm
  obtain ⟨D, V, hV, hD⟩ := exists_eLpNorm_intertwiningError_le h.tendsto h.joinsEnds
    h.isGluedProblem h.isCylindrical_left h.isCylindrical_right (z'.1, z''.1)
  refine ⟨metricRadius (C + 1) D δ,
    metricRadius_pos (by positivity) hδ, ?_⟩
  filter_upwards [hC, hD, hm.eventually_mem hV] with i h1 h2 h3 h4 B hB h5 h6 h7
  obtain ⟨P, -, hP, -⟩ := (Q i).exists_perturbation (m i)
  obtain ⟨χ, hχ⟩ := (W i).isEndSystem.exists_isSlowCutoff
  refine (h1.mono le_self_add).exists_isGaugeEquivalent (Q := P) (L := D) (Q i).isCompact_core
    (fun x hx => (Q i).metric_eq_one (m i) hx)
      (h2 (m i) h3 P fun A _ => congrFun hP A) hχ (W i).isEndSystem.isExhaustion
        ((X i).isConnection_glue (h.joinsEnds i).isIdentification_left
          (h.joinsEnds i).isIdentification_right hz'.isField.1 hz''.isField.1) hB hδ le_rfl
            (by rw [hP]; exact h4) (by rw [hP]; exact h5) h6 h7

end IsStretching

end FurtherProofs.Orbifold.LongNeck
