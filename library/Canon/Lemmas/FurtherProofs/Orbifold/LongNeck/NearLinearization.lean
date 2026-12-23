/-
The linearised problems near glued connections on long necks.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.NearLinearization
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.GluedSolution

/-!
# Linearised problems near glued connections

On orbifolds with longer and longer necks let connections tend to a given one on the left half.
Then the linearised problems at the sums of these connections and of small forms tend to the given
one there.

## Main result

* `FurtherProofs.Orbifold.LongNeck.TendsToHalf.eventually_isLinearizedNear`
-/

open scoped Manifold ContDiff Topology ENNReal NNReal Quaternion
open MeasureTheory Set Filter Manifold
open FurtherProofs.InstantonKnot (ImaginaryForm neckSlope toForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [OrbifoldSpace I' L]
  [I'.Boundaryless] [MeasurableSpace L] [BorelSpace L] [T2Space L] {E'' : Type*}
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I'' R] [I''.Boundaryless] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  {s : L → ℝ} {s' : R → ℝ} {F' : QuaternionBundle T'} {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, OrbifoldSpace I (M i)] [I.Boundaryless]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {Λ Φ Λ' Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ']
  [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] {P : ∀ i, Problem (F i).theory Λ Φ} {π : Λ →L[ℝ] Λ'}
  {ϖ : Φ →L[ℝ] Φ'} {Q' : Family F' Λ'} {c' : Λ' → (L → FormSpace) → Φ'}

omit [I''.Boundaryless] in
/-- **The linearised problems at sums with small forms** tend to the given one on the left half. -/
theorem TendsToHalf.eventually_isLinearizedNear
    (h : ∀ i, (X i).IsHalfProblem (P i) (Q'.problem c') π ϖ) (hr : Tendsto r l atTop)
    (hπ : ∀ l, ‖π l‖ ≤ ‖l‖) (hc' : F'.theory.IsCondition c') {C : ℝ≥0}
    (hC : F'.imaginaryForms.IsEmbedded C) {A : ∀ i, M i → FormSpace} {a : L → FormSpace} {l₀ : Λ}
    (hAa : TendsToHalf l X F' A a) (hA : ∀ i, (F i).theory.IsField (A i))
    (ha : F'.theory.IsField a)
    {S' : Λ' × F'.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T'.volume × Φ'}
    (hS' : (Q'.problem c').IsSliceMap (π l₀, a) S') (hd : ContDiff ℝ 1 S')
    {x : ∀ i, Λ × (F i).imaginaryForms.jets} (hx : Tendsto (fun i => ‖x i‖) l (𝓝 0))
    {z : ∀ i, Λ × (M i → FormSpace)} (hz : ∀ᶠ i in l,
      (F i).theory.IsTranslate (l₀, A i) (x i) (z i) ∧ (F i).theory.IsField (z i).2) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ i in l,
      (X i).IsLinearizedNear (Q'.problem c') (π (z i).1) (z i).2 (fderiv ℝ S' 0) ε := by
  obtain ⟨δ, hδ, h1⟩ := hAa
  have h2 : Tendsto (fun i => ((0 : Λ'), δ i) +
      (X i).toHalf (h i).isIdentification_imaginaryForms π (x i)) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun i => ‖δ i‖ + 2 * ‖x i‖) ?_ ?_
    · filter_upwards [hr.eventually_ge_atTop (8 * neckSlope)] with i hi
      refine norm_add_le_of_le ?_ (norm_toHalf_le hi hπ _)
      rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    · simpa using hδ.norm.add (hx.const_mul 2)
  filter_upwards [h1 1 one_pos, hz, h2.eventually
    (Family.eventually_exists_isLinearization hc' hC hS' ha.1 hd hε)] with
    i ⟨d, hd, _, hdb, hdA⟩ ⟨⟨w, hw, hzw⟩, hzf⟩ h3
  obtain ⟨w', hw', hww', hwb⟩ := (h i).exists_isJet_leftJets hw
  obtain ⟨b₀, hb₀⟩ := ha.2
  obtain ⟨b₁, hb₁⟩ := (hA i).2
  obtain ⟨b₂, hb₂⟩ := hzf.2
  have h4 : (z i).2 = A i + fun p => toForm (w p) := congrArg Prod.snd hzw
  have h5 : π (z i).1 = π l₀ + π (x i).1 := (congrArg (fun z => π z.1) hzw).trans (map_add π _ _)
  have h6 : F'.theory.IsField (a + fun p => toForm (d p + w' p)) := by
    refine ⟨ha.1.add (QuaternionBundle.isConnection_toForm (hd.add hw').isSmooth),
      b₀ + (1 + (b₂ + b₁)), fun p => norm_add_le_of_le (hb₀ p) ?_⟩
    rw [toForm.norm_map]
    refine norm_add_le_of_le (hdb p) ((hwb p).trans ?_)
    have h7 : toForm (w ((X i).left p)) = (z i).2 ((X i).left p) - A i ((X i).left p) := by
      rw [h4]
      exact (add_sub_cancel_left _ _).symm
    rw [← toForm.norm_map, h7]
    exact norm_sub_le_of_le (hb₂ _) (hb₁ _)
  obtain ⟨D, hD, hD'⟩ := h3 (π (z i).1, a + fun p => toForm (d p + w' p)) ⟨_, hd.add hw', by
    rw [h5]
    exact Prod.ext (congrArg (π l₀ + ·) (zero_add _).symm) rfl⟩ h6
  refine ⟨_, D, h6, fun p hp => ?_, hD, hD'⟩
  rw [h4, Pi.add_apply, hdA p hp, Pi.add_apply, map_add, hww' p hp, add_assoc]

end FurtherProofs.Orbifold.LongNeck
