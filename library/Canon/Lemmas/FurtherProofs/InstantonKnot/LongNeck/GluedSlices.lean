/-
Solutions close to glued solutions on long necks lie in their slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SmallZeros

/-!
# Slices of glued solutions

On longer and longer necks let solutions tend to glued ones, up to gauge equivalence.  Then they are
equivalent to sums of the glued ones and of small forms in the slice.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_slice`
-/

open scoped Manifold ContDiff Topology NNReal
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L]
  [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R]
  [SigmaCompactSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Finite η] [Finite κ] [Finite κ']
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ']
  [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ''] [NormedAddCommGroup Φ']
  [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ'']
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Q' : Family F' Λ'} {Q'' : Family F'' Λ''}
  {Q : ∀ i, Family (F i) (Λ' × Λ'')} {c' : Λ' → (L → FormSpace) → Φ'}
  {c'' : Λ'' → (R → FormSpace) → Φ''} {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}
  {z' : Λ' × (L → FormSpace)} {z'' : Λ'' × (R → FormSpace)}
  (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c)
  (hz' : (Q'.problem c').IsSolution z') (hz'' : (Q''.problem c'').IsSolution z'')
  (hab : W'.AreMatched W'' z'.2 z''.2) (hC' : ∃ C, F'.HasGap z'.2 C)
  (hC'' : ∃ C, F''.HasGap z''.2 C)
include h hz' hz'' hab hC' hC''

set_option linter.unusedSectionVars false in
/-- **Small zeros** of the equation with gauge fixing are solutions, within a distance which does
not depend on the length of the neck. -/
private theorem IsStretching.exists_eventually_isSolution
    {S : ∀ i, (Λ' × Λ'') × (F i).imaginaryForms.jets →
      Lp (ImaginaryForm 4) 2 (T i).volume × (Φ' × Φ'')}
    (hS : ∀ᶠ i in l,
      ((Q i).problem (c i)).IsSliceMap ((z'.1, z''.1), (X i).glue z'.2 z''.2) (S i)) :
    ∃ ρ > 0, ∀ᶠ i in l, ∀ x, ‖x‖ ≤ ρ → S i x = 0 → ∃ w, (F i).imaginaryForms.IsJet x.2.1 w ∧
      ((Q i).problem (c i)).IsSolution ((z'.1, z''.1) + x.1,
        (X i).glue z'.2 z''.2 + fun p => toForm (w p)) ∧
        (F i).theory.fixing ((Q i).metric (z'.1, z''.1)) ((X i).glue z'.2 z''.2)
          (fun p => toForm (w p)) = 0 :=
  exists_eventually_forall fun _ hl' hx h0 => (h.comp hl').eventually_exists_isSolution hz' hz'' hab
    hC' hC'' hx (S := fun y => S y.1) (hl'.eventually hS) h0

set_option linter.unusedSectionVars false in
/-- **Solutions which tend to glued solutions** are equivalent to sums of these and of small forms
in the slice. -/
theorem IsStretching.exists_slice {z : ∀ i, (Λ' × Λ'') × (M i → FormSpace)}
    (hz : ∀ᶠ i in l, ((Q i).problem (c i)).IsSolution (z i))
    (hl : Tendsto (fun i => (z i).1) l (𝓝 (z'.1, z''.1)))
    (hA : ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ i in l, ∃ u ∈ (F i).gaugeGroup,
      (T i).IsClose univ ((F i).gaugeTransform u (z i).2) ((X i).glue z'.2 z''.2) δ) :
    ∃ (x : ∀ i, (F i).imaginaryForms.jets) (w : ∀ i, M i → ImaginaryForm 4),
      (∀ i, (F i).imaginaryForms.IsJet (x i).1 (w i)) ∧ Tendsto (fun i => ‖x i‖) l (𝓝 0) ∧
        ∀ᶠ i in l,
          (F i).IsGaugeEquivalent (z i).2 ((X i).glue z'.2 z''.2 + fun p => toForm (w i p)) ∧
            ((Q i).problem (c i)).IsSolution
              ((z i).1, (X i).glue z'.2 z''.2 + fun p => toForm (w i p)) ∧
              (F i).theory.fixing ((Q i).metric (z'.1, z''.1)) ((X i).glue z'.2 z''.2)
                (fun p => toForm (w i p)) = 0 := by
  obtain ⟨S, hS⟩ := h.exists_isSliceMap hz' hz'' hab
  replace hS := hS.mono fun i hi => hi.2
  obtain ⟨C', hC'⟩ := hC'
  obtain ⟨C'', hC''⟩ := hC''
  obtain ⟨ρ₁, hρ₁, h1⟩ := h.exists_eventually_isSolution hz' hz'' hab ⟨C', hC'⟩ ⟨C'', hC''⟩ hS
  obtain ⟨ρ₂, hρ₂, h2⟩ :=
    h.exists_eventually_eq_of_isGaugeEquivalent hz' hz'' hab ⟨C', hC'⟩ ⟨C'', hC''⟩
  have h3 {δ : ℝ≥0} (hδ : 0 < δ) (hδ₁ : δ ≤ ρ₁) : ∀ᶠ i in l,
      ∃ q : {q : (F i).imaginaryForms.jets × (M i → ImaginaryForm 4) //
          (F i).imaginaryForms.IsJet q.1.1 q.2}, ‖q.1.1‖ ≤ δ ∧
        (F i).IsGaugeEquivalent (z i).2 ((X i).glue z'.2 z''.2 + fun p => toForm (q.1.2 p)) ∧
            ((Q i).problem (c i)).IsSolution
              ((z i).1, (X i).glue z'.2 z''.2 + fun p => toForm (q.1.2 p)) ∧
              (F i).theory.fixing ((Q i).metric (z'.1, z''.1)) ((X i).glue z'.2 z''.2)
                (fun p => toForm (q.1.2 p)) = 0 := by
    have h4 := h.exists_eventually_exists_zero hz' hz'' hab hS hC' hC'' hδ
    obtain ⟨ρ, hρ, h4⟩ := h4
    filter_upwards [h1, h4, hz, hA ρ hρ,
      (tendsto_iff_norm_sub_tendsto_zero.1 hl).eventually_le_const
        (lt_min (NNReal.coe_pos.2 hρ) hρ₁)] with
        i h1 h4 hz hA hl
    have h5 := h4 _ hz (hl.trans (min_le_left _ _)) hA
    obtain ⟨x, w, hx, hw, hzw, h5⟩ := h5
    have h6 := h1 ((z i).1 - (z'.1, z''.1), x)
      (norm_prod_le_iff.2 ⟨hl.trans (min_le_right _ _), hx.trans hδ₁⟩) h5
    obtain ⟨v, hv, h6, h7⟩ := h6
    obtain rfl := hw.section_eq hv
    rw [add_sub_cancel] at h6
    exact ⟨⟨(x, w), hw⟩, hx, hzw, h6, h7⟩
  have (i : ι) : Nonempty {q : (F i).imaginaryForms.jets × (M i → ImaginaryForm 4) //
    (F i).imaginaryForms.IsJet q.1.1 q.2} := ⟨⟨(0, 0), .zero⟩⟩
  have hρ : 0 < min ρ₂ ⟨ρ₁, hρ₁.le⟩ := lt_min hρ₂ hρ₁
  have h4 := skolem.1 (h3 hρ (min_le_right ρ₂ ⟨ρ₁, hρ₁.le⟩))
  obtain ⟨q, h4⟩ := h4
  refine ⟨fun i => (q i).1.1, fun i => (q i).1.2, fun i => (q i).2, ?_, h4.mono fun i hi => hi.2⟩
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le (norm_nonneg _),
    fun a ha => ?_⟩
  have ha' : 0 < min (min ρ₂ ⟨ρ₁, hρ₁.le⟩) ⟨a / 2, (half_pos ha).le⟩ := lt_min hρ (half_pos ha)
  filter_upwards [h2, h4, h3 ha' ((min_le_left _ _).trans (min_le_right _ _))] with i h2 h4 h5
  obtain ⟨q', h5, h6, -, h7⟩ := h5
  have h8 := h2 (q i).1.1 q'.1.1 (q i).1.2 q'.1.2 (q i).2 q'.2 (h4.1.trans (min_le_left _ _))
    (h5.trans ((min_le_left _ _).trans (min_le_left _ _))) h4.2.2.2 h7 (h4.2.1.symm.trans h6)
  rw [h8]
  exact (h5.trans (min_le_right _ _)).trans_lt (half_lt_self ha)

end FurtherProofs.InstantonKnot.LongNeck
