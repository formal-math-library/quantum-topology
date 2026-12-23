/-
Operators which are glued in one long neck after the other.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Exhausting
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SplitOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ThreePieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.TogetherPieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BorderedCuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CompactBorders
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Operators which are glued several times

Two pieces are joined in a long neck.  Invertible operators over the pieces are glued to an
invertible one.  Its bounds do not depend on the length of the neck, and it is known where its
further unknowns and equations live, so it can be glued again in another neck.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.livesIn_glued`: where those of a glued operator live.
* `FurtherProofs.InstantonKnot.LongNeck.isInvertibleBy_glued`: **glued operators are invertible**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section OneNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] {n : ℕ}
  {T : MetricFrame I M n} {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n} {s : L → ℝ}
  {s' : R → ℝ} {r : ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {F'' : MetricBundle T'' V}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {p q p' q' : ℕ}
  {S' : F'.jets × (Fin p → ℝ) →L[ℝ] Lp W 2 T'.volume × (Fin q → ℝ)}
  {S'' : F''.jets × (Fin p' → ℝ) →L[ℝ] Lp W 2 T''.volume × (Fin q' → ℝ)} {K : Set L} {K' : Set R}

section

variable {j : OpenPartialHomeomorph L M} {δ : ℝ} {χ : L → ℝ} {χ' : M → ℝ}
  (h : T'.IsSharedCutoff T j δ χ χ')

omit [T2Space M] [BoundarylessManifold I' L] [SigmaCompactSpace L] [T2Space L] in
/-- Functions live where they do if they are cut off and carried to the other manifold. -/
private theorem MetricFrame.IsSharedCutoff.cutLp_symm_eq_zero
    {f : Lp W 2 T'.volume} (hf : ∀ᵐ x ∂T'.volume, x ∉ K → f x = 0) :
    ∀ᵐ y ∂T.volume, y ∉ j '' K → h.symm.cutLp W f y = 0 := by
  filter_upwards [h.symm.coeFn_cutLp f, h.symm.toIsIdentification.ae_comp hf] with y h1 h2 hy
  rw [h1]
  by_cases hyj : y ∈ j.target
  · rw [h2 hyj fun hK => hy ⟨_, hK, j.right_inv hyj⟩, smul_zero]
  · rw [h.symm.eq_zero hyj, zero_smul]

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- The same for sections which vanish on a set. -/
private theorem MetricFrame.IsSharedCutoff.cutJets_mem
    (hF : F'.IsIdentification F j) {J : F.jets} (hJ : J ∈ F.supportedJets (j '' K)ᶜ) :
    h.cutJets hF J ∈ F'.supportedJets Kᶜ := by
  rw [MetricBundle.mem_supportedJets, h.jetValue_cutJets]
  filter_upwards [h.coeFn_cutLp (F.jetValue J), h.coeFn_jetGradient_cutJets hF J,
    h.toIsIdentification.ae_comp hJ] with x h1 h2 h3 hx
  rw [h1, h2]
  by_cases hxj : x ∈ j.source
  · obtain ⟨h4, h5⟩ := h3 hxj (not_not.2 ⟨x, not_not.1 hx, rfl⟩)
    rw [h4, h5, smul_zero, smul_zero, map_zero, add_zero]
    exact ⟨rfl, rfl⟩
  · rw [h.eq_zero hxj, h.tensorDeriv_eq_zero hxj, zero_smul, zero_smul]
    exact ⟨rfl, by simp⟩

end

namespace LongNeck

variable (X : LongNeck T' s T'' s' T r) (hL : F'.IsIdentification F X.left)
  (hR : F''.IsIdentification F X.right)

variable (hS' : LivesIn K S') (hS'' : LivesIn K' S'') (hK : ∀ x ∈ K, s x < r / 2)
  (hK' : ∀ x ∈ K', s' x < r / 2)
include hS' hS'' hK hK'

omit hK hK'

/-- The further unknowns of a glued operator live where they do on the halves. -/
private theorem glued_ae_eq_zero (D : F.jets →L[ℝ] Lp W 2 T.volume) (u : Fin (p + p') → ℝ) :
    ∀ᵐ y ∂T.volume, y ∉ X.left '' K ∪ X.right '' K' →
      ((X.pieces W hL hR).glued D (together S' S'') (0, u)).1 y = 0 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (append p p').surjective u
  rw [glued_zero_fst]
  filter_upwards [Lp.coeFn_add (X.isSharedCutoff.symm.cutLp W (S' (0, a)).1)
    (X.swap.isSharedCutoff.symm.cutLp W (S'' (0, b)).1),
    X.isSharedCutoff.cutLp_symm_eq_zero (hS'.ae_eq_zero a),
    X.swap.isSharedCutoff.cutLp_symm_eq_zero (hS''.ae_eq_zero b)] with y h2 h3 h4 hy
  exact h2.trans (by rw [Pi.add_apply, h3 fun h => hy (.inl h), h4 fun h => hy (.inr h), add_zero])

/-- The further unknowns and equations of a glued operator live where they do on the halves. -/
theorem livesIn_glued (D : F.jets →L[ℝ] Lp W 2 T.volume) :
    LivesIn (X.left '' K ∪ X.right '' K') ((X.pieces W hL hR).glued D (together S' S'')) where
  ae_eq_zero := X.glued_ae_eq_zero hL hR hS' hS'' D
  apply_eq_zero J hJ := by
    have h1 := X.isSharedCutoff.cutJets_mem hL
      (MetricBundle.supportedJets_mono (compl_subset_compl.2 subset_union_left) hJ)
    have h2 := X.swap.isSharedCutoff.cutJets_mem hR
      (MetricBundle.supportedJets_mono (compl_subset_compl.2 subset_union_right) hJ)
    rw [glued_zero_snd]
    exact (congrArg (append q q') (Prod.ext (hS'.apply_eq_zero _ h1)
      (hS''.apply_eq_zero _ h2))).trans (map_zero _)

end LongNeck

end OneNeck

namespace LongNeck

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R]
  {T : MetricFrame I M 4} {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4} {s : L → ℝ}
  {s' : R → ℝ} {r c : ℝ} {X : LongNeck T' s T'' s' T r} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {Λ Λ' Λ'' Φ Φ' Φ'' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ''] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ'']
  {P : Family F Λ} {P' : Family F' Λ'} {P'' : Family F'' Λ''} {π : Λ →L[ℝ] Λ'} {π' : Λ →L[ℝ] Λ''}
  {ϖ : Φ →L[ℝ] Φ'} {ϖ' : Φ →L[ℝ] Φ''} {d : Λ → (M → FormSpace) → Φ} {d' : Λ' → (L → FormSpace) → Φ'}
  {d'' : Λ'' → (R → FormSpace) → Φ''} {p q p' q' : ℕ}
  {S' : F'.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
    Lp (ImaginaryForm 4) 2 T'.volume × (Fin q → ℝ)}
  {S'' : F''.imaginaryForms.jets × (Fin p' → ℝ) →L[ℝ]
    Lp (ImaginaryForm 4) 2 T''.volume × (Fin q' → ℝ)} {K : Set L} {K' : Set R}

/-- **Operators which are glued in a long neck are invertible.**  The length only depends on the
bounds of the operators on the halves. -/
theorem isInvertibleBy_glued (h' : X.IsHalfProblem (P.problem d) (P'.problem d') π ϖ)
    (h'' : X.swap.IsHalfProblem (P.problem d) (P''.problem d'') π' ϖ')
    (hP' : (P'.problem d').IsSlicewise s) (hP'' : (P''.problem d'').IsSlicewise s')
    (hC : ∃ C, F.imaginaryForms.IsEmbedded C) (hC' : ∃ C, F'.imaginaryForms.IsEmbedded C)
    (hC'' : ∃ C, F''.imaginaryForms.IsEmbedded C) {A : M → FormSpace} {A' : L → FormSpace}
    {A'' : R → FormSpace} (hA : F.theory.IsField A) (hA' : F'.theory.IsField A')
    (hA'' : F''.theory.IsField A'') (hAA' : ∀ x, s x < 7 / 4 * r → A (X.left x) = A' x)
    (hAA'' : ∀ x, s' x < 7 / 4 * r → A (X.right x) = A'' x) {m : Λ}
    (hS' : corner S' = P'.operator (π m) A') (hS'' : corner S'' = P''.operator (π' m) A'')
    (hi' : IsInvertibleBy S' c) (hi'' : IsInvertibleBy S'' c) (hl' : LivesIn K S')
    (hl'' : LivesIn K' S'') (hK : ∀ x ∈ K, s x < r / 2) (hK' : ∀ x ∈ K', s' x < r / 2)
    (hc : 4 ≤ c) (hr : 8 * neckSlope ≤ r) (hcr : 640 * c ^ 2 * neckSlope * symbolBound ≤ r) :
    IsInvertibleBy ((X.pieces (ImaginaryForm 4) h'.isIdentification_imaginaryForms
      h''.isIdentification_imaginaryForms).glued (P.operator m A) (together S' S''))
        (2 * c ^ 3) := by
  have hr0 := X.pos
  have h0 := mul_nonneg neckSlope_nonneg symbolBound_nonneg
  have hε : 0 ≤ 160 * neckSlope * symbolBound / r := div_nonneg (by linarith) hr0.le
  have h1 := isSplit_operator (ε := 160 * neckSlope * symbolBound / r) h' h'' hP' hP'' hC hC' hC''
    hA hA' hA'' hAA' hAA'' m hr (div_mul_cancel₀ _ hr0.ne').ge
  rw [← hS', ← hS''] at h1
  have h2 := X.isFar_together (W := ImaginaryForm 4) h'.isIdentification_imaginaryForms
    h''.isIdentification_imaginaryForms hl' hl'' hK hK'
  refine h1.isInvertibleBy_together ⟨fun u => (h2.norm_cutF_le u).trans ?_,
    fun v => (h2.norm_cut_le v).trans ?_⟩ ((X.isBoundedBy_pieces
      (by linarith [neckSlope_nonneg])).mono hc) hi' hi'' (by linarith) hε ?_
  · exact mul_le_mul_of_nonneg_right hε (norm_nonneg u)
  · exact mul_le_mul_of_nonneg_right hε (norm_nonneg v)
  · rw [mul_div_assoc', div_le_one hr0]
    linarith

end Family

end LongNeck

end FurtherProofs.InstantonKnot
