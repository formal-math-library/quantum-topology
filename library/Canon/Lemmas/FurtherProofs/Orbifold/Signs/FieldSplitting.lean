/-
The linearised equations on longer and longer necks.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.SplitOperator

/-!
# Linearised equations which split

On manifolds with longer and longer necks let connections be given which are fixed ones on the
halves.  Then the linearised equations in the direction of the fields split in the limit, also if
the parameters change and tend to those on the halves.

## Main result

* `FurtherProofs.Orbifold.LongNeck.isSplitting_operator`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (ImaginaryForm IsSplitting Pieces)

open FurtherProofs.InstantonKnot (neckSlope)

open FurtherProofs.InstantonKnot (neckSlope_nonneg symbolBound)

/-- An operator which almost splits into `A` and `B` almost splits into operators near them. -/
private theorem _root_.FurtherProofs.InstantonKnot.Pieces.IsSplit.congr_prodMap
    {X Y X₁ Y₁ X₂ Y₂ : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup X₂]
    [NormedSpace ℝ X₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    {P : Pieces X Y (X₁ × X₂) (Y₁ × Y₂)} {T : X →L[ℝ] Y} {A A' : X₁ →L[ℝ] Y₁} {B B' : X₂ →L[ℝ] Y₂}
    {c δ ε : ℝ} (h : P.IsSplit T (A.prodMap B) ε) (hP : P.IsBoundedBy c) (hc : 0 ≤ c)
    (hA : ‖A - A'‖ ≤ δ) (hB : ‖B - B'‖ ≤ δ) : P.IsSplit T (A'.prodMap B') (ε + c * δ) := by
  have hδ := (norm_nonneg _).trans hA
  have h1 (v) : ‖A.prodMap B v - A'.prodMap B' v‖ ≤ δ * ‖v‖ := norm_prod_le_iff.2
    ⟨(ContinuousLinearMap.le_of_opNorm_le _ hA v.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le v) hδ),
    (ContinuousLinearMap.le_of_opNorm_le _ hB v.2).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le v) hδ)⟩
  refine ⟨fun u => ?_, fun v => ?_⟩
  · have h2 := (h1 (P.cut u)).trans (mul_le_mul_of_nonneg_left (hP.norm_cut u) hδ)
    rw [norm_sub_rev] at h2
    linarith [h.comm_cut u, norm_sub_le_norm_sub_add_norm_sub (A'.prodMap B' (P.cut u))
      (A.prodMap B (P.cut u)) (P.cutF (T u))]
  · have h2 := (hP.norm_glueF _).trans (mul_le_mul_of_nonneg_left (h1 v) hc)
    rw [map_sub] at h2
    linarith [h.comm_glue v, norm_sub_le_norm_sub_add_norm_sub (T (P.glue v))
      (P.glueF (A.prodMap B v)) (P.glueF (A'.prodMap B' v))]

namespace LongNeck

open FurtherProofs.InstantonKnot (ImaginaryForm IsSplitting Pieces)

open FurtherProofs.InstantonKnot (neckSlope)

open FurtherProofs.InstantonKnot (neckSlope_nonneg symbolBound)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I' L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L] [T2Space L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [I''.Boundaryless] {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I'' R] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R] [T2Space R]
  {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, OrbifoldSpace I (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} {Λ Λ' Λ'' Φ Φ' Φ'' : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ'']
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
  [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ''] {P : ∀ i, Family (F i) Λ} {P' : Family F' Λ'}
  {P'' : Family F'' Λ''} {π : Λ →L[ℝ] Λ'} {π' : Λ →L[ℝ] Λ''} {ϖ : Φ →L[ℝ] Φ'} {ϖ' : Φ →L[ℝ] Φ''}
  {c : ∀ i, Λ → (M i → FormSpace) → Φ} {c' : Λ' → (L → FormSpace) → Φ'}
  {c'' : Λ'' → (R → FormSpace) → Φ''} {m : ι → Λ} {A : ∀ i, M i → FormSpace} {m' : Λ'} {m'' : Λ''}
  {A' : L → FormSpace} {A'' : R → FormSpace}

/-- **The linearised equations split in the limit** at connections which are fixed ones on the
halves. -/
theorem isSplitting_operator
    (h' : ∀ i, (X i).IsHalfProblem ((P i).problem (c i)) (P'.problem c') π ϖ)
    (h'' : ∀ i, (X i).swap.IsHalfProblem ((P i).problem (c i)) (P''.problem c'') π' ϖ')
    (hr : Tendsto r l atTop) (hP' : (P'.problem c').IsSlicewise s)
    (hP'' : (P''.problem c'').IsSlicewise s') (hC : ∀ i, ∃ C, (F i).imaginaryForms.IsEmbedded C)
    (hC' : ∃ C, F'.imaginaryForms.IsEmbedded C) (hC'' : ∃ C, F''.imaginaryForms.IsEmbedded C)
    (hA : ∀ᶠ i in l, (F i).theory.IsField (A i)) (hA' : F'.theory.IsField A')
    (hA'' : F''.theory.IsField A'') (hm' : Tendsto (fun i => π (m i)) l (𝓝 m'))
    (hm'' : Tendsto (fun i => π' (m i)) l (𝓝 m''))
    (hAA' : ∀ᶠ i in l, ∀ x, s x < 7 / 4 * r i → A i ((X i).left x) = A' x)
    (hAA'' : ∀ᶠ i in l, ∀ x, s' x < 7 / 4 * r i → A i ((X i).right x) = A'' x) :
    IsSplitting l (fun i => (X i).pieces (ImaginaryForm 4) (h' i).isIdentification_imaginaryForms
        (h'' i).isIdentification_imaginaryForms) (fun i => (P i).operator (m i) (A i))
      ((P'.operator m' A').prodMap (P''.operator m'' A'')) := by
  intro ε hε
  obtain ⟨C', hC₁⟩ := id hC'
  obtain ⟨C'', hC₂⟩ := id hC''
  have h1 := (tendsto_iff_norm_sub_tendsto_zero (E := F'.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 T'.volume)).1 (((P'.continuous_operator hA' hC₁).tendsto m').comp hm')
  have h2 := (tendsto_iff_norm_sub_tendsto_zero (E := F''.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 T''.volume)).1
      (((P''.continuous_operator hA'' hC₂).tendsto m'').comp hm'')
  have hε' : 0 < ε / 8 := by positivity
  filter_upwards [h1.eventually_le_const hε', h2.eventually_le_const hε', hA, hAA', hAA'',
    hr.eventually_ge_atTop (8 * neckSlope),
    hr.eventually_ge_atTop (160 * neckSlope * symbolBound / (ε / 2))] with i a1 a2 a3 a4 a5 a6 a7
  have h3 := isSplit_operator (h' i) (h'' i) hP' hP'' (hC i) hC' hC'' a3 hA' hA'' a4 a5 (m i) a6
    ((div_le_iff₀' (half_pos hε)).1 a7)
  have h4 := h3.congr_prodMap (isBoundedBy_pieces (by linarith [neckSlope_nonneg])) (by norm_num)
    a1 a2
  rwa [show ε / 2 + 4 * (ε / 8) = ε by ring] at h4

end LongNeck

end FurtherProofs.Orbifold
