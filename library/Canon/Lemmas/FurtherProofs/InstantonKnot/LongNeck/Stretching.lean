/-
Families of equations on four-manifolds with longer and longer necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Neck
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Condition
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cylindrical

/-!
# Families of equations on longer and longer necks

On both halves of a four-manifold with a long neck the metrics, the perturbations and the conditions
are given.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching`: families on longer and longer necks.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.comp`: subsequences.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ'']

/-- On four-manifolds with longer and longer necks the equations of the families `Q i`, with the
conditions `c i`, are those of `Q'` and `Q''` on the halves. -/
structure IsStretching (l : Filter ι) (X : ∀ i, LongNeck T' s T'' s' (T i) (r i))
    (W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε))
    (W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε'))
    (W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')) (Q' : Family F' Λ') (Q'' : Family F'' Λ'')
    (Q : ∀ i, Family (F i) (Λ' × Λ'')) (c' : Λ' → (L → FormSpace) → Φ')
    (c'' : Λ'' → (R → FormSpace) → Φ'') (c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ'') :
    Prop where
  tendsto : Tendsto r l atTop
  joinsEnds (i : ι) : (X i).JoinsEnds (F i) W' W''
  hasOuterEnds (i : ι) : (X i).HasOuterEnds W' W'' (W i)
  isGluedProblem (i : ι) :
    (X i).IsGluedProblem ((Q i).problem (c i)) (Q'.problem c') (Q''.problem c'')
  isCylindrical_left : Q'.IsCylindrical W'
  isCylindrical_right : Q''.IsCylindrical W''
  isCondition_left : F'.theory.IsCondition c'
  isCondition_right : F''.theory.IsCondition c''
  isCondition (i : ι) : (F i).theory.IsCondition (c i)

/-- **Subsequences** of longer and longer necks. -/
theorem IsStretching.comp {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
    {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
    {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
    {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Q' : Family F' Λ'} {Q'' : Family F'' Λ''}
    {Q : ∀ i, Family (F i) (Λ' × Λ'')} {c' : Λ' → (L → FormSpace) → Φ'}
    {c'' : Λ'' → (R → FormSpace) → Φ''} {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}
    (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c) {ι' : Type*} {l' : Filter ι'} {ψ : ι' → ι}
    (hψ : Tendsto ψ l' l) :
    IsStretching l' (fun i => X (ψ i)) W' W'' (fun i => W (ψ i)) Q' Q'' (fun i => Q (ψ i)) c' c''
      fun i => c (ψ i) where
  tendsto := h.tendsto.comp hψ
  joinsEnds i := h.joinsEnds (ψ i)
  hasOuterEnds i := h.hasOuterEnds (ψ i)
  isGluedProblem i := h.isGluedProblem (ψ i)
  isCylindrical_left := h.isCylindrical_left
  isCylindrical_right := h.isCylindrical_right
  isCondition_left := h.isCondition_left
  isCondition_right := h.isCondition_right
  isCondition i := h.isCondition (ψ i)

end FurtherProofs.InstantonKnot.LongNeck
