/-
Families of equations on four-manifolds with two necks which become longer and longer.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Stretching

/-!
# Families of equations on two longer and longer necks

Three four-manifolds are joined in a row.  On the pieces the metrics and the perturbations are
given, and the lengths of both necks tend to infinity, independently of each other.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.IsDoubleStretching`: families on longer and longer necks.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsDoubleStretching.comp`: subsequences.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {L₁ : Type*} [TopologicalSpace L₁] [ChartedSpace H L₁] [IsManifold I ∞ L₁]
  [MeasurableSpace L₁] [BorelSpace L₁] {T₁ : MetricFrame I L₁ 4} {s₁ : L₁ → ℝ}
  {F₁ : QuaternionBundle T₁}
  {L₂ : Type*} [TopologicalSpace L₂] [ChartedSpace H L₂] [IsManifold I ∞ L₂]
  [MeasurableSpace L₂] [BorelSpace L₂] {T₂ : MetricFrame I L₂ 4} {s₂ : L₂ → ℝ}
  {F₂ : QuaternionBundle T₂}
  {L₃ : Type*} [TopologicalSpace L₃] [ChartedSpace H L₃] [IsManifold I ∞ L₃]
  [MeasurableSpace L₃] [BorelSpace L₃] {T₃ : MetricFrame I L₃ 4} {s₃ : L₃ → ℝ}
  {F₃ : QuaternionBundle T₃}
  {ι : Type*} {l : Filter ι} {r r' : ι → ℝ}
  {R : ι → Type*} [∀ i, TopologicalSpace (R i)] [∀ i, ChartedSpace H (R i)]
  [∀ i, IsManifold I ∞ (R i)] [∀ i, MeasurableSpace (R i)] [∀ i, BorelSpace (R i)]
  {T' : ∀ i, MetricFrame I (R i) 4} {s' : ∀ i, R i → ℝ} {F' : ∀ i, QuaternionBundle (T' i)}
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {η η' κ κ' : Type*} {K : η → SliceDatum J} {K' : η' → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {Λ₁ Λ₂ Λ₃ : Type*} [NormedAddCommGroup Λ₁] [NormedSpace ℝ Λ₁] [NormedAddCommGroup Λ₂]
  [NormedSpace ℝ Λ₂] [NormedAddCommGroup Λ₃] [NormedSpace ℝ Λ₃]

/-- Three four-manifolds are joined in two necks, which become longer and longer, independently of
each other.  The neck `Y i` joins the second one to the third one, and the neck `X i` joins the
first one to the result.  On the pieces the equations of the families `P i` are those of `P₁`, `P₂`
and `P₃`. -/
structure IsDoubleStretching (l : Filter ι)
    (X : ∀ i, LongNeck T₁ s₁ (T' i) (s' i) (T i) (r i))
    (Y : ∀ i, LongNeck T₂ s₂ T₃ s₃ (T' i) (r' i))
    (W₁ : F₁.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε))
    (W₂ : F₂.Ends (Sum.elim K' K) (Sum.elim (fun _ => 1) fun _ => -1))
    (W₃ : F₃.Ends (Sum.elim K' N') (Sum.elim (fun _ => -1) ε'))
    (W' : ∀ i, (F' i).Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε'))
    (W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε'))
    (P₁ : Family F₁ Λ₁) (P₂ : Family F₂ Λ₂) (P₃ : Family F₃ Λ₃)
    (P' : ∀ i, Family (F' i) (Λ₂ × Λ₃)) (P : ∀ i, Family (F i) (Λ₁ × Λ₂ × Λ₃)) : Prop where
  tendsto_left : Tendsto r l atTop
  tendsto_right : Tendsto r' l atTop
  joinsEnds_left (i : ι) : (X i).JoinsEnds (F i) W₁ (W' i)
  joinsEnds_right (i : ι) : (Y i).JoinsEnds (F' i) W₂ W₃
  hasOuterEnds_left (i : ι) : (X i).HasOuterEnds W₁ (W' i) (W i)
  hasOuterEnds_right (i : ι) : (Y i).HasOuterEnds W₂ W₃ (W' i)
  isGluedProblem_left (i : ι) : (X i).IsGluedProblem ((P i).problem fun _ _ => (0 : Unit × Unit))
    (P₁.problem fun _ _ => (0 : Unit)) ((P' i).problem fun _ _ => (0 : Unit))
  isGluedProblem_right (i : ι) : (Y i).IsGluedProblem ((P' i).problem fun _ _ => (0 : Unit × Unit))
    (P₂.problem fun _ _ => (0 : Unit)) (P₃.problem fun _ _ => (0 : Unit))
  isCylindrical₁ : P₁.IsCylindrical W₁
  isCylindrical₂ : P₂.IsCylindrical W₂
  isCylindrical₃ : P₃.IsCylindrical W₃

/-- **Subsequences** of longer and longer necks. -/
theorem IsDoubleStretching.comp {X : ∀ i, LongNeck T₁ s₁ (T' i) (s' i) (T i) (r i)}
    {Y : ∀ i, LongNeck T₂ s₂ T₃ s₃ (T' i) (r' i)}
    {W₁ : F₁.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
    {W₂ : F₂.Ends (Sum.elim K' K) (Sum.elim (fun _ => 1) fun _ => -1)}
    {W₃ : F₃.Ends (Sum.elim K' N') (Sum.elim (fun _ => -1) ε')}
    {W' : ∀ i, (F' i).Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
    {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')}
    {P₁ : Family F₁ Λ₁} {P₂ : Family F₂ Λ₂} {P₃ : Family F₃ Λ₃}
    {P' : ∀ i, Family (F' i) (Λ₂ × Λ₃)} {P : ∀ i, Family (F i) (Λ₁ × Λ₂ × Λ₃)}
    (h : IsDoubleStretching l X Y W₁ W₂ W₃ W' W P₁ P₂ P₃ P' P) {ι' : Type*} {l' : Filter ι'}
    {ψ : ι' → ι} (hψ : Tendsto ψ l' l) :
    IsDoubleStretching l' (fun i => X (ψ i)) (fun i => Y (ψ i)) W₁ W₂ W₃ (fun i => W' (ψ i))
      (fun i => W (ψ i)) P₁ P₂ P₃ (fun i => P' (ψ i)) fun i => P (ψ i) where
  tendsto_left := h.tendsto_left.comp hψ
  tendsto_right := h.tendsto_right.comp hψ
  joinsEnds_left i := h.joinsEnds_left (ψ i)
  joinsEnds_right i := h.joinsEnds_right (ψ i)
  hasOuterEnds_left i := h.hasOuterEnds_left (ψ i)
  hasOuterEnds_right i := h.hasOuterEnds_right (ψ i)
  isGluedProblem_left i := h.isGluedProblem_left (ψ i)
  isGluedProblem_right i := h.isGluedProblem_right (ψ i)
  isCylindrical₁ := h.isCylindrical₁
  isCylindrical₂ := h.isCylindrical₂
  isCylindrical₃ := h.isCylindrical₃

end FurtherProofs.InstantonKnot.LongNeck
