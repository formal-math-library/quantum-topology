/-
Data on three bordisms which follow each other and on their unions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Row
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.ReindexedSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.RowFamilies

/-!
# Data on three bordisms in a row

Three bordisms follow each other, with long necks between them.  Cylindrical metrics and
perturbations on them give such data on the union of the first two, on that of the last two and on
that of all three.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsReindexed.isLateTerm_iff`: late terms for
  the ends in another order.
* `FurtherProofs.InstantonKnot.Bordism.exists_data_of_isRow`: **data on three bordisms in a row**.
-/

open scoped ContDiff
open FurtherProofs.InstantonKnot.LongNeck

noncomputable section

namespace FurtherProofs.InstantonKnot

section Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ κ' : Type} {N : κ → SliceDatum J} {ε : κ → ℝ} {N' : κ' → SliceDatum J}
  {ε' : κ' → ℝ} {W : F.Ends N ε} {W' : F.Ends N' ε'} {e : κ' ≃ κ}

/-- **Late terms** for the ends in another order. -/
theorem QuaternionBundle.Ends.IsReindexed.isLateTerm_iff (h : W'.IsReindexed W e) {R : ℝ}
    {Q : Perturbation F} : W'.IsLateTerm Q R ↔ W.IsLateTerm Q R :=
  ⟨fun ⟨h1, h2, h3, R', h4⟩ => ⟨h.time_eq ▸ h1, h.time_eq ▸ h2, h.isLate_iff.1 h3, R',
    h.isSliceTermAfter_iff.1 h4⟩, fun ⟨h1, h2, h3, R', h4⟩ => ⟨h.time_eq ▸ h1, h.time_eq ▸ h2,
    h.isLate_iff.2 h3, R', h.isSliceTermAfter_iff.2 h4⟩⟩

end Ends

namespace Bordism

variable {ι κ η η' : Type} {N : ι → FloerSlice} {K : η → FloerSlice} {K' : η' → FloerSlice}
  {N' : κ → FloerSlice} {A : Bordism N K} {B : Bordism K K'} {C : Bordism K' N'} {Z : Bordism N K'}
  {Z' : Bordism K N'} {X : Bordism N N'} {m₁ : A.Model} {m₂ : B.Model} {m₃ : C.Model}
  {m₁₂ : Z.Model} {m₂₃ : Z'.Model} {m : X.Model} {u : Z.Space → ℝ} {v : Z'.Space → ℝ}
  {s₁ : A.Space → ℝ} {s₂ t₂ : B.Space → ℝ} {s₃ : C.Space → ℝ} {a b : ℝ}
  {nA : LongNeck m₁₂.frame u m₃.frame s₃ m.frame b}
  {nB : LongNeck m₁.frame s₁ m₂.frame s₂ m₁₂.frame a}
  {nC : LongNeck m₁.frame s₁ m₂₃.frame v m.frame a}
  {nD : LongNeck m₂.frame t₂ m₃.frame s₃ m₂₃.frame b}

/-- **Data on three bordisms in a row**, which are cylindrical after the time `c`, are joined to
data on the unions of the bordisms.  The perturbations late on the ends are given. -/
theorem exists_data_of_isRow [Finite ι] [Finite κ] [Finite η] [Finite η'] (h : IsRow nA nB nC nD)
    (hA : nA.JoinsEnds m.bundle m₁₂.ends.outgoing m₃.ends.outgoing.swap)
    (hA' : nA.HasOuterEnds m₁₂.ends.outgoing m₃.ends.outgoing.swap m.ends.outgoing.swap)
    (hB : nB.JoinsEnds m₁₂.bundle m₁.ends.outgoing m₂.ends.outgoing.swap)
    (hB' : nB.HasOuterEnds m₁.ends.outgoing m₂.ends.outgoing.swap m₁₂.ends.outgoing.swap)
    (hD : nD.JoinsEnds m₂₃.bundle m₂.ends.outgoing m₃.ends.outgoing.swap)
    (hD' : nD.HasOuterEnds m₂.ends.outgoing m₃.ends.outgoing.swap m₂₃.ends.outgoing.swap)
    {c R : ℝ} (hc : 0 < c) (ha : c + 2 ≤ a) (hb : c + 5 ≤ b) {P₁ : Family m₁.bundle Unit}
    {P₂ : Family m₂.bundle Unit} {P₃ : Family m₃.bundle Unit} (h₁ : P₁.IsCylindricalAfter m₁.ends c)
    (h₂ : P₂.IsCylindricalAfter m₂.ends c) (h₃ : P₃.IsCylindricalAfter m₃.ends c)
    (hs₁ : P₁.IsSlicedAfter m₁.ends 0 R) (hs₂ : P₂.IsSlicedAfter m₂.ends 0 R)
    (hs₃ : P₃.IsSlicedAfter m₃.ends 0 R) {Q₁₂ : Perturbation m₁₂.bundle}
    {Q₂₃ : Perturbation m₂₃.bundle} {Q : Perturbation m.bundle} {R₁₂ R₂₃ R₀ : ℝ} (hR₁₂ : 0 < R₁₂)
    (hQ₁₂ : m₁₂.ends.IsLateTerm Q₁₂ R₁₂) (hR₂₃ : 0 < R₂₃) (hQ₂₃ : m₂₃.ends.IsLateTerm Q₂₃ R₂₃)
    (hR₀ : 0 < R₀) (hQ : m.ends.IsLateTerm Q R₀) :
    ∃ (P₁₂ : Family m₁₂.bundle Unit) (P₂₃ : Family m₂₃.bundle Unit) (P : Family m.bundle Unit),
      P₁₂.IsIn m₁₂.ends Q₁₂ (m₁₂.ends.cylindricalData R) ∧
      P₂₃.IsIn m₂₃.ends Q₂₃ (m₂₃.ends.cylindricalData R) ∧
      P.IsIn m.ends Q (m.ends.cylindricalData R) ∧
      (∀ k, (m₁₂.ends.toEnd k).IsSliceTermAfter (P₁₂.term ()) c) ∧
      (∀ k, (m₂₃.ends.toEnd k).IsSliceTermAfter (P₂₃.term ()) c) ∧
      (∀ k, (m.ends.toEnd k).IsSliceTermAfter (P.term ()) c) ∧
      nB.IsHalfAt c P₁₂ () P₁ () ∧ nB.swap.IsHalfAt c P₁₂ () P₂ () ∧
      nD.IsHalfAt c P₂₃ () P₂ () ∧ nD.swap.IsHalfAt c P₂₃ () P₃ () ∧
      nA.IsHalfAt (c + 3) P () P₁₂ () ∧ nA.swap.IsHalfAt (c + 3) P () P₃ () ∧
      nC.IsHalfAt c P () P₁ () ∧ nC.swap.IsHalfAt c P () P₂₃ () := by
  have hK (k : η) : ConnectedSpace (K k).datum.Slice := inferInstanceAs (ConnectedSpace (K k).Space)
  have hK' (k : η') : ConnectedSpace (K' k).datum.Slice :=
    inferInstanceAs (ConnectedSpace (K' k).Space)
  have e₁₂ := m₁₂.ends.isReindexed_outgoing
  have e₂₃ := m₂₃.ends.isReindexed_swap_outgoing
  have e := m.ends.isReindexed_swap_outgoing
  obtain ⟨P₁₂, P₂₃, P, h4, h5, h6, h7, h8, h9, h10⟩ := h.exists_data hA hA' hB hB' hD hD' hc ha hb
    (m₁.ends.isReindexed_outgoing.isCylindricalAfter h₁)
    (m₂.ends.isReindexed_outgoing.isCylindricalAfter h₂)
    (m₃.ends.isReindexed_swap_outgoing.isCylindricalAfter h₃)
    (m₁.ends.isReindexed_outgoing.isSlicedAfter hs₁)
    (m₂.ends.isReindexed_outgoing.isSlicedAfter hs₂)
    (m₃.ends.isReindexed_swap_outgoing.isSlicedAfter hs₃) hR₁₂ (e₁₂.isLateTerm_iff.2 hQ₁₂) hR₂₃
    (e₂₃.isLateTerm_iff.2 hQ₂₃) hR₀ (e.isLateTerm_iff.2 hQ)
  exact ⟨P₁₂, P₂₃, P, ⟨e₁₂.isOver_iff.1 h4.toIsOver, e₁₂.cylindricalData_eq R ▸ h4.mem⟩,
    ⟨e₂₃.isOver_iff.1 h5.toIsOver, e₂₃.cylindricalData_eq R ▸ h5.mem⟩,
    ⟨e.isOver_iff.1 h6.toIsOver, e.cylindricalData_eq R ▸ h6.mem⟩, e₁₂.isSliceTermAfter_iff.1 h7,
    e₂₃.isSliceTermAfter_iff.1 h8, e.isSliceTermAfter_iff.1 h9, h10⟩

end Bordism

end FurtherProofs.InstantonKnot
