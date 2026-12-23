/-
The monopoles of dimension zero can be counted.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Parts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.FiniteZero
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.FamilySigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slices.HasSlices

/-!
# Counting monopoles

The monopoles of dimension zero of a regular family have finitely many classes, and gauge equivalent
ones have the same sign.  So they can be counted.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsRegularOver.isCounted`
-/

open scoped Manifold ContDiff
open Set Manifold Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] {P : S.Family Λ} {C : Λ → (M → PairSpace) → Φ}
  {U : Set Λ} {x : ∀ k, (N k).CriticalClass}

/-- **The monopoles of dimension zero** of a regular family can be counted. -/
theorem SpincBundle.Family.IsRegularOver.isCounted (h : P.IsRegularOver W C U 0)
    (hE : finrank ℝ E = 4) {o : P.Signs (withLimits W.toEnd x)} (ho : o.IsInvariant) :
    (P.problem C).IsCounted {z | z.2 ∈ withLimits W.toEnd x ∧ z.1 ∈ U} fun z =>
      o.sgn z ((P.problem C).linearization z) := by
  let K := {z : Λ × (M → PairSpace) | z ∈ W.ofDimension (P.problem C) x 0 ∧ z.1 ∈ closure U}
  have h2 := h.finite_quotient hE x (h.hasRegularEnds.hasSecondSlices x 0 h.isOpen)
  refine Problem.isCounted_of_finite (fun z hz w hw => ho.sgn_eq h.hasRegularEnds.isCondition
    ⟨⟨hz.1.isField, hz.1.equation_eq_zero, rfl⟩, hz.2.1⟩
      ⟨⟨hw.1.isField, hw.1.equation_eq_zero, rfl⟩, hw.2.1⟩) ?_
  have h3 (c : {c : Quotient ((P.problem C).setoid {z | z.2 ∈ withLimits W.toEnd x ∧ z.1 ∈ U}) //
      (P.problem C).IsRegular c.out.1}) : c.1.out.1 ∈ (P.problem C).solutions K :=
    ⟨c.1.out.2.1, ⟨c.1.out.2.2.1, c.2.hasDimension⟩, subset_closure c.1.out.2.2.2⟩
  refine .of_injective (fun c => (⟦⟨_, h3 c⟩⟧ : Quotient ((P.problem C).setoid K)))
    fun c c' h => ?_
  refine Subtype.ext ?_
  rw [← c.1.out_eq, ← c'.1.out_eq]
  exact Quotient.sound (s := (P.problem C).setoid {z | z.2 ∈ withLimits W.toEnd x ∧ z.1 ∈ U})
    (Quotient.exact (s := (P.problem C).setoid K) h)

end FurtherProofs.MonopoleKnot
