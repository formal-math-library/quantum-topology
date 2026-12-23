/-
The numbers of solutions of families modulo two over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Subset
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.Equivariance
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Level

/-!
# The numbers of solutions of families modulo two

## Main results

* `FurtherProofs.Orbifold.Family.isRegular_of_isGaugeEquivalent`: gauge equivalent solutions.
* `FurtherProofs.Orbifold.Family.parity_congr`: only the solutions of dimension zero count.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {P : Family F Λ} {C : Λ → (M → FormSpace) → Φ}

/-- Solutions for the same parameter which are gauge equivalent are regular together. -/
theorem isRegular_of_isGaugeEquivalent (hC : F.theory.IsCondition C)
    {z w : Λ × (M → FormSpace)} (hz : (P.problem C).IsSolution z) (hw : (P.problem C).IsSolution w)
    (h : z.1 = w.1) (h' : F.IsGaugeEquivalent z.2 w.2) (hr : (P.problem C).IsRegular z) :
    (P.problem C).IsRegular w := by
  obtain ⟨l, A⟩ := z
  obtain ⟨l', B⟩ := w
  obtain rfl : l = l' := h
  exact hr.of_isGaugeEquivalent (P.isGaugeInvariant_problem hC) hz.isField hw.isField h'

/-- **Only the solutions of dimension zero count.** -/
theorem parity_congr (hC : F.theory.IsCondition C) {K K' : Set (Λ × (M → FormSpace))}
    (h : ∀ z, (P.problem C).IsSolution z → (P.problem C).HasDimension z 0 → (z ∈ K ↔ z ∈ K')) :
    (P.problem C).parity K = (P.problem C).parity K' := by
  have h1 (K : Set (Λ × (M → FormSpace))) : ∀ z ∈ (P.problem C).solutions K,
      ∀ w ∈ (P.problem C).solutions K, z.1 = w.1 → F.IsGaugeEquivalent z.2 w.2 →
        (P.problem C).IsRegular z → (P.problem C).IsRegular w ∧ (1 : ℤ) = 1 :=
    fun z hz w hw h h' hr => ⟨isRegular_of_isGaugeEquivalent hC hz.1 hw.1 h h' hr, rfl⟩
  exact congrArg Int.cast (Problem.count_congr (h1 K) (h1 K')
    (fun z hz hr => ⟨z, ⟨hz.1, (h z hz.1 hr.hasDimension).1 hz.2⟩, rfl, F.theory.equivalence.refl _,
      hr, rfl⟩) fun z hz hr => ⟨z, ⟨hz.1, (h z hz.1 hr.hasDimension).2 hz.2⟩, rfl,
        F.theory.equivalence.refl _, hr⟩)

end FurtherProofs.Orbifold.Family
