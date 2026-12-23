/-
The weighted norms of smooth sections with compact support over the cylinder on a closed bifold.
-/
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.Weights
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TestJets
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.Cylinder

/-!
# The weighted norms over the cylinder on a closed bifold

The norms with a weight in the charts of a smooth path of pairs with compact support are comparable
to the norms of the section over the cylinder that it gives after the weight, and these sections are
dense in those of class `L²_1`.

## Main result

* `FurtherProofs.Orbifold.Official.exists_weightedTestJet`: the norms.
-/

open scoped Manifold ContDiff NNReal
open Set InstantonWeb GaugeAnalysis InstantonFloer.Admissible
open FurtherProofs.InstantonKnot.Official (testSubmodule)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Coord 3) H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A}

variable (P) in
/-- The product of a smooth section with compact support with the function `exp (ε t)`. -/
private def timesExp (ε : ℝ) : testSubmodule P →ₗ[ℝ] testSubmodule P :=
  (expEquiv A ε).toLinearMap.restrict fun _ h => expEquiv_mem_testSections ε h

private theorem surjective_timesExp (ε : ℝ) : Function.Surjective (timesExp P ε) := fun φ =>
  ⟨timesExp P (-ε) φ, Subtype.ext ((congrArg (fun δ => expEquiv A δ (expEquiv A (-ε) φ))
    (neg_neg ε).symm).trans (expEquiv_neg (-ε) φ.1))⟩

private theorem normSq_timesExp (ε : ℝ) (m : ℕ) (i : A.Index) (C : Set (Coord 3))
    (φ : testSubmodule P) : normSq 0 m i C (timesExp P ε φ).1 = normSq ε m i C φ.1 := by
  have h : (fun q : ℝ × Coord 3 => Real.exp (0 * q.1) • valueAt (timesExp P ε φ).1 i q) =
      fun q => Real.exp (ε * q.1) • valueAt φ.1 i q := funext fun q => by
    rw [zero_mul, Real.exp_zero, one_smul]
    rfl
  rw [normSq, normSq, h]

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {B : FrameOneForm A} (hB : P.IsConnection B)

/-- **The weighted norms in the charts** of smooth sections with compact support are those of the
weighted sections over the cylinder. -/
theorem exists_weightedTestJet (ε : ℝ) : ∃ J : testSubmodule P →ₗ[ℝ] PairJets g ho hA hB,
    DenseRange J ∧ (∀ φ : testSubmodule P,
      (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.IsJet (J φ).1
        (weightedPair g hA ε φ)) ∧
    (∀ i C, IsCompact C → C ⊆ A.domain i → ∃ K : ℝ≥0, ∀ φ : testSubmodule P,
      normSq ε 1 i C φ ≤ K * ‖J φ‖ₑ ^ 2 ∧ normSq ε 0 i C φ ≤ K *
        ‖(quaternionBundle g ho hA hB).imaginaryPairs.cylinder.jetValue (J φ)‖ₑ ^ 2) ∧
    ∃ (s : Finset A.Index) (C : A.Index → Set (Coord 3)) (K : ℝ≥0),
      (∀ i ∈ s, IsCompact (C i) ∧ C i ⊆ A.domain i) ∧ ∀ φ : testSubmodule P,
        ‖J φ‖ₑ ^ 2 ≤ K * ∑ i ∈ s, normSq ε 1 i (C i) φ ∧
        ‖(quaternionBundle g ho hA hB).imaginaryPairs.cylinder.jetValue (J φ)‖ₑ ^ 2 ≤
          K * ∑ i ∈ s, normSq ε 0 i (C i) φ := by
  refine (exists_testJet (P := P) g ho hA hB).elim fun J h => ⟨J ∘ₗ timesExp P ε, ?_, fun φ => ?_,
    fun i C hC hCi => (h.2.2.1 i C hC hCi).imp fun K hK φ => ?_, h.2.2.2.imp fun s hs => hs.imp
      fun C hC => hC.imp fun K hK => ⟨hK.1, fun φ => ?_⟩⟩
  · rw [DenseRange, LinearMap.coe_comp, (surjective_timesExp ε).range_comp]
    exact h.1
  · have h1 : (fun q : ℝ × Bifold A => toPair g hA ((timesExp P ε φ).1 q.1) q.2) =
        weightedPair g hA ε φ := funext fun q => toPair_smul g hA _ (φ.1 q.1) q.2
    exact h1 ▸ h.2.1 (timesExp P ε φ)
  · have h1 := hK (timesExp P ε φ)
    simp only [normSq_timesExp] at h1
    exact h1
  · have h1 := hK.2 (timesExp P ε φ)
    simp only [normSq_timesExp] at h1
    exact h1

end FurtherProofs.Orbifold.Official
