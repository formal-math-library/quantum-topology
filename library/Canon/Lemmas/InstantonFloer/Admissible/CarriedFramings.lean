/-
The framings that orient isomorphic connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.EndOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Isomorphisms

/-!
# Framings of isomorphic connections

An isomorphism of marked connections over a closed 3-manifold carries the framings of the operator
of one connection to those of the other, with the same relative signs.

## Main results

* `InstantonFloer.Admissible.isFraming_transport_conjugate`: the framings.
* `InstantonFloer.Admissible.hasRelSign_transport_conjugate`: their relative signs.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis FurtherProofs.InstantonKnot.Official
open SingularInstanton (Border)

noncomputable section

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [CompactSpace M] [T2Space M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P Q : BifoldBundle A} {g : BifoldMetric A} {w : Set M}

variable (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (ξ : UnitField g)
  (π : Perturbation A univ w) {L : SpinLift P (univ \ (∅ ∪ w))} {L' : SpinLift Q (univ \ (∅ ∪ w))}
  {α β : FrameOneForm A} (hα : P.IsConnection α) (hβ : Q.IsConnection β) {τ : FrameZeroForm A}
  (hτ : P.IsBundleIso Q τ) (hc : Carries τ α β) (hL : L.IsCompatible L' (univ \ (∅ ∪ w)) τ)
  {b c : Border (FramePairPath A) (FramePairPath A)}
include ho hA hα hβ hτ hc hL

/-- The change of sections intertwines the operators of the two connections. -/
private theorem exists_isSectionChange : ∃ F, IsSectionChange P Q F ∧
    (∀ u ∈ testSections P, endOperator ξ π L' β (F u) = F (endOperator ξ π L α u)) ∧
      ∀ b, IsTestBorder P b → b.transport F F.symm =
        b.transport (conjugate τ) (conjugate fun i x => star (τ i x)) := by
  obtain ⟨F, hF, h1, h2⟩ := exists_isSectionChange_conjugate hτ
  obtain ⟨K, hK⟩ := exists_isSlidingFamily (I := I) ho hA ξ π L hα
  refine ⟨F, hF, fun u hu => ?_, h2⟩
  have h3 := hK.mem_testSections 0 0 hu
  rw [switchedOperator_zero_zero] at h3
  rw [h1 u hu, h1 _ h3]
  exact pathOperator_conjugate_of_carries π ho ξ hτ hL (fun _ => hα) (fun _ => hβ) (fun _ => hc) _
    (testSections_subset hu)

/-- **The framings of a connection** at an isomorphic connection. -/
theorem isFraming_transport_conjugate (hb : IsFraming P (endOperator ξ π L α) b) :
    IsFraming Q (endOperator ξ π L' β)
      (b.transport (conjugate τ) (conjugate fun i x => star (τ i x))) := by
  obtain ⟨F, hF, hD, h⟩ := exists_isSectionChange ho hA ξ π hα hβ hτ hc hL
  exact h b hb.1 ▸ hF.isFraming hD hb

/-- **The relative signs of the framings** of a connection at an isomorphic connection. -/
theorem hasRelSign_transport_conjugate {s : ℤ} (hb : IsFraming P (endOperator ξ π L α) b)
    (hc' : IsFraming P (endOperator ξ π L α) c)
    (hs : HasRelSign P (endOperator ξ π L α) b c s) :
    IsFraming Q (endOperator ξ π L' β)
        (b.transport (conjugate τ) (conjugate fun i x => star (τ i x))) ∧
      IsFraming Q (endOperator ξ π L' β)
        (c.transport (conjugate τ) (conjugate fun i x => star (τ i x))) ∧
      HasRelSign Q (endOperator ξ π L' β)
        (b.transport (conjugate τ) (conjugate fun i x => star (τ i x)))
        (c.transport (conjugate τ) (conjugate fun i x => star (τ i x))) s := by
  obtain ⟨F, hF, hD, h⟩ := exists_isSectionChange ho hA ξ π hα hβ hτ hc hL
  rw [← h b hb.1, ← h c hc'.1]
  exact ⟨hF.isFraming hD hb, hF.isFraming hD hc', hF.hasRelSign hD hb.1 hc'.1 hs⟩

end InstantonFloer.Admissible
