/-
The determinant lines of the operators over the cylinder on a closed bifold have two orientations.
-/
import Canon.Lemmas.InstantonFloer.Admissible.DetOrientations
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.EndOperators

/-!
# Determinant lines over the cylinder on a closed bifold

The relative signs of framings of the orientation operators do not depend on the small weight.  So
the determinant line of each of these operators has two orientations.

## Main results

* `FurtherProofs.Orbifold.Official.IsSlidingFamily.exists_hasRelSign`: relative signs.
* `FurtherProofs.Orbifold.Official.IsSlidingFamily.card_detOrientation`: two orientations.
* `FurtherProofs.Orbifold.Official.card_detOrientation_endOperator`: the operators of connections.
-/

open scoped Manifold ContDiff
open Set Manifold UniformSpace InstantonWeb
open InstantonFloer.Admissible (DetOrientation FramePairPath HasRelSign IsFraming UnitField
  endOperator)
open FurtherProofs.InstantonKnot.Official (switchedOperator_zero_zero)
open SingularInstanton (Border)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Coord 3) H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M] [T2Space M]
  {g : BifoldMetric A} {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}

namespace IsSlidingFamily

variable {B : FrameOneForm A} {hB : P.IsConnection B}
  {K : C(EReal × EReal, Completion (SmoothPair g ho hA hB) →L[ℝ]
    Completion (SmoothPair g ho hA hB))}
  {D : EReal → EReal → FramePairPath A → FramePairPath A}
  (h : IsSlidingFamily g ho hA hB K D) (p q : EReal)

include h

/-- **Relative signs** of framings are the same for all small weights. -/
theorem exists_hasRelSign {b c : Border (FramePairPath A) (FramePairPath A)}
    (hb : IsFraming P (D p q) b) (hc : IsFraming P (D p q) c) :
    ∃ s : ℤ, IsUnit s ∧ HasRelSign P (D p q) b c s := by
  have h1 := h.eventually_relSign_eq.mono fun δ h2 => h2 p q hb.1 hc.1
  obtain ⟨δ, h2, ⟨⟨E, hE, hl⟩, F, hF⟩, h3, h4⟩ :=
    (h1.and ((h.eventually_isLinearOn p q).and (hb.2.and hc.2))).exists
  rw [← hE, ← hF] at h2 h3 h4
  exact ⟨_, h2 ▸ SingularInstanton.isUnit_relSign hl h3 h4, h1⟩

/-- **The determinant line** of each operator has two orientations. -/
theorem card_detOrientation : Nat.card (DetOrientation P (D p q)) = 2 := by
  obtain ⟨b, hb⟩ := h.exists_isFraming p q
  refine DetOrientation.card_eq_two (h.eventually_isLinearOn p q) hb fun c hc => ?_
  obtain ⟨s, hs, h1⟩ := h.exists_hasRelSign p q hb hc
  obtain rfl | rfl := Int.isUnit_iff.1 hs
  exacts [.inl h1, .inr h1]

end IsSlidingFamily

variable (ho hA)

include ho hA

/-- **The determinant line** of the operator of a connection has two orientations. -/
theorem card_detOrientation_endOperator (ξ : UnitField g) {w : Set M}
    (π : InstantonWeb.Perturbation A univ w) (L : SpinLift P (univ \ (S ∪ w))) {α : FrameOneForm A}
    (hα : P.IsConnection α) : Nat.card (DetOrientation P (endOperator ξ π L α)) = 2 := by
  rw [← switchedOperator_zero_zero]
  exact (exists_isSlidingFamily ho hA ξ π L hα).choose_spec.card_detOrientation 0 0

end FurtherProofs.Orbifold.Official
