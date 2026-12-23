/-
The orientations of the determinant lines of conjugate operators over a cylinder.
-/
import Canon.InstantonFloer.Admissible.Orientation.DeterminantLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.SectionChange

/-!
# Orientations of determinant lines

A change of sections over the cylinder on a closed 3-manifold which intertwines two operators
carries the orientations of the determinant line of one to those of the other.

## Main definition

* `FurtherProofs.InstantonKnot.Official.IsSectionChange.detOrientationEquiv`: the orientations.

## Main result

* `FurtherProofs.InstantonKnot.Official.IsSectionChange.isGivenBy_detOrientationEquiv_iff`: the
  framings that give them.
-/

open InstantonWeb InstantonFloer.Admissible
open SingularInstanton (Border)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P Q : BifoldBundle A} {b : Border (ℝ → FramePair A) (ℝ → FramePair A)}

/-- A border carried forth and back. -/
theorem transport_symm (F : (ℝ → FramePair A) ≃ₗ[ℝ] ℝ → FramePair A)
    (b : Border (ℝ → FramePair A) (ℝ → FramePair A)) :
    (b.transport F F.symm).transport F.symm F = b := by
  obtain ⟨m, n, ψ, q, N⟩ := b
  simp only [Border.transport, F.symm_apply_apply]
  rfl

namespace IsSectionChange

variable [CompactSpace M] {F : (ℝ → FramePair A) ≃ₗ[ℝ] ℝ → FramePair A}
  (h : IsSectionChange P Q F) {D D' : (ℝ → FramePair A) → ℝ → FramePair A}
  (hD : ∀ u ∈ testSections P, D' (F u) = F (D u))

include h hD

/-- **A change of sections carries orientations along.** -/
def detOrientationEquiv : DetOrientation P D ≃ DetOrientation Q D' :=
  Quot.congr
    { toFun := fun b => ⟨b.1.transport F F.symm, h.isFraming hD b.2⟩
      invFun := fun b => ⟨b.1.transport F.symm F, h.symm.isFraming (h.intertwines_symm hD) b.2⟩
      left_inv := fun b => Subtype.ext (transport_symm F b.1)
      right_inv := fun b => Subtype.ext (transport_symm F.symm b.1) }
    fun b c => ⟨h.hasRelSign hD b.2.1 c.2.1, fun hs => by
      have h1 := h.symm.hasRelSign (h.intertwines_symm hD) (h.isFraming hD b.2).1
        (h.isFraming hD c.2).1 hs
      exact transport_symm F b.1 ▸ transport_symm F c.1 ▸ h1⟩

theorem isGivenBy_detOrientationEquiv_iff {o : DetOrientation P D} :
    (h.detOrientationEquiv hD o).IsGivenBy (b.transport F F.symm) ↔ o.IsGivenBy b :=
  ⟨fun ⟨h1, h2⟩ => ⟨transport_symm F b ▸ h.symm.isFraming (h.intertwines_symm hD) h1,
    (h.detOrientationEquiv hD).injective h2⟩,
    fun ⟨h1, h2⟩ => ⟨h.isFraming hD h1, congrArg (h.detOrientationEquiv hD) h2⟩⟩

end IsSectionChange

end FurtherProofs.InstantonKnot.Official
