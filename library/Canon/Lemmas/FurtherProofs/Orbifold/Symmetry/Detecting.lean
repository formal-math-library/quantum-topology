/-
Symmetries of closed three-orbifolds for which invariant perturbations detect one-forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Detects

/-!
# Symmetries with enough invariant perturbations

Regular data on a bordism which a group keeps exist if there are enough slice terms which commute
with the group at its ends.  This is so for finite groups, and without a group.

## Main definition

* `FurtherProofs.Orbifold.SliceDatum.Symmetries.Detects u`: there are enough slice terms which
  commute with the symmetries `u`.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.Symmetries.detects_of_areClosed`: finite groups.
* `FurtherProofs.Orbifold.SliceDatum.Symmetries.detects_of_isEmpty`: no symmetries.
-/

open scoped Manifold

namespace FurtherProofs.Orbifold.SliceDatum.Symmetries

variable {Γ : Type*}

/-- Countably many slice terms which commute with the symmetries detect the coclosed one-forms at
the irreducible connections that only the gauge transformations among the symmetries keep. -/
def Detects {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {N : SliceDatum J} (u : N.Symmetries Γ) : Prop :=
  ∃ 𝓣 : Set (SliceTerm N.bundle), 𝓣.Countable ∧ (∀ S ∈ 𝓣, ∀ g, (u.isTurn g).Keeps S.toFun) ∧
    ∀ a, N.bundle.IsConnection a → (∀ ψ, N.bundle.IsTest ψ → N.bundle.covForm a ψ = 0 → ψ = 0) →
      (∀ g, N.bundle.IsGaugeEquivalent ((u.isTurn g).carry a) a → (u.isTurn g).IsInner) →
        SliceTerm.DetectsAt 𝓣 a

variable {N : SliceDatum (𝓡 3)} (u : N.Symmetries Γ)

/-- **Finite groups of symmetries.** -/
theorem detects_of_areClosed [ConnectedSpace N.Slice] [Finite Γ]
    (hN : IsSlight (𝓡 3) (OrbifoldSpace.regular : Set (OrbifoldSpace.Cover (𝓡 3) N.Slice))ᶜ)
    (hu : N.bundle.AreClosed u.turn) : u.Detects :=
  (exists_keeps_detectsAt hN u.isTurn hu).imp fun _ h => ⟨h.1, fun S hS => (h.2.1 S hS).2, h.2.2⟩

/-- **No symmetries.** -/
theorem detects_of_isEmpty [IsEmpty Γ]
    (hN : ∃ 𝓣 : Set (SliceTerm N.bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣) : u.Detects :=
  hN.imp fun _ h => ⟨h.1, fun _ _ g => isEmptyElim g, fun a ha h0 _ => h.2 a ha h0⟩

end FurtherProofs.Orbifold.SliceDatum.Symmetries
