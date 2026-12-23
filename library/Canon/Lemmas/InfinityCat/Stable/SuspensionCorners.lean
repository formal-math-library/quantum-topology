import Canon.InfinityCat.TStructure
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner
import Canon.Lemmas.InfinityCat.Stable.SuspensionTarget
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy

/-!
# Suspensions determine and are determined by their sources

In a stable infinity-category a suspension square is determined by either of its nontrivial
corners, so two suspensions have isomorphic ends exactly when they have isomorphic sources.

See more: Lurie, *Higher algebra*, Proposition 1.4.2.24.

## Main results

* `InfinityCat.nonempty_iso_iff_of_isSuspension`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}}

/-- In a stable infinity-category suspensions are isomorphic exactly when the suspended objects
are. -/
theorem nonempty_iso_iff_of_isSuspension (hC : IsStableCategory C) {x y x' y' : C _⦋0⦌}
    (h : IsSuspension C x y) (h' : IsSuspension C x' y') :
    Nonempty (hoObj x ≅ hoObj x') ↔ Nonempty (hoObj y ≅ hoObj y') := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  obtain ⟨F', hF', rfl, rfl⟩ := h'
  have key : ∀ a b : Fin 2,
      IsEquivalence ((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex a b)) →
        (Nonempty (hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨F, hF⟩ ≅
            hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨F', hF'⟩) ↔
          Nonempty (hoObj (squareCorner C F a b) ≅ hoObj (squareCorner C F' a b))) := by
    intro a b he
    have := isEquivalence_hoFunctor_map he
    let Φ := (hoFunctor.map ((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex a b))).toFunctor
    have e : ∀ (G : _) (hG : G ∈ (suspensionDiagrams C).obj (op ⦋0⦌)),
        Φ.obj (hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨G, hG⟩) =
          hoObj (squareCorner C G a b) :=
      fun G _ => congrArg hoObj (evalAt_app_eq_homOfVertex_app G (unitSquareVertex a b))
    exact ⟨fun ⟨i⟩ => ⟨eqToIso (e F hF).symm ≪≫ Φ.mapIso i ≪≫ eqToIso (e F' hF')⟩,
      fun ⟨i⟩ => ⟨Φ.preimageIso (eqToIso (e F hF) ≪≫ i ≪≫ eqToIso (e F' hF').symm)⟩⟩
  exact (key 0 0 (isEquivalence_suspensionFirstCorner_of_stable hC)).symm.trans
    (key 1 1 (isEquivalence_suspensionLastCorner hC))

end InfinityCat
