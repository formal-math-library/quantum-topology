import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.InitialOverEdge
import Canon.Lemmas.InfinityCat.Stable.SquareColimit
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence

/-!
# Initial extensions of equivalent diagrams are equivalent

Two initial extensions along an inclusion whose restrictions are naturally equivalent are
naturally equivalent: the invertible edge between the restrictions lifts.  So pushout squares
with naturally equivalent spans are naturally equivalent.

## Main results

* `InfinityCat.IsInitialExtension.areNaturallyEquivalent`.
* `InfinityCat.areNaturallyEquivalent_of_isPushoutSquare`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {A B C : SSet.{u}} [Quasicategory C]

/-- Initial extensions of naturally equivalent diagrams are naturally equivalent. -/
theorem IsInitialExtension.areNaturallyEquivalent {j : A ⟶ B} {z z' : B ⟶ C}
    (hz : IsInitialExtension j z) (hz' : IsInitialExtension j z')
    (h : AreNaturallyEquivalent (j ≫ z) (j ≫ z')) : AreNaturallyEquivalent z z' := by
  obtain ⟨b, hb⟩ := h.exists_invertible_edge
  obtain ⟨I⟩ := hb
  obtain ⟨E, -, ⟨J⟩⟩ := IsInitialOver.exists_invertible_lift hz hz'
    (b.ofEq (pre_app_homVertexEquiv _ _).symm (pre_app_homVertexEquiv _ _).symm) (I.ofEq rfl)
  have hv : ∀ w : B ⟶ C, homVertexEquiv B C w = MapEdge.mapVertex w := fun w =>
    Functor.functorHom_ext fun _ _ => rfl
  let E' : Edge (X := (ihom B).obj C) (MapEdge.mapVertex z) (MapEdge.mapVertex z') :=
    E.ofEq (hv z) (hv z')
  have : IsIso (Truncated.HomotopyCategory.homMk E'.toTruncated) :=
    isIso_homMk_of_invStruct (J.ofEq rfl)
  exact areNaturallyEquivalent_of_iso (@asIso _ _ _ _ _ this)

/-- Pushout squares with naturally equivalent spans are naturally equivalent. -/
theorem areNaturallyEquivalent_of_isPushoutSquare {z z' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (h : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (h' : IsPushoutSquare ((unitSquareTriangle 0 1).map z') ((unitSquareTriangle 1 0).map z'))
    (e : AreNaturallyEquivalent (squareSpan.ι ≫ z) (squareSpan.ι ≫ z')) :
    AreNaturallyEquivalent z z' :=
  IsInitialExtension.areNaturallyEquivalent (isInitialExtension_squareSpan_of_isPushoutSquare z h)
    (isInitialExtension_squareSpan_of_isPushoutSquare z' h') e

end InfinityCat
