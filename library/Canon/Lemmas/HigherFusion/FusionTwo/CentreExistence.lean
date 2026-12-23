/-
Every monoidal bicategory has a Drinfeld centre.
-/
import Canon.Lemmas.Supplements.FreeLinear.Laws
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Central

/-!
# Existence of the Drinfeld centre

* `Supplements.exists_isDrinfeldCentre`: every monoidal bicategory has a Drinfeld centre, whose
  objects and 1-morphisms are the half-braided objects and their 1-morphisms.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FurtherProofs.EmergentFermions

namespace Supplements

/-- **Every monoidal bicategory has a Drinfeld centre.**  Its objects are the half-braided objects
and its 1-morphisms those of half-braided objects. -/
theorem exists_isDrinfeldCentre {M : Type u} [Bicategory.{w, v} M] (C : MonoidalBicategory M) :
    ∃ (Z : Type max u v w) (_ : Bicategory.{w, max u v w} Z) (MZ : MonoidalBicategory Z)
      (Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
        MZ.tensorUnit MZ.twoUnitors)
      (K : CentralHomomorphism Br C), K.IsDrinfeldCentre ∧
        (fun b => (⟨K.obj b, K.halfBraiding b⟩ : Σ a, TwoHalfBraiding C a)).Bijective ∧
        ∀ b b', (K.lift b b').obj.Bijective :=
  ⟨_, _, (centreLaws C).monoidal, (centreLaws C).braided, (centreLaws C).central,
    (centreLaws C).isDrinfeldCentre_central,
    ⟨fun X Y h => by cases X; cases Y; cases h; rfl, fun X => ⟨⟨X.1, X.2⟩, rfl⟩⟩,
    fun _ _ => Function.bijective_id⟩

end Supplements
