/-
Families of maps of nerves as maps to the simplicial set of homotopy coherent diagrams.
-/
import Canon.Lemmas.Links3.Proofs.CobordismGeneral.CoherentDiagrams
import Canon.Lemmas.Links3.Proofs.CobordismGeneral.CoherentFunctorOfNerve
import Canon.Published3.HomotopyCoherent.DiagramFamily

/-!
# Families of homotopy coherent diagrams

In the proofs a family of maps from the nerve of a category to the coherent nerve of the diagrams of
simplicial sets on `I`, parametrised by a simplicial set `X`, gives a map from `X` to the simplicial
set of coherent diagrams.  It is the official map, when diagrams of simplicial sets are read as
simplicial objects in the functors from `I` to sets.

## Main results

* `Published3.Links.CoherentFunctor.toCoherentDiagrams_comp_diagramsIso`: the two maps agree.
-/

open CategoryTheory MonoidalCategory SimplicialCategory

namespace Published3.Links.CoherentFunctor

open CobordismGeneral.Localisation (bigNerve)
open CobordismGeneral.CoherentLimits (simplexPairing)
open CobordismGeneral.Models (SpaceDiagram)

variable {J I : Type} [SmallCategory J] [SmallCategory I] {X : SSet.{1}}

/-- A simplex of the product of the nerve of `J` with `X`, in the universe of the proofs. -/
def simplexPair {q : SimplexCategoryᵒᵖ} (x : ((SSet.uliftFunctor.{1}.obj (nerve J)) ⊗ X).obj q) :
    (bigNerve.{0} J ⊗ X).obj q :=
  ((x.1.down ⋙ AsSmall.up, x.2) : (bigNerve.{0} J).obj q × X.obj q)

/-- A family of maps from the nerve of `J` to the coherent nerve of the diagrams of simplicial sets,
as a family of maps to the coherent nerve of the simplicial objects. -/
noncomputable def officialFamily (h : bigNerve.{0} J ⊗ X ⟶ SimplicialNerve (SpaceDiagram I)) :
    NerveFamily J (SimplicialObject (I ⥤ Type)) X where
  app q := ↾fun x =>
    ⟨EnrichedFunctor.comp SSet (h.app q (simplexPair (J := J) (X := X) x)) diagramFunctor⟩
  naturality q q' θ := by
    ext x
    exact congrArg (fun F => ULift.up (EnrichedFunctor.comp SSet F diagramFunctor))
      (NatTrans.naturality_apply h θ (simplexPair (J := J) (X := X) x))

/-- **The map to the simplicial set of coherent diagrams** that a family of maps of nerves gives is
the official one. -/
theorem toCoherentDiagrams_comp_diagramsIso
    (h : bigNerve.{0} J ⊗ X ⟶ SimplicialNerve (SpaceDiagram I)) :
    CobordismGeneral.CoherentLimits.toCoherentDiagrams h ≫ (diagramsIso J I).hom =
      toCoherentDiagrams (officialFamily h) := by
  ext q x
  exact equiv_ofNerve (simplexPairing J x ≫ h)

end Published3.Links.CoherentFunctor
