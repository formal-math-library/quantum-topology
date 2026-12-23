import Canon.Bridge.Proofs.InfinityCat.PathObjectLocalization
import Canon.Lemmas.InfinityCat.SpacesInvertible
import Canon.Lemmas.SSet.ComponentSubcomplex
import Canon.Lemmas.SimplicialPresheaf.HomotopyFunctionComplex.Right

/-!
# Spaces are the localisation of Kan complexes

The simplicial category of Kan complexes has powers by simplices.  So the infinity-category of
spaces, its coherent nerve, is the localisation of the category of Kan complexes at the homotopy
equivalences (Lurie, *Higher algebra*, 1.3.4.7).

## Main definition and result

* `InfinityCat.kanPowers`: the powers.
* `InfinityCat.isLocalizationAt_ofNerve_kan`: the localisation.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet CoherentNerve
open SSet.MappingSpace (flipEquiv)
open FurtherNotions.HomotopyFunctionComplex (constantFamily isWeakEquivalence_constantFamily)

noncomputable section

namespace InfinityCat

/-- The powers of Kan complexes by the simplices. -/
def kanPowers : Powers Kan.{u} where
  pow X m := ⟨(SSet.stdSimplex.obj m).functorHom X.obj,
    have := X.property
    inferInstanceAs (KanComplex ((ihom (SSet.stdSimplex.obj m)).obj X.obj))⟩
  ev _ _ := SSet.yonedaEquiv (flipEquiv _ _ _ (𝟙 _))
  bijective X Y m := SSet.yonedaEquiv.bijective.comp
    ((flipEquiv (SSet.stdSimplex.obj m) Y.obj X.obj).bijective.comp
      (ObjectProperty.fullyFaithfulι _).homEquiv.bijective)

/-- The diagonals of the powers consist of the constant families. -/
theorem kanPowers_diag (X : Kan.{u}) (m : SimplexCategory) :
    kanPowers.diag X m = ObjectProperty.homMk (constantFamily (SSet.stdSimplex.obj m) X.obj) := by
  refine kanPowers.hom_ext ((kanPowers.lift_ev _).trans (Functor.functorHom_ext fun c θ => ?_))
  ext x
  exact (Functor.map_id_apply X.obj _ x).symm

/-- The projections of the powers are homotopy equivalences. -/
theorem isHomotopyEquivalence_kanPowers_proj (X : Kan.{u}) (m : SimplexCategory)
    (t : Fin (m.len + 1)) : IsHomotopyEquivalence (kanPowers.proj X m t).hom := by
  have := X.property
  have := (kanPowers.pow X m).property
  refine isHomotopyEquivalence_of_isWeakEquivalence (HigherCat.IsWeakEquivalence.of_comp_left
    (f := (kanPowers.diag X m).hom) ?_ ?_)
  · rw [kanPowers_diag]
    exact isWeakEquivalence_constantFamily m.len X.obj
  · exact (congrArg (fun f => HigherCat.IsWeakEquivalence f.hom)
      (kanPowers.diag_proj X m t)).mpr (HigherCat.isWeakEquivalence_id _)

/-- **Spaces are the localisation of Kan complexes** at the homotopy equivalences. -/
theorem isLocalizationAt_ofNerve_kan :
    IsLocalizationAt (nerveEdges (A := Kan.{u}) fun _ _ f => IsHomotopyEquivalence f.hom)
      (ofNerve Kan.{u}) :=
  have : (SimplicialNerve Kan.{u}).Quasicategory := SSet.quasicategory_infinityCategoryOfSpaces
  isLocalizationAt_ofNerve_of_powers kanPowers (fun _ _ f => IsHomotopyEquivalence f.hom)
    isHomotopyEquivalence_kanPowers_proj fun _ _ f hf =>
      CobordismGeneral.Localisation.isInvertibleEdge_mk' (isInvertibleEdge_ofNerve f hf)

end InfinityCat

end
