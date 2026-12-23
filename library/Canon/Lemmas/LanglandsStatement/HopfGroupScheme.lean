import Canon.LanglandsStatement.SatakeFunctor.DiscSections.HopfGroup

/-!
# The structure maps of the group scheme of a Hopf algebra

## Main results

* `LanglandsStatement.hopfGroupScheme_structure`: the multiplication, the unit and the inverse are
  the spectra of the comultiplication, the counit and the antipode.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonObj GrpObj

universe u

/-- **The group scheme of a Hopf algebra** is its spectrum, and the multiplication, the unit and the
inverse are the spectra of the comultiplication, the counit and the antipode. -/
theorem LanglandsStatement.hopfGroupScheme_structure (R H : Type u) [CommRing R] [CommRing H]
    [HopfAlgebra R H] :
    (hopfGroupScheme R H).X.left = Spec (CommRingCat.of H) ∧
      μ[(hopfGroupScheme R H).X].left = (pullbackSpecIso R H H).hom ≫
        Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom R H).toRingHom) ∧
      η[(hopfGroupScheme R H).X].left =
        Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom R H).toRingHom) ∧
      ι[(hopfGroupScheme R H).X].left =
        Spec.map (CommRingCat.ofHom (HopfAlgebra.antipodeAlgHom R H).toRingHom) :=
  ⟨rfl, rfl, rfl, rfl⟩
