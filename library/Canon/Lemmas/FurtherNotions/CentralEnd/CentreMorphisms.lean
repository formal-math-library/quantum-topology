import Canon.Lemmas.FurtherNotions.CentralEnd.DrinfeldCentre

/-!
# Morphisms of central endomorphisms are 2-morphisms of the Drinfeld centre

A 2-morphism between two endomorphisms of the unit of the Drinfeld centre is a 2-morphism between
the underlying endomorphisms of the unit that commutes with the half-braidings.  So it is a morphism
of central endomorphisms.

## Main results

* `FurtherNotions.CentralEnd.exists_bijective_hom`
-/

universe w w₁ v₁ u₁ u

open CategoryTheory Bicategory HigherFusion

namespace FurtherNotions.CentralEnd

variable {k : Type w} [Field k] {ι : Type} [Subsingleton ι] {D : LinearGrayCat.{w, u} k ι} {i : ι}
  {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}

/-- **Morphisms of central endomorphisms are 2-morphisms of the Drinfeld centre.**  For a linear
Gray category with one object and every Drinfeld centre of its monoidal 2-category, the
endomorphisms of the unit of the centre give all central endomorphisms up to isomorphism, and the
2-morphisms between two of them are exactly the morphisms of the central endomorphisms, with the
same 2-morphisms beneath them. -/
theorem exists_bijective_hom (K : CentralHomomorphism Br (D.monoidalBicategory i))
    (hK : K.IsDrinfeldCentre) :
    ∃ Φ : EndMonoidal MZ.tensorUnit.unit ⥤ D.CentralEnd, Φ.EssSurj ∧
      (∀ F G : EndMonoidal MZ.tensorUnit.unit, Function.Bijective fun η : F ⟶ G =>
        (Φ.map η : LinearGrayCat.CentralEnd.Hom (Φ.obj F) (Φ.obj G))) ∧
      Φ ⋙ LinearGrayCat.CentralEnd.eval i =
        FurtherNotions.FusionTwo.unitFunctor K.toMonoidalHomomorphism := by
  obtain ⟨Φ, -, _, hΦ⟩ := exists_braided_equivalence K hK
  exact ⟨Φ, inferInstance, fun F G => ⟨Φ.map_injective, Φ.map_surjective⟩, hΦ⟩

end FurtherNotions.CentralEnd
