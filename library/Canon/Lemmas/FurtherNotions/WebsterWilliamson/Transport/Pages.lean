import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Transport.ConstantDirect
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Twist.SecondPage

/-!
# Direct images and the pages of the chromatographic spectral sequence

Let `f` be a map `h`, over whose target the source is fibrewise contractible, followed by a proper
map, and let `f` commute with Frobenius maps. For complexes that are inverse images along `h`, the
pages for preimages of closed subsets are the pages of the direct image for these subsets. If `h`
itself commutes with Frobenius maps, the pages of the constant sheaf of its source are those of the
constant sheaf of its target.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_secondPage_iso`
* `FurtherNotions.WebsterWilliamson.nonempty_secondPage_constant_iso`
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal
open StatementNotions.WebsterWilliamson WebsterWilliamson WebsterWilliamson.FrobeniusSheaf

noncomputable section

namespace FurtherNotions.WebsterWilliamson

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard

variable {X Y I : TopCat.{0}} {φ : X ⟶ X} {ψ : Y ⟶ Y} {χ : I ⟶ I} {h : X ⟶ I} {b : I ⟶ Y}
  {f : X ⟶ Y}

/-- The constant sheaf is an inverse image. -/
theorem essImage_constant : (inverseImagePlus ℂ h).essImage
    ((forgetPlus φ).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant φ))) :=
  (exists_forgetPlus_constant_iso φ).elim fun c _ ↦ ⟨_, ⟨pullConstantIso h ≪≫ c.symm⟩⟩

/-- The second page of a direct image, for complexes that are inverse images along the first of two
maps. -/
theorem nonempty_secondPage_iso [T2Space I] (w : h ≫ b = f) (hf : φ ≫ f = f ≫ ψ)
    (hl : PreservesLocal ℂ h) (hh : IsIso (directImageAdjunction ℂ h).unit) (hb : IsClosedMap b)
    (hc : ∀ y, IsCompact (b ⁻¹' {y})) (L : List (InvariantClosed ψ × Bool))
    {E : DerivedCategory.Plus (FrobeniusSheaf φ)}
    (hE : (inverseImagePlus ℂ h).essImage ((forgetPlus φ).obj E)) (i r l : ℤ) :
    Nonempty (secondPage (L.map fun Z ↦ (preimageClosed f hf Z.1, Z.2)) E i r l ≅
      secondPage L ((directPlus f hf).obj E) i r l) := by
  subst w
  exact (nonempty_localComplex_iso hf hl hh hb hc L hE).elim fun e ↦
    ⟨(HomologicalComplex.homologyMapIso (((hypercohomology ψ i ⋙
      weightPart r).mapHomologicalComplex _).mapIso e ≪≫
        (NatIso.mapHomologicalComplex (Functor.isoWhiskerRight
          (hypercohomologyDirectImageIso (h ≫ b) hf i) (weightPart r)) _).app _) (-l)).symm⟩

/-- The second page of the constant sheaf of a space that is fibrewise contractible over another
one. -/
theorem nonempty_secondPage_constant_iso [T2Space I] (hf : φ ≫ h = h ≫ χ) (hl : PreservesLocal ℂ h)
    (hh : IsIso (directImageAdjunction ℂ h).unit) (L : List (InvariantClosed χ × Bool))
    (i r l : ℤ) : Nonempty (secondPage (L.map fun Z ↦ (preimageClosed h hf Z.1, Z.2))
        ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant φ)) i r l ≅
      secondPage L ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant χ)) i r l) :=
  (nonempty_secondPage_iso (Category.comp_id h) hf hl hh IsClosedMap.id
    (fun _ ↦ isCompact_singleton) L essImage_constant i r l).elim fun e ↦
      (nonempty_directPlus_constant_iso h hf hh).elim fun e' ↦ ⟨e ≪≫ secondPageIso L e' i r l⟩

end FurtherNotions.WebsterWilliamson
