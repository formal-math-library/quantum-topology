import Canon.FactorizationHomology.SurfaceExcision.Proofs

/-!
# The properties of excision and factorization homology functors

`FactorizationHomology.Bridge.HasExcisionProperties` collects the three properties of the excision
theorem for surfaces.  For the functors that are left Kan extended from the disks they are the
same as being a factorization homology functor, and every symmetric monoidal functor that has them
agrees with factorization homology on the finitary surfaces.

## Main results

* `Published2.Links.FactorizationHomology.hasExcisionProperties_iff`: for symmetric monoidal
  functors that are left Kan extended from the disks the two notions agree.
* `Published2.Links.FactorizationHomology.areNaturallyEquivalentOver_finitary`: a symmetric
  monoidal functor with the three properties is factorization homology on the finitary surfaces.
-/

universe u

open CategoryTheory SSet InfinityCat
open FactorizationHomology FactorizationHomology.Bridge

namespace Published2.Links.FactorizationHomology

variable {s : Bool} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]
  {A : (Disk2Op.{u} s false : SSet.{u + 1}) ⟶ V} {G : (Mfld2Op.{u} s).1 ⟶ V}

/-- A factorization homology functor has the three properties of excision. -/
theorem hasExcisionProperties
    (hG : IsSurfaceFactorizationHomologyFunctor.{u, u} s false q A G) :
    HasExcisionProperties s q A G :=
  hasExcisionProperties_of_independence hG (areNaturallyEquivalentOver_preimage_coordinates hG)

/-- A symmetric monoidal functor on surfaces that is left Kan extended from the disks has the
three properties of excision for the coefficients `A` exactly when it is a factorization homology
functor with coefficients in `A`. -/
theorem hasExcisionProperties_iff (hG : IsSymMonFunctor (Mfld2Op.{u} s).2 q G)
    (hG' : IsLeftKanExtendedFromDisk2.{u, u} s false q G) :
    HasExcisionProperties s q A G ↔
      IsSurfaceFactorizationHomologyFunctor.{u, u} s false q A G :=
  ⟨fun h ↦ ⟨hG, hG', h.1.1⟩, hasExcisionProperties⟩

/-- Let the target be compatible with small colimits and `A` an algebra over the disks.  A
symmetric monoidal functor on surfaces with the three properties of excision is equivalent, on the
finitary surfaces, to every factorization homology functor with coefficients in `A`. -/
theorem areNaturallyEquivalentOver_finitary
    (hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q)
    (hA : IsDiskAlgebra s false q A) (hG : IsSymMonFunctor (Mfld2Op.{u} s).2 q G)
    (h : HasExcisionProperties s q A G) {F : (Mfld2Op.{u} s).1 ⟶ V}
    (hF : IsSurfaceFactorizationHomologyFunctor.{u, u} s false q A F) :
    AreNaturallyEquivalentOver q ((Mfld2Op.finitary.{u} s).ι ≫ G)
      ((Mfld2Op.finitary.{u} s).ι ≫ F) :=
  ((surface_factorizationHomology_excision_proved s q hV A hA).2 F hF).2 G hG h

end Published2.Links.FactorizationHomology
