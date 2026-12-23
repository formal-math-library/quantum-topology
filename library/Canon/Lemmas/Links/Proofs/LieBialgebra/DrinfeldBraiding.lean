import Canon.Lemmas.Links.Proofs.LieBialgebra.Braiding
import Canon.Lemmas.Links.Proofs.LieBialgebra.DimoduleTensor
import Canon.Lemmas.Links.Proofs.LieBialgebra.DrinfeldCategory
import Canon.Published.LieBialgebra.Braiding

/-!
# The braiding of the Drinfeld category in two versions

The category `LieBialgebra.FormalDimod` of a Lie bialgebra is isomorphic to the category
`Published.LieBialgebra.DrinfeldCategory` of the Lie bialgebra with the opposite cobracket. The
isomorphism carries tensor products of objects to tensor products, and the braiding to the braiding.

## Main results

* `Published.Links.DrinfeldCategory.obj_tensorObj`: the tensor products of objects.
* `Published.Links.DrinfeldCategory.mapIso_braiding`: the braidings.
-/

open CategoryTheory MonoidalCategory TensorProduct LieBialgebra

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace Published.Links.DrinfeldCategory

open Published.LieBialgebra Published.Links.DrinfeldYetter

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {L : LieBialgebra k g} {Φ : UnitAssociator k}

/-- The tensor product of two objects is the same in both categories. -/
theorem obj_tensorObj (X Y : DrinfeldCategory.{max u w} (opposite L)) :
    (functor.{u, v, w} L Φ).obj (X.tensorObj Y) =
      (functor L Φ).obj X ⊗ (functor L Φ).obj Y :=
  congrArg (FormalDimod.mk _) (DimoduleTensor.equiv_tensor X.str Y.str)

/-- Equal structures on the same modules do not change the series of a morphism. -/
theorem hom_eqToHom_comp {V W : FormalHom.SeriesModule.{u, w} k} {a a' : Dimodule L V.carrier}
    {b b' : Dimodule L W.carrier} (h : a = a') (h' : b' = b)
    (f : FormalDimod.mk (Φ := Φ) V a' ⟶ FormalDimod.mk W b') :
    FormalDimod.Hom.hom (eqToHom (congrArg (FormalDimod.mk V) h) ≫ f ≫
      eqToHom (congrArg (FormalDimod.mk W) h')) = f.hom := by
  subst h h'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **The braiding.** The braidings `LieBialgebra.FormalDimod.braiding` and
`Published.LieBialgebra.DrinfeldCategory.braiding` have the same series of linear maps. -/
theorem braiding_series (X Y : DrinfeldCategory.{max u w} (opposite L)) :
    (FormalDimod.braiding ((functor.{u, v, w} L Φ).obj X) ((functor L Φ).obj Y)).hom.hom.series =
      DrinfeldCategory.Hom.coeff (X.braiding Y).hom :=
  (braidHom_eq X.str Y.str).symm

/-- **The braiding.** The isomorphism of the Drinfeld categories carries
`Published.LieBialgebra.DrinfeldCategory.braiding` to `LieBialgebra.FormalDimod.braiding`. -/
theorem mapIso_braiding (X Y : DrinfeldCategory.{max u w} (opposite L)) :
    (functor.{u, v, w} L Φ).mapIso (X.braiding Y) =
      eqToIso (obj_tensorObj X Y) ≪≫
        FormalDimod.braiding ((functor L Φ).obj X) ((functor L Φ).obj Y) ≪≫
          eqToIso (obj_tensorObj Y X).symm := by
  refine Iso.ext (FormalDimod.hom_ext ?_)
  refine (FormalHom.SeriesModule.hom_ext (braiding_series X Y).symm).trans ?_
  exact (hom_eqToHom_comp (DimoduleTensor.equiv_tensor X.str Y.str)
    (DimoduleTensor.equiv_tensor Y.str X.str).symm _).symm

end Published.Links.DrinfeldCategory
