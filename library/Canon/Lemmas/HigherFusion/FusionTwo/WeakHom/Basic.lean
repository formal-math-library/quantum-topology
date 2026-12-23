import Canon.HigherFusion.FusionTwo.Classification.Multifusion
import Canon.Lemmas.Bicategory.ConjugateSquare
import Canon.Lemmas.Supplements.DrinfeldCentre.OverUnit
import Canon.Lemmas.FurtherNotions.CentralEnd.UnitCells
import Canon.Lemmas.FurtherNotions.FusionTwo.CentrePoints

/-!
# Compatible monoidal equivalences that are weak

Let `X` and `Y` be multifusion 2-categories whose centres are identified with a braided functor
`π : E ⥤ F`.  A compatible monoidal equivalence from `X` to `Y` is a monoidal 2-functor, respecting
composites and tensor products up to coherent equivalence, whose underlying 2-functor is an
equivalence, with monoidal isomorphisms that identify its effect on the images of `E` and `F`.  It
respects the half-braidings of the images of `E`, and the isomorphisms agree along `π`.

Such equivalences are compared by monoidal transformations whose components are equivalences and
which commute with the isomorphisms.

## Main definitions

* `HigherFusion.LinearGrayCat.weakEndMap H`: a monoidal 2-functor on the endomorphisms of the units.
* `HigherFusion.LinearGrayCat.Carries`: images of central endomorphisms.
* `HigherFusion.IdentifiedMultifusion.WeakHom X Y`: weak compatible monoidal equivalences.
* `HigherFusion.IdentifiedMultifusion.WeakHom.Equivalence H K`: equivalences between them.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory

noncomputable section

namespace HigherFusion

variable {k : Type w} [Field k]

namespace LinearGrayCat

variable {C D : LinearGrayCat.{w, u} k (Fin 1)}
  (H K : MonoidalHomomorphism (C.monoidalBicategory 0) (D.monoidalBicategory 0))

/-- The functor that a monoidal 2-functor `H` induces on the endomorphisms of the units: the image
under `H`, conjugated by the comparison of the units. -/
def weakEndMap : C.EndUnit 0 ⥤ D.EndUnit 0 :=
  FurtherNotions.FusionTwo.unitFunctor H

instance : (weakEndMap H).Monoidal :=
  inferInstanceAs (H.toPseudofunctor.endFunctor _ ⋙ H.ι.endFunctor).Monoidal

/-- A monoidal 2-functor `H` *carries* the central endomorphism `z` to the central endomorphism
`z'`, along an isomorphism `i` of the underlying endomorphisms of the units, when the half-braiding
of `z'` past a value `H x` corresponds to the image of the half-braiding of `z` past `x`. -/
def Carries (z : C.CentralEnd) (z' : D.CentralEnd)
    (i : (weakEndMap H).obj (z.app 0) ≅ z'.app 0) : Prop :=
  CellsOver (Supplements.unitBraidSquares H.toMonoidalHomomorphismData)
    (Supplements.unitBraidSquares H.toMonoidalHomomorphismData) (H.ι.conjSquare i)
    (FurtherNotions.CentralEnd.ofHalfBraiding C 0 z.halfBraiding)
    (FurtherNotions.CentralEnd.ofHalfBraiding D 0 z'.halfBraiding)

variable {H K}

/-- The isomorphism that a monoidal transformation gives between the functors on the endomorphisms
of the units. -/
def weakEndIso (θ : MonoidalTransformation H K) : weakEndMap H ≅ weakEndMap K :=
  θ.endFunctorIso _ H.ι K.ι θ.unitMod

/-- The isomorphism that a monoidal transformation gives is monoidal. -/
instance (θ : MonoidalTransformation H K) : NatTrans.IsMonoidal (weakEndIso θ).hom :=
  θ.isMonoidal_endFunctorIso _ H.ι K.ι θ.unitMod

end LinearGrayCat

namespace IdentifiedMultifusion

open LinearGrayCat

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [BraidedCategory F] {π : E ⥤ F} [π.Braided]

/-- A *weak compatible monoidal equivalence* between multifusion 2-categories identified with `π`: a
monoidal 2-functor, respecting composites and tensor products up to coherent equivalence, whose
underlying linear 2-functor is an equivalence, with monoidal isomorphisms between its values at the
images of `E` and `F` and their images.  Those of `E` respect half-braidings, and they agree along
`π` with those of `F`. -/
structure WeakHom (X Y : IdentifiedMultifusion.{w, u} (k := k) π) where
  /-- The monoidal 2-functor. -/
  hom : MonoidalHomomorphism (X.toCentralCat.toGrayCat.monoidalBicategory 0)
    (Y.toCentralCat.toGrayCat.monoidalBicategory 0)
  /-- The underlying 2-functor is linear and an equivalence. -/
  isLinearBiequivalence : IsLinearBiequivalence k hom.toPseudofunctor
  /-- The compatibility on central endomorphisms. -/
  centralIso : X.toCentralCat.central.fn 0 ⋙ weakEndMap hom ≅ Y.toCentralCat.central.fn 0
  /-- It is monoidal. -/
  centralIso_isMonoidal : NatTrans.IsMonoidal centralIso.hom
  /-- It respects half-braidings. -/
  carries (e : E) : Carries hom (X.toCentralCat.central.obj e) (Y.toCentralCat.central.obj e)
    (centralIso.app e)
  /-- The compatibility on Müger centres. -/
  centreIso : X.identification.centre ⋙ weakEndMap hom ≅ Y.identification.centre
  /-- It is monoidal. -/
  centreIso_isMonoidal : NatTrans.IsMonoidal centreIso.hom
  /-- The two compatibilities agree along `π`. -/
  square (e : E) : (weakEndMap hom).map (X.identification.square.hom.app e) ≫
      centreIso.hom.app (π.obj e) =
    centralIso.hom.app e ≫ Y.identification.square.hom.app e

namespace WeakHom

variable {X Y : IdentifiedMultifusion.{w, u} (k := k) π}

/-- An *equivalence* between weak compatible monoidal equivalences: a monoidal transformation whose
components are equivalences and which commutes with the compatibilities on central endomorphisms and
on Müger centres. -/
structure Equivalence (H K : WeakHom X Y) where
  /-- The monoidal transformation. -/
  trans : MonoidalTransformation H.hom K.hom
  /-- Its components are equivalences. -/
  isEquivalence (a : X.toCentralCat.toGrayCat.hom 0 0) : Bicategory.IsEquivalence (trans.app a)
  /-- It commutes with the compatibilities on central endomorphisms. -/
  central (e : E) : (weakEndIso trans).hom.app ((X.toCentralCat.central.fn 0).obj e) ≫
    K.centralIso.hom.app e = H.centralIso.hom.app e
  /-- It commutes with the compatibilities on Müger centres. -/
  centre (z : F) : (weakEndIso trans).hom.app (X.identification.centre.obj z) ≫
    K.centreIso.hom.app z = H.centreIso.hom.app z

end WeakHom

end IdentifiedMultifusion

end HigherFusion
