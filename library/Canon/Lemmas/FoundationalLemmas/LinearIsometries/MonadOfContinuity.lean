import Canon.Lemmas.FoundationalLemmas.LinearIsometries.Free
import Canon.AlgebraicTopology.Spectrum.LSpectrum.Realization

/-!
# The monad laws of `X ↦ ℒ(1) ⋉ X`

Once composition with isometries is known to be a twisted map from `ℒ(1) ⋉ X` to itself, that is,
to be jointly continuous over compact sets of isometries, the functor `X ↦ ℒ(1) ⋉ X` is a linear
isometries monad: this file proves the naturality and the three laws.
-/

universe u

open CategoryTheory OnePoint

noncomputable section

namespace FoundationalLemmas.LinearIsometries

open SphereLSpectrum (allLevels)

open CoordinateFree
open IndexingSet (mapIsometry)

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- A twisted map from `ℒ(1) ⋉ X` to itself that is composition with isometries. -/
structure CompositionAction (X : Spectrum.{u, u} (allLevels U)) where
  /-- The twisted map. -/
  twisted : TwistedHom (ContinuousMap.id (Isometries U)) (freeObj X).obj (freeObj X).obj
  /-- It is composition. -/
  twisted_hom : ∀ g, twisted.hom g = (composeHom g X).hom

variable (c : ∀ X : Spectrum.{u, u} (allLevels U), CompositionAction X)

/-- The product `ℒ(1) ⋉ (ℒ(1) ⋉ X) → ℒ(1) ⋉ X`. -/
def product (X : Spectrum.{u, u} (allLevels U)) : freeObj (freeObj X) ⟶ freeObj X :=
  freeDesc (c X).twisted

/-- The product, on the inclusions. -/
theorem product_incl (X : Spectrum.{u, u} (allLevels U)) (g : Isometries U) (V : allLevels U)
    (y : (freeObj X).obj.space V) :
    (product c X).hom.map (mapIsometry g.toLinearIsometry V)
        (((freeIncl (freeObj X)).hom g).map V y) = (composeHom g X).hom.map V y :=
  (freeDesc_incl (c X).twisted g V y).trans
    (DFunLike.congr_fun (congrArg (fun f => Prespectrum.Hom.map f V) ((c X).twisted_hom g)) y)

/-- The product is natural. -/
theorem product_naturality {X Y : Spectrum.{u, u} (allLevels U)} (f : X ⟶ Y) :
    freeFunctor.map (freeFunctor.map f) ≫ product c Y = product c X ≫ freeFunctor.map f :=
  freeObj_hom_ext fun g V y => by
    refine (congrArg ((product c Y).hom.map _)
      (freeFunctor_map_incl (freeFunctor.map f) g V y)).trans ((product_incl c Y g V _).trans ?_)
    refine Eq.trans ?_ (congrArg ((freeFunctor.map f).hom.map _) (product_incl c X g V y).symm)
    exact congrArg (fun φ : freeObj X ⟶ (Spectrum.pullback g.toLinearIsometry).obj (freeObj Y) =>
      φ.hom.map V y) (composeHom_naturality f g)

/-- The unit is natural. -/
theorem freeUnit_naturality {X Y : Spectrum.{u, u} (allLevels U)} (f : X ⟶ Y) :
    f ≫ freeUnit Y = freeUnit X ≫ freeFunctor.map f :=
  ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun x =>
    eq_of_heq <| ((freeUnit_heq Y V (f.hom.map V x)).trans
      (heq_of_eq (freeFunctor_map_incl f _ V x).symm)).trans
        (map_heq (freeFunctor.map f).hom (mapIsometry_id V) (freeUnit_heq X V x).symm)))

/-- The monad `X ↦ ℒ(1) ⋉ X`. -/
def monad : Monad (Spectrum.{u, u} (allLevels U)) where
  toFunctor := freeFunctor
  η := { app := freeUnit, naturality := fun _ _ f => freeUnit_naturality f }
  μ := { app := product c, naturality := fun _ _ f => product_naturality c f }
  assoc X := freeObj_hom_ext fun g V z => by
    refine ((congrArg ((product c X).hom.map _)
      (freeFunctor_map_incl (product c X) g V z)).trans (product_incl c X g V _)).trans ?_
    refine Eq.trans ?_ (congrArg ((product c X).hom.map _)
      (product_incl c (freeObj X) g V z).symm)
    refine congrArg (fun φ : freeObj (freeObj X) ⟶
      (Spectrum.pullback g.toLinearIsometry).obj (freeObj X) => φ.hom.map V z) (?_ :
        product c X ≫ composeHom g X =
          composeHom g (freeObj X) ≫ (Spectrum.pullback g.toLinearIsometry).map (product c X))
    refine freeObj_hom_ext fun h W y => eq_of_heq ?_
    refine ((heq_of_eq (congrArg ((composeHom g X).hom.map _) (product_incl c X h W y))).trans
      ?_).trans (map_heq (product c X).hom
          (mapIsometry_comp g.toLinearIsometry h.toLinearIsometry W)
        (composeHom_incl g h (freeObj X) W y).symm)
    refine HEq.trans ?_ (heq_of_eq (product_incl c X _ W y).symm)
    refine HEq.trans (heq_of_eq (congrArg
      (fun φ : freeObj X ⟶ (Spectrum.pullback h.toLinearIsometry).obj
        ((Spectrum.pullback g.toLinearIsometry).obj (freeObj X)) => φ.hom.map W y)
      (composeHom_comp g h X).symm)) ?_
    exact pullbackComp_heq g.toLinearIsometry h.toLinearIsometry (freeObj X).obj W _
  left_unit X := ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V =>
    ContinuousMap.ext fun y => eq_of_heq <| by
      refine (map_heq (product c X).hom (mapIsometry_id V).symm
        (freeUnit_heq (freeObj X) V y)).trans ?_
      refine (heq_of_eq (product_incl c X _ V y)).trans ?_
      exact (pullbackId_heq (freeObj X).obj V _).symm.trans (heq_of_eq (congrArg
        (fun φ : freeObj X ⟶ freeObj X => φ.hom.map V y) (composeHom_id X)))))
  right_unit X := freeObj_hom_ext fun g V x => by
    refine ((congrArg ((product c X).hom.map _) (freeFunctor_map_incl (freeUnit X) g V x)).trans
      (product_incl c X g V _)).trans (eq_of_heq ?_)
    refine (map_heq (composeHom g X).hom (mapIsometry_id V).symm (freeUnit_heq X V x)).trans ?_
    exact composeHom_incl g ⟨LinearIsometry.id⟩ X V x

/-- **The linear isometries monad**, given the continuity of composition. -/
def linearIsometriesMonad : LinearIsometriesMonad.{u, u} U where
  toMonad := monad c
  ι := freeIncl
  universal := fun X Y g => (freeSmash X).universal Y g
  map_ι := fun f g V x => freeFunctor_map_incl f g V x
  η_eq := freeUnit_heq
  μ_eq := fun X g h V x =>
    (heq_of_eq (product_incl c X g (mapIsometry h.toLinearIsometry V) _)).trans
      (composeHom_incl g h X V x)

end FoundationalLemmas.LinearIsometries
