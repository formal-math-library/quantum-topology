import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.LanglandsSpectral.SL.AlgebraAdjunction
import Canon.Lemmas.LanglandsSpectral.SL.AlgebrasInSections
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours

/-!
# Pullback of algebras of sheaves is restriction of sections of algebras

A commutative algebra in quasi-coherent sheaves on a prestack is a coCartesian section of the
family of algebras over its dg points, and pullback along a map of prestacks is restriction along
the map of dg points.

## Main results

* `LanglandsSpectral.algebrasMap_pullback_comp_iso`: pullback is restriction.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry DerivedGeometry.Prestack InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k}

/-- The family of a pulled back family of modules is the restricted one. -/
theorem whiskerLeft_pullback_familiesMap (f : X ⟶ Y) :
    (dgPoints X : SSet.{u + 1}) ◁ Prestack.pullback f ≫ familiesMap (moduleFamilyProj k)
        (dgPoints.algebra X ▷ NFin.{u + 1}) =
      dgPointsMap f ▷ _ ≫ familiesMap (moduleFamilyProj k)
        (dgPoints.algebra Y ▷ NFin.{u + 1}) := by
  refine (MonoidalClosed.uncurry_natural_left _ _).symm.trans ?_
  have h : Prestack.pullback f ≫ (QCohTensor X).ι ≫ fst _ _ =
      ((QCohTensor Y).ι ≫ fst _ _) ≫
        (MonoidalClosed.pre (dgPointsMap f)).app (moduleFamily k) := by
    rw [reassoc_of% (pullback_ι f), whiskerRight_fst, Category.assoc]
  exact (congrArg MonoidalClosed.uncurry h).trans (MonoidalClosed.uncurry_pre_app _ _ _)

/-- **Pullback of algebras is restriction of sections of algebras.** -/
theorem algebrasMap_pullback_comp_iso (f : X ⟶ Y) :
    algebrasMap (isSymmetricMonoidalFunctor_pullback f) ≫
        (algebrasInSectionsIso (dgPoints.algebra X)).hom =
      (algebrasInSectionsIso (dgPoints.algebra Y)).hom ≫
        MarkedPair.restriction (algebraFamilyProj k) (dgPointsMap f)
          (dgPointsMap_algebra f) := by
  refine algebrasInSectionsIso_naturality _ (dgPointsMap f) (dgPointsMap_algebra f) ?_
  have h : NFin.{u + 1} ◁ algebrasMap (isSymmetricMonoidalFunctor_pullback f) ≫
      algebraSheaves (dgPoints.algebra X) =
        algebraSheaves (dgPoints.algebra Y) ≫ Prestack.pullback f := by
    refine (MonoidalClosed.uncurry_natural_left _ _).symm.trans
      (Eq.trans ?_ (MonoidalClosed.uncurry_natural_right _ _))
    exact congrArg MonoidalClosed.uncurry rfl
  refine (MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _).symm.trans ?_
  refine (congrArg (fun φ => (dgPoints X : SSet.{u + 1}) ◁ φ ≫ familiesMap _ _) h).trans ?_
  refine (MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _).trans ?_
  exact (congrArg (_ ◁ _ ≫ ·) (whiskerLeft_pullback_familiesMap f)).trans
    (whisker_exchange_assoc _ _ _)

end LanglandsSpectral
