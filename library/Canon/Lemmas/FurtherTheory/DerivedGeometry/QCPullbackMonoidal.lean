import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.DerivedGeometry.SimplicialModules.QCohMonoidal
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical

/-!
# Pullback of sheaves is symmetric monoidal

Over any commutative ring pullback of quasi-coherent sheaves along a map of prestacks carries
coCartesian edges over pointed finite sets to coCartesian edges, and so does its restriction
along the cut functor over `N(Δᵒᵖ)`.  These are the facts that make the monoidal pullback a
monoidal functor; they are proved here for the map written as a pullback lift.

## Main results

* `FurtherTheory.QCPullback.isSymMonFunctor`
* `FurtherTheory.QCPullback.isMonoidalFunctor_lift`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet
open InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace FurtherTheory.QCPullback

variable {k : Type u} [CommRing k] {X Y : Prestack k}

/-- Pullback of sheaves along any map of prestacks is a symmetric monoidal functor. -/
theorem isSymMonFunctor (f : X ⟶ Y) : IsSymMonFunctor (qcProj Y) (qcProj X) (qcPullback f) := by
  refine ⟨qcPullback_proj f, fun e he => ?_⟩
  have h := ((isCoCartesianFamily_simplicialModuleFamilyProj k).isSymMonFunctor_restrict
    (simplicialPointsOf.algebra Y) (simplicialPointsMap f)).2 e he
  have key : ∀ (g : (simplicialPointsOf X : SSet.{u + 1}) ⊗ NFin.{u + 1} ⟶
        (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗ NFin.{u + 1})
      (he' : simplicialPointsMap f ▷ _ ≫ simplicialPointsOf.algebra Y ▷ _ = g) (x),
      IsCoCartesianEdge (coCartesianSectionsProj (simplicialModuleFamilyProj k) _) x →
        IsCoCartesianEdge (coCartesianSectionsProj (simplicialModuleFamilyProj k) g)
          ((Subcomplex.homOfLE (le_of_eq (congrArg
            (coCartesianSections (simplicialModuleFamilyProj k)) he'))).app _ x) := by
    rintro g rfl x hx
    exact hx
  exact key _ (by rw [← comp_whiskerRight, simplicialPointsMap_algebra]) _ h

/-- Restricted along the cut functor, pullback of sheaves carries coCartesian edges over `N(Δᵒᵖ)`
to coCartesian edges. -/
theorem isMonoidalFunctor_lift (f : X ⟶ Y)
    (w : (pullback.fst (qcProj Y) (NDelta.cut.{u + 1} 1) ≫ qcPullback f) ≫ qcProj X =
      pullback.snd (qcProj Y) (NDelta.cut.{u + 1} 1) ≫ NDelta.cut.{u + 1} 1) :
    IsMonoidalFunctor (associativeMonoidal (qcProj Y)) (associativeMonoidal (qcProj X))
      (pullback.lift (pullback.fst (qcProj Y) (NDelta.cut.{u + 1} 1) ≫ qcPullback f)
        (pullback.snd _ _) w) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hY := isSymmetricMonoidal_qcProj hq Y
  have hX := isSymmetricMonoidal_qcProj hq X
  have := hX.isCoCartesianFibration.1
  refine ⟨pullback.lift_snd _ _ _, fun e he => ?_⟩
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
  have h := (isSymMonFunctor f).2 _
    ((Straightening.isCoCartesianEdge_app_iff_of_isPullback
      hY.isCoCartesianFibration
      (IsPullback.of_hasPullback (qcProj Y) (NDelta.cut 1)) e).2 he)
  exact (congrArg
    (fun φ : associativeMonoidalTotal (qcProj Y) ⟶ (QCTensor X : SSet.{u + 1}) =>
    IsCoCartesianEdge (qcProj X) (φ.app _ e)) (pullback.lift_fst _ _ _)).mpr h

end FurtherTheory.QCPullback
