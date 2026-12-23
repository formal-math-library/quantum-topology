import Canon.Lemmas.DerivedGeometry.StableSheaves.PointGenerator
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.FurtherNotions.WeaklyAffine.UnitSections

/-!
# Weakly 0-affine prestacks whose functions are constant

On a weakly 0-affine prestack over `k` whose functions are the ground ring `k` the sheaves are the
complexes, and the structure sheaf is `k`.  So the structure sheaf is compact.

That the functions are constant is asked here of pullback from the point: it is full on maps to the
structure sheaf, and only the identity of the structure sheaf becomes the identity.

## Main results

* `FurtherNotions.isCardinalCompact_structureSheaf`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.Operators DerivedGeometry
  DerivedGeometry.Prestack
open InfinityCat.SegalFibration (mapHo)

namespace FurtherNotions

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- **The structure sheaf is compact** on a weakly 0-affine prestack whose functions are
constant. -/
theorem isCardinalCompact_structureSheaf (h : IsVectAtGround k (Over.mk (qcohProj Y)))
    (hp : IsFullAt (mapHo (underlyingPullback (toPoint Y))) (hoObj (structureSheaf (point k)))) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 (structureSheaf Y) := by
  obtain ⟨F, hF, hE⟩ := h
  have := quasicategory_dgAlgebra k
  have hE₀ := isEquivalence_underlyingEvaluation_of_isStronglyInitial (point k)
    ((isStronglyInitial_dgPoint_iff (point k) trivialFibrations_point (groundPoint k)).1
      (isStronglyInitial_groundSemifree k))
  have hc₀ := (hE₀.isCardinalCompact_iff _ _).2
    StableSheaves.isCompactGenerator_structureSheaf_point.1
  have hY := isSymmetricMonoidal_qcohProj (by apply isCoCartesianFamily_moduleFamilyProj) Y
  have hV : IsCoCartesianFibration (vectProj k) :=
    (isSymmetricMonoidal_modProj (groundSemifree k)).isCoCartesianFibration
  have : InnerFibration (qcohProj Y) := hY.isCoCartesianFibration.1
  have : InnerFibration (vectProj k) := hV.1
  have hO : IsEquivalenceOver (qcohProj Y) (vectProj k) F :=
    hE.isEquivalenceOver hY.isCoCartesianFibration hV hF.1
  refine ((hO.isEquivalence_fibreMap _).isCardinalCompact_iff _ _).1 ?_
  have hu₀ := (isUnitVertex_structureSheaf (point k)).map
    (isSymMonFunctor_evaluation (by apply isCoCartesianFamily_moduleFamilyProj) (point k)
      (groundPoint k))
  have hu := (isUnitVertex_structureSheaf Y).map hF
  -- Both objects are units of the complexes, and one of them is compact.
  let C : SymmetricMonoidalInfinityCategory :=
    ⟨_, vectProj k, isSymmetricMonoidal_modProj (groundSemifree k)⟩
  have : InnerFibration C.proj := hV.1
  have : (underlying C.proj).toSSet.Quasicategory := by apply quasicategory_fibre
  have hS : IsSymmetricMonoidal (vectProj k) := isSymmetricMonoidal_modProj (groundSemifree k)
  refine isCardinalCompact_of_isUnitObject_of_isUnitObject (C := C) ?_ ?_ hc₀
  · apply IsUnitVertex.isUnitObject hS
    exact hu₀
  · apply IsUnitVertex.isUnitObject hS
    exact hu

end FurtherNotions
