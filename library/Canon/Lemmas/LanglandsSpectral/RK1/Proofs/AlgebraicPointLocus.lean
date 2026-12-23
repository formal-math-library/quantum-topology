import Canon.Lemmas.DerivedGeometry.EtaleLift.IndSmoothTests
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.PointLocusTransports

/-!
# Transports into an open with an initial point over an algebraic extension

Two points of a left fibration with one transport into an open are in one component, if the open has
an initial point over an algebra that is smooth over an algebraic extension of the ground field.

## Main results

* `LanglandsSpectral.π₀_mk_eq_of_mem_pointLocus_of_isAlgebraic`
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry InfinityCat DerivedGeometry
open CommDGAlgCat
open SSet (leftFibrations)

namespace LanglandsSpectral

/-- **Points with one transport into an open** are in one component, if the open has an initial
point over a smooth algebra over an algebraic extension. -/
theorem π₀_mk_eq_of_mem_pointLocus_of_isAlgebraic {k : Type u} [Field k] [CharZero k]
    {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    {W : Over (animatedAlgebras k : SSet.{u + 1})}
    {s : ∀ x, (algSpec (CommRingCat.of k)).obj
      (op (pointRing (animatedAlgebras.piZero k) W.hom x)) ⟶ X}
    (hs : ∀ x y (d : SSet.Edge x y),
      (algSpec (CommRingCat.of k)).map (pointMap (animatedAlgebras.piZero k) W.hom d).op ≫ s x =
        s y)
    {U : Set X.left} {A B : CommDGAlgCat.{u} k} (hA : ∀ j < 0, A.obj.deg j = ⊥)
    (hB : ∀ j < 0, B.obj.deg j = ⊥) {g : A ⟶ B} (hg : Function.Bijective (homologyZeroMap g))
    (hW : leftFibrations W.hom) (K C : Type u) [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    [CommRing C] [Algebra k C] [Algebra K C] [IsScalarTower k K C] [Algebra.Smooth K C]
    {i : (fullPart W (pointLocus s U)).left _⦋0⦌} (hi : IsStronglyInitial i)
    (hiC : (fullPart W (pointLocus s U)).hom.app _ i =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm (CommAlgCat.of k C)))
    {x x' : (algebraFibre W A) _⦋0⦌} {y : (algebraFibre W B) _⦋0⦌}
    (hx : Transports (resolvedClass g) x y) (hx' : Transports (resolvedClass g) x' y)
    (hy : (pullback.fst _ _ : _ ⟶ W.left).app _ y ∈ pointLocus s U) :
    SSet.π₀.mk x = SSet.π₀.mk x' :=
  π₀_mk_eq_of_mem_pointLocus_of_nullTests hs hA hB hg hW C hi hiC hx hx' hy
    fun GA _ => nullTests_resolution_of_isAlgebraic K GA

end LanglandsSpectral
