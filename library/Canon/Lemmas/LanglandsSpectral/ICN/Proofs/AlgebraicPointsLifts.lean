import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.EtaleLift.IndSmoothTests
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.SmoothPointsLifts

/-!
# Points corepresented by a smooth algebra over an algebraic extension

The resolution of an algebra that is smooth over an algebraic extension of the ground field has null
tests.  So the points it corepresents are determined by their images along maps that are bijective
on `H₀`.

## Main results

* `LanglandsSpectral.π₀_mk_eq_of_transports_of_isAlgebraic`
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry CommDGAlgCat
open SSet (leftFibrations)

namespace LanglandsSpectral

/-- **Points corepresented by a smooth algebra over an algebraic extension** of the ground field,
over a map bijective on `H₀`, are determined by their images. -/
theorem π₀_mk_eq_of_transports_of_isAlgebraic {k : Type u} [Field k] [CharZero k] (K C : Type u)
    [Field K] [Algebra k K] [Algebra.IsAlgebraic k K] [CommRing C] [Algebra k C] [Algebra K C]
    [IsScalarTower k K C] [Algebra.Smooth K C] {W : Over (animatedAlgebras k : SSet.{u + 1})}
    (hW : leftFibrations W.hom) {i : W.left _⦋0⦌} (hi : IsStronglyInitial i)
    (hiC : W.hom.app _ i = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k C)))
    {P P' : CommDGAlgCat.{u} k} (hP : ∀ j < 0, P.obj.deg j = ⊥) (hP' : ∀ j < 0, P'.obj.deg j = ⊥)
    {f : P ⟶ P'} (hf : Function.Bijective (homologyZeroMap f))
    {x x' : (algebraFibre W P) _⦋0⦌} {y : (algebraFibre W P') _⦋0⦌}
    (hx : Transports (resolvedClass f) x y) (hx' : Transports (resolvedClass f) x' y) :
    SSet.π₀.mk x = SSet.π₀.mk x' :=
  π₀_mk_eq_of_transports_of_nullTests C (isEquivalence_toAnimated k) hW hi hiC hP hP' hf hx hx'
    fun GA _ => nullTests_resolution_of_isAlgebraic K GA

end LanglandsSpectral
