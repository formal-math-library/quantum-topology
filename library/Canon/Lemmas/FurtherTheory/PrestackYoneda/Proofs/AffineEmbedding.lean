import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.InfinityCat.Proofs.LeftFibrationYoneda

/-!
# Affine schemes as prestacks

The Yoneda embedding of affine derived schemes into prestacks is fully faithful, and its values are
the affine prestacks `Spec A`.

See more: Gaitsgory, Rozenblyum, *A study in derived algebraic geometry I*, Chapter 2.

## Main results

* `DerivedGeometry.Prestack.Spec.exists_isFullyFaithful`
-/

universe u

open CategoryTheory Simplicial SSet

namespace DerivedGeometry.Prestack.Spec

/-- **Affine schemes are embedded into prestacks.**  The affine derived schemes over `k` are the
opposite of the animated algebras.  Yoneda is a fully faithful functor from them to prestacks, and
its value at `A` is `Spec A`. -/
theorem exists_isFullyFaithful (k : Type u) [CommRing k] :
    ∃ y : SSet.uliftFunctor.{u + 2}.obj (animatedAlgebras k).op ⟶ prestacks k,
      InfinityCat.IsFullyFaithful y ∧ ∀ A : (animatedAlgebras k) _⦋0⦌,
        VertexIso (prestacks k) (y.app _ (ULift.up (opObjEquiv.symm A)))
          (CoherentNerve.objVertex (Spec A)) :=
  have := animatedAlgebras.quasicategory k
  InfinityCat.exists_isFullyFaithful_leftFibrations (animatedAlgebras k)

end DerivedGeometry.Prestack.Spec
