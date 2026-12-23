import Canon.Lemmas.SharedLemmasB.InductionBraiding

/-!
# The braiding of modules over the induction monad

Let `φ : A → B` be a morphism of bialgebras into a finite-dimensional quasitriangular Hopf algebra.
Representations of `B` are the same as modules over the monad `X ↦ B ⊗_A X`. The library has a
braiding for the representations (`Hopf.FDRep.braidedCategory`) and one for the modules
(`Hopf.FDRep.algebraBraiding`). They agree.

## Main results

* `Published.Links.Hopf.algebraBraiding`: the braiding of two modules is the braiding of the two
  representations that they are.
* `Published.Links.Hopf.algebraBraiding_obj`: the braiding of the modules of two representations is
  the braiding of the representations.
* `Published.Links.Hopf.exists_braided`: the equivalence of the two categories is braided.
-/

universe u v

open TensorProduct CategoryTheory MonoidalCategory

namespace Published.Links.Hopf

open _root_.Hopf _root_.Hopf.FDRep

variable {k : Type u} {A : Type v} {B : Type u} [Field k] [Ring A] [Bialgebra k A] [Ring B]
  [HopfAlgebra k B] [FiniteDimensional k B] {φ : A →ₐc[k] B} {R : B ⊗[k] B}
  [(inductionMonad φ).IsBimonad]

attribute [local instance] Monad.Algebra.monoidalCategory

/-- **`Hopf.FDRep.algebraBraiding` agrees with `Hopf.FDRep.braidedCategory`.** The braiding of two
modules over the induction monad is, as a linear map, the braiding of the representations of `B`
that correspond to them. -/
theorem algebraBraiding (hR : IsUniversalRMatrix k R) (M N : (inductionMonad φ).Algebra) :
    (FDRep.algebraBraiding hR M N).hom.f.1 =
      ((braidedCategory hR).braiding ((SharedLemmasB.repEquivalence φ).inverse.obj M)
        ((SharedLemmasB.repEquivalence φ).inverse.obj N)).hom.1 :=
  SharedLemmasB.algebraBraiding_hom hR M N

/-- The braiding of two representations of `B` is, as a linear map, the braiding of the modules over
the induction monad that correspond to them. -/
theorem algebraBraiding_obj (hR : IsUniversalRMatrix k R) (U V : FDRep k B) :
    (FDRep.algebraBraiding hR ((SharedLemmasB.repEquivalence φ).functor.obj U)
        ((SharedLemmasB.repEquivalence φ).functor.obj V)).hom.f.1 =
      ((braidedCategory hR).braiding U V).hom.1 :=
  rfl

/-- The equivalence of the representations of `B` with the modules over the induction monad is an
equivalence of braided categories for `Hopf.FDRep.braidedCategory` and
`Hopf.FDRep.algebraBraiding`. -/
theorem exists_braided (hR : IsUniversalRMatrix k R) :
    letI := braidedCategory hR
    letI := algebraBraided (φ := φ) hR
    Nonempty (SharedLemmasB.repEquivalence φ).functor.Braided :=
  let ⟨h, _⟩ := SharedLemmasB.repEquivalence_isBraided (φ := φ) hR
  ⟨h⟩

end Published.Links.Hopf
