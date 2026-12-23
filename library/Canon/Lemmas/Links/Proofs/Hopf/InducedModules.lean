import Canon.Hopf.FDRep.RMatrixBraiding
import Canon.Lemmas.SharedLemmasB.InductionBraiding

/-!
# The braided category of modules over the induction monad

Let `φ : A → B` be a morphism of bialgebras into a finite-dimensional Hopf algebra with a universal
R-matrix. The representations of `B` form a braided category, `Hopf.FDRep.braidedCategory`, with the
braiding `Hopf.FDRep.rMatrixBraiding`. They are the same as the modules over the monad
`X ↦ B ⊗_A X`, which form the braided category `Hopf.FDRep.algebraBraided`, with the isomorphisms
`Hopf.FDRep.algebraBraidingIso`. Here the two braided categories are identified.

## Main results

* `Published.Links.InducedModules.functor_braided`: the equivalence of the two categories is
  braided, and its coherence maps are identities.
* `Published.Links.InducedModules.algebraBraidingIso_obj`,
  `Published.Links.InducedModules.algebraBraidingIso_hom`: the braiding isomorphisms agree.
-/

universe u v

open TensorProduct CategoryTheory MonoidalCategory Hopf Hopf.FDRep

namespace Published.Links.InducedModules

variable {k : Type u} {A : Type v} {B : Type u} [Field k] [Ring A] [Bialgebra k A] [Ring B]
  [HopfAlgebra k B] [FiniteDimensional k B] {φ : A →ₐc[k] B} {R : B ⊗[k] B}

/-- **The braiding isomorphisms agree**: for two representations `U` and `V` of `B`, the isomorphism
`Hopf.FDRep.algebraBraidingIso` of the two corresponding modules is, as a linear map, the braiding
`Hopf.FDRep.rMatrixBraiding` of `U` and `V`. -/
theorem algebraBraidingIso_obj (hR : IsUniversalRMatrix k R) (U V : FDRep k B) :
    (algebraBraidingIso hR ((SharedLemmasB.repEquivalence φ).functor.obj U)
        ((SharedLemmasB.repEquivalence φ).functor.obj V)).hom.1 = (rMatrixBraiding hR U V).hom.1 :=
  rfl

/-- For two modules `M` and `N` over the induction monad, the isomorphism
`Hopf.FDRep.algebraBraidingIso` is, as a linear map, the braiding `Hopf.FDRep.rMatrixBraiding` of
the two representations of `B` that correspond to them. -/
theorem algebraBraidingIso_hom (hR : IsUniversalRMatrix k R) (M N : (inductionMonad φ).Algebra) :
    (algebraBraidingIso hR M N).hom.1 =
      (rMatrixBraiding hR ((SharedLemmasB.repEquivalence φ).inverse.obj M)
        ((SharedLemmasB.repEquivalence φ).inverse.obj N)).hom.1 :=
  rfl

variable [(inductionMonad φ).IsBimonad]

attribute [local instance] Monad.Algebra.monoidalCategory

/-- **The braided categories agree**: the equivalence of the representations of `B` with the modules
over the induction monad is braided for `Hopf.FDRep.braidedCategory` and
`Hopf.FDRep.algebraBraided`, and the maps that compare units and tensor products are identities. -/
theorem functor_braided (hR : IsUniversalRMatrix k R) :
    letI := braidedCategory hR
    letI := algebraBraided (φ := φ) hR
    ∃ _ : (SharedLemmasB.repEquivalence φ).functor.Braided,
      underlyingMap (Functor.LaxMonoidal.ε (SharedLemmasB.repEquivalence φ).functor).f =
          LinearMap.id ∧
        ∀ U V, underlyingMap (Functor.LaxMonoidal.μ (SharedLemmasB.repEquivalence φ).functor U V).f =
          LinearMap.id :=
  SharedLemmasB.repEquivalence_isBraided hR

end Published.Links.InducedModules
