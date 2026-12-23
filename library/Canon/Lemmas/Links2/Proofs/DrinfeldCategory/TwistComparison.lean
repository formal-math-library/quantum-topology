import Canon.Lemmas.DrinfeldCategory.TwistFunctor
import Canon.Published2.DrinfeldCategory.TwistComparison

/-!
# The comparison of tensor products for a twisted coproduct

A topologically free module of a Lie algebra `g` is a module over the algebra `U(g)[[ℏ]]`.  The
proofs about twists describe this action through the endomorphisms of `V[[ℏ]]`, the official
functor through the extension of the action of `U(g)` to series.  The two functors are equal, and
so are the isomorphisms that compare the tensor products and the unit objects for a twisted
coproduct.

## Main results

* `Published2.Links.DrinfeldCategory.toModule_eq`
* `Published2.Links.DrinfeldCategory.tensorIso_heq`
* `Published2.Links.DrinfeldCategory.unitIso_heq`
-/

universe u

open CategoryTheory PowerSeries TopologicallyFreeLieModule Published2.DrinfeldCategory
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace Published2.Links.DrinfeldCategory

variable {k : Type u} [CommRing k]

section Heq

variable {A : Type u} [Ring A] [Algebra k⟦X⟧ A] {M M' N N' : Hadic.TopologicallyFreeModule k A}

private theorem hom_heq (hM : M = M') (hN : N = N') {f : M ⟶ N} {f' : M' ⟶ N'}
    (h : HEq f.1 f'.1) : HEq f f' := by
  subst hM hN
  exact heq_of_eq (Subtype.ext (eq_of_heq h))

private theorem iso_heq (hM : M = M') (hN : N = N') {e : M ≅ N} {e' : M' ≅ N'}
    (h : HEq e.hom.1 e'.hom.1) : HEq e e' := by
  subst hM hN
  exact heq_of_eq (Iso.ext (Subtype.ext (eq_of_heq h)))

end Heq

variable {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The action of `U(g)[[ℏ]]` in the proofs is the extension of the action of `U(g)` to series. -/
theorem seriesAction_eq (X : TopologicallyFreeLieModule k g) :
    X.seriesAction = extendSeries X.act :=
  AlgHom.ext fun a => toPowerSeries_seriesAction X a

private theorem toModule_obj (X : TopologicallyFreeLieModule k g) :
    (toModule k g).obj X = envelopingModule.obj X :=
  congrArg (Hadic.TopologicallyFreeModule.mk X.V) (seriesAction_eq X)

variable (k g) in
/-- **The functor of the proofs from the topologically free modules of `g` to the modules over
`U(g)[[ℏ]]` is the official one.** -/
theorem toModule_eq : toModule k g = envelopingModule :=
  Functor.hext toModule_obj fun X Y _ => hom_heq (toModule_obj X) (toModule_obj Y) HEq.rfl

variable {Δ : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧]
    Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
      (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))}
  {F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}

/-- **The comparison of tensor products for a coproduct twisted by `F` is the official one**, the
action of the inverse of `F`. -/
theorem tensorIso_heq
    (hΔ : ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) (Δ x) =
        F.1 * PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom x * F⁻¹.1)
    (X Y : TopologicallyFreeLieModule k g) :
    HEq (tensorIso hΔ X Y) (twistTensorIso hΔ X Y) :=
  iso_heq (congrArg₂ (Hadic.TopologicallyFreeModule.tensorObj Δ) (toModule_obj X) (toModule_obj Y))
    (toModule_obj (tensorObj X Y))
    (HEq.trans (b := FormalHom.ofSeries (V := X.V ⊗[k] Y.V) (actSeries₂ X Y F⁻¹.1)) HEq.rfl HEq.rfl)

/-- **The comparison of unit objects is the official one**, the identity of `k[[ℏ]]`. -/
theorem unitIso_heq {ε : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧] k⟦X⟧}
    (hε : ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      ε x = PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom x) :
    HEq (unitIso hε) (twistUnitIso hε) :=
  iso_heq rfl (toModule_obj (unit k g)) HEq.rfl

end Published2.Links.DrinfeldCategory
