import Canon.Lemmas.TensorCat.GroupTheoretical.RepEquivalence
import Canon.Published.TwistedDouble.DegreeOne

/-!
# Central objects of degree one as representations, in two versions

An object of degree `1` of the Drinfeld centre of `Vec_G^ω` is a representation of `G`. The functor
`TensorCat.VecG.centerRepFunctor e` takes it as a representation of a group `G'` with an isomorphism
`e : G' ≃* G`, in which `g` acts by the half-braiding with the line of degree `(e g)⁻¹`. The functor
`Published.TwistedDouble.degreeOneRep ω` takes the inverse half-braiding with the line of
degree `g`. The two functors are equal, up to the restriction of representations along `e`.

## Main results

* `Published.Links.DegreeOneRep.centerRepFunctor_refl`: the two functors are equal.
* `Published.Links.DegreeOneRep.centerRepFunctor_eq`: the case of a general isomorphism `e`.
* `Published.Links.DegreeOneRep.μ_centerRepFunctor`, `ε_centerRepFunctor`: their monoidal structures
  are the same.
-/

universe u v v'

open CategoryTheory MonoidalCategory TensorCat groupCohomology

noncomputable section

namespace Published.Links.DegreeOneRep

open Published.TwistedDouble

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}
  {G' : Type v'} [Group G'] (e : G' ≃* G)

/-- For an object of degree one the matrix of the half-braiding at `g⁻¹` is the matrix of the
inverse half-braiding at `g`, both divided by the scalars of the unit constraints. -/
theorem centerNormMat_inv {X : DrinfeldCenter (VecG k ω)} (hX : degreeOne ω X) (g : G) :
    VecG.centerNormMat X g⁻¹ = degreeOneMat X g := by
  refine left_inv_eq_right_inv (a := VecG.centerNormMat X g) ?_ ?_
  · rw [← VecG.centerNormMat_mul hX, inv_mul_cancel, VecG.centerNormMat_one hX]
  · have h : VecG.centerNormMat X g = (((unitScalar ω g)⁻¹ : kˣ) : k) • exchange X g := by
      rw [unitScalar, inv_inv]
      rfl
    rw [h, exchange_mul_degreeOneMat]

/-- The representations of an object of degree one are the same. -/
theorem centerRepresentation_eq (X : (degreeOne ω).FullSubcategory) :
    VecG.centerRepresentation e X = (degreeOneAction X).comp e.toMonoidHom :=
  MonoidHom.ext fun g => congrArg Matrix.vecMulLinear (centerNormMat_inv X.property (e g))

/-- The linear map of a morphism is the same. -/
theorem map_hom {X Y : (degreeOne ω).FullSubcategory} (f : X ⟶ Y) :
    (((VecG.centerRepFunctor (k := k) (ω := ω) e).map f).hom :
      FGModuleCat.of k ((space X.obj).ι → k) ⟶ FGModuleCat.of k ((space Y.obj).ι → k)) =
      ((degreeOneRep ω).map f).hom :=
  rfl

/-- Morphisms of objects with an action of a monoid are equal when the underlying morphisms are. -/
theorem hom_heq {C : Type*} [Category* C] {M : Type*} [Monoid M] {V V' W W' : Action C M}
    (hV : V = V') (hW : W = W') {f : V ⟶ W} {f' : V' ⟶ W'} (h : f.hom ≍ f'.hom) : f ≍ f' := by
  subst hV hW
  exact heq_of_eq (Action.Hom.ext (eq_of_heq h))

/-- **Central objects of degree one as representations.** The functor
`TensorCat.VecG.centerRepFunctor e` to the representations of `G'` is the functor
`Published.TwistedDouble.degreeOneRep ω` to the representations of `G`, followed by the restriction
along the isomorphism `e : G' ≃* G`. -/
theorem centerRepFunctor_eq : VecG.centerRepFunctor (k := k) (ω := ω) e =
    degreeOneRep ω ⋙ Action.res (FGModuleCat k) e.toMonoidHom :=
  have h (X : (degreeOne ω).FullSubcategory) : (VecG.centerRepFunctor (k := k) (ω := ω) e).obj X =
      (degreeOneRep ω ⋙ Action.res (FGModuleCat k) e.toMonoidHom).obj X :=
    congrArg FDRep.of (centerRepresentation_eq e X)
  CategoryTheory.Functor.hext h fun X Y f => hom_heq (h X) (h Y) (heq_of_eq (map_hom e f))

/-- For the identity of `G` the functor `TensorCat.VecG.centerRepFunctor` and the functor
`Published.TwistedDouble.degreeOneRep` are equal. -/
theorem centerRepFunctor_refl :
    VecG.centerRepFunctor (k := k) (ω := ω) (MulEquiv.refl G) = degreeOneRep ω :=
  centerRepFunctor_eq (MulEquiv.refl G)

open Functor.LaxMonoidal in
/-- The tensor products of the representations are compared by the same linear map. -/
theorem μ_centerRepFunctor (X Y : (degreeOne ω).FullSubcategory) :
    (μ (VecG.centerRepFunctor (k := k) (ω := ω) e) X Y).hom = (μ (degreeOneRep ω) X Y).hom :=
  rfl

open Functor.LaxMonoidal in
/-- The unit objects are compared by the same linear map. -/
theorem ε_centerRepFunctor :
    (ε (VecG.centerRepFunctor (k := k) (ω := ω) e)).hom = (ε (degreeOneRep ω)).hom :=
  rfl

end Published.Links.DegreeOneRep
