import Canon.Lemmas.FurtherTheory.PrLModules.Action

/-!
# Acting as does not depend on the identification with the algebra

Endomorphisms of an algebra as a module over itself commute on objects up to equivalence.  So
whether an endomorphism of a module carries one object of the algebra to another may be read off
any equivalence of the algebra with the module.

## Main results

* `FurtherTheory.actsAs_iff_of_isInvertibleEdge`
-/

universe w u

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.PrLTensor

namespace FurtherTheory

variable {A : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}

/-- An endomorphism `e` carries `x` to `y` exactly when it does so through any given equivalence
`i` of the algebra with the module. -/
theorem actsAs_iff_of_isInvertibleEdge
    {m : (underlying (commutativeModulesOver.proj proj.{w, u} A) : SSet.{u + 1}) _⦋0⦌}
    (e : Edge m m) (x y : (moduleCategory A (regularModule proj.{w, u} A)) _⦋0⦌)
    {i : Edge (regularModule proj.{w, u} A) m} (hi : IsInvertibleEdge i) :
    ActsAs A e x y ↔
      SSet.VertexIso (moduleCategory A m)
        ((moduleFunctor e).app _ ((moduleFunctor i).app _ x)) ((moduleFunctor i).app _ y) := by
  refine ⟨fun ⟨j, hj, h⟩ => ?_, fun h => ⟨i, hi, h⟩⟩
  exact cls_eq_iff.1 (eq_of_invertible_edges hj e (x := cls x) (y := cls y) (cls_eq_iff.2 h))

end FurtherTheory
