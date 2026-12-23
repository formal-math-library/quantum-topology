import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre
import Canon.Lemmas.InfinityCat.RelativeNerveCone

/-!
# The values of the map of a cone into a relative nerve

On the copy of `C` over an object, the map of a cone into a relative nerve is the component of
the cone there, followed by the inclusion of the value.

## Main results

* `InfinityCat.lift_relativeNerveCone`: the map of a cone, restricted to an object.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat.Monadicity (valueIncl objVertex simplex_ext)

noncomputable section

namespace InfinityCat

open Export (relativeNerve)

variable {I : Type u} [SmallCategory I] {G : I ⥤ SSet.{u}} {C : SSet.{u}}

/-- A cone restricted to an object is its component. -/
theorem lift_relativeNerveCone (α : (Functor.const I).obj C ⟶ G) (i : I) :
    lift (𝟙 C) (SSet.const (objVertex i)) ≫ relativeNerveCone α = α.app i ≫ valueIncl G i := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun c => ?_
  refine simplex_ext ?_ fun k θ => ?_
  · rfl
  · refine (congrArg (fun x => (G.map _).app (op k) x) ?_)
    exact NatTrans.naturality_apply (α.app i) θ.op c

end InfinityCat
