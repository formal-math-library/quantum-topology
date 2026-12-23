/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.OperadicColimitFunctors.Proofs.UniversalEdges
import Canon.Lemmas.InfinityCat.PrLExchange.UniversalFunctors
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackFree

/-!
# Tensor products of presentable infinity-categories are universal functors

The functor of a coCartesian edge over the fold map, from the product of the members of a family to
their tensor product, is universal among the functors that preserve small colimits in each variable.

See more: Lurie, *Higher algebra*, Proposition 4.8.1.15.

## Main results

* `InfinityCat.PrLTensor.isUniversalFor_of_fold`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.PrLTensor

open PresentableFamily

attribute [local instance] TwoCells.homCategoryQCat

variable {x y : PrLTensor.{w, w + 1} _⦋0⦌}

/-- The functors out of the product of the members of a family that preserve small colimits in each
variable. -/
def IsMulti (x : PrLTensor.{w, w + 1} _⦋0⦌) (E : SSet.QCat.{w + 1})
    (H : CatInfty.obj (toCatInfty.app _ x) ⟶ E) : Prop :=
  PreservesColimitsSeparately.{w} (X := (toCatFamily (vertexFamily x)).member) H.hom

/-- **The functor of a tensor product is universal** among the functors of the members that preserve
small colimits in each variable. -/
theorem isUniversalFor_of_fold (e : Edge x y) (he : IsCoCartesianEdge proj.{w, w + 1} e.edge)
    {n : ℕ}
    (hp : proj.{w, w + 1}.app (op ⦋1⦌) e.edge = (NFin.fold.{w + 2} n).edge) :
    IsUniversalFor.{w} (IsMulti x) (CatInfty.functor (e.map toCatInfty)) := by
  have h := isUniversalFor_of_restrictsToEquivalence.{w} (P := CatInfty.functor (e.map toCatInfty))
    (Q := fun E => {F | PreservesColimitsSeparately.{w}
      (X := (toCatFamily (vertexFamily x)).member) (homOfVertex F)}) fun E hE =>
        have := E.property
        isEquivalenceBetween_of_isCoCartesianEdge e he hp ⟨E.property,
          isCocomplete_of_hasColimitsOfShape hE⟩
  refine ⟨fun {_} hE {H} hH => h.exists_extension hE ?_, h.bijective⟩
  exact (congrArg (PreservesColimitsSeparately.{w} (X := (toCatFamily (vertexFamily x)).member))
    (homOfVertex_diagramVertex_eq H.hom)).mpr hH

end InfinityCat.PrLTensor

end
