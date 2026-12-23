import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.Inputs
import Canon.Bridge.Proofs.InfinityCat.Rigid.BilinearEdges

/-!
# Tensor products of presentable infinity-categories are coCartesian edges

The tensor product on presentable infinity-categories is the one of the symmetric monoidal
infinity-category `Pr^{L,⊗}`: a functor of two variables that preserves small colimits in each
exhibits its target as a tensor product exactly when its edge of `Pr^{L,⊗}` over the map from
two points to one is coCartesian.

See more: Lurie, *Higher algebra*, Section 4.8.1.

## Main results

* `InfinityCat.isPresentableTensorProduct_iff_isCoCartesianEdge`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {C D T : SSet.{max u (w + 1)}} [Quasicategory C] [Quasicategory D] [Quasicategory T]

/-- **The tensor product is that of `Pr^{L,⊗}`.** For presentable infinity-categories `C`, `D` and
`T`, a functor `P : C × D ⟶ T` that preserves small colimits in each variable exhibits `T` as the
tensor product of `C` and `D` exactly when its edge of `Pr^{L,⊗}`, over the map of pointed sets
from two points to one, is coCartesian. -/
theorem isPresentableTensorProduct_iff_isCoCartesianEdge (hC : IsPresentable.{w} C)
    (hD : IsPresentable.{w} D) (hT : IsPresentable.{w} T) {P : C ⊗ D ⟶ T}
    (hP : SimplicialCategory.homEquiv' (C ⊗ D) T P ∈
      (biCocontinuousFunctors.{w} C D T).obj (op ⦋0⦌)) :
    IsPresentableTensorProduct.{w} P ↔
      IsCoCartesianEdge PrLTensor.proj.{w, max u (w + 1)}
        (PrLTensor.bilinearEdge hC hD hT P hP) :=
  (PrLTensor.isCoCartesianEdge_bilinearEdge_iff hC hD hT P hP hasUniversalBilinearMaps.{w, u}).symm

end InfinityCat
