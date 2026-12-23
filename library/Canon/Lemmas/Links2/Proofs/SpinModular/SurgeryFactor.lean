import Canon.Bridge.Proofs.SpinModular.Pair.SphereFormula
import Canon.Lemmas.Links2.Proofs.Knot.SpatialFramedLink
import Canon.Lemmas.Links2.Proofs.TensorCat.GaussSum
import Canon.ReshetikhinTuraev.Refined

/-!
# The factor of a framed link in the surgery formula

The proof of the surgery formula on the sphere takes the two Gauss sums of a ribbon category to the
powers `σ₊` and `σ₋` of a framed link of `ℝ³`. The official invariant
`ReshetikhinTuraev.IsStabilisedValue` of a 3-manifold divides the value of a link in the Kirby
colour by the Gauss sums of the ribbon structure `θ`, taken to the numbers of positive and of
negative eigenvalues of the linking matrix.

## Main results

* `Published2.Links.SpinModular.surgeryFactor_eq`: the factor in the official Gauss sums.
* `Published2.Links.SpinModular.stabilisedEvaluation_eq`: both formulas divide by the same factor.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace Published2.Links.SpinModular

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Canon.HasScalarEnd_o k (𝟙_ C)]
  [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep] [Finite (Canon.SimpleClass C)]

/-- The factor `Canon.RibbonValue.surgeryFactor` of a framed link `L` of `ℝ³` is the product of the
official Gauss sums, taken to the numbers of positive and of negative eigenvalues of the linking
matrix, for every ribbon category that is fusion and every `L`; the ribbon structure is the one with
the same twists, and the linking matrix is the official one of the framed link of the 3-sphere that
`L` gives. -/
theorem surgeryFactor_eq [R : Canon.RibbonCategory C] (h : TensorCat.IsFusion k C)
    (L : Canon.SpatialFramedLink) :
    Canon.RibbonValue.surgeryFactor k C L =
      TensorCat.gaussSum k (TensorCat.ribbonEquiv C R).1 1 ^
          (((SpatialFramedLink.sphereLink L).toLink.linkingMatrix
            (SpatialFramedLink.sphereLink L).framing).map (Int.cast : ℤ → ℝ)).posInertia *
        TensorCat.gaussSum k (TensorCat.ribbonEquiv C R).1 (-1) ^
          (((SpatialFramedLink.sphereLink L).toLink.linkingMatrix
            (SpatialFramedLink.sphereLink L).framing).map (Int.cast : ℤ → ℝ)).negInertia := by
  rw [← SpatialFramedLink.linkingMatrix_eq, ← SpatialFramedLink.sigmaPos_eq,
    ← SpatialFramedLink.sigmaNeg_eq, ← TensorCat.gaussSum_eq k C h,
    ← TensorCat.gaussSumInv_eq k C h]

/-- The official invariant of a 3-manifold divides the number `z` of a framed link by the factor of
the proof. -/
theorem stabilisedEvaluation_eq [R : Canon.RibbonCategory C] (h : TensorCat.IsFusion k C)
    (L : Canon.SpatialFramedLink) (z : k) :
    ReshetikhinTuraev.stabilisedEvaluation k (TensorCat.ribbonEquiv C R).1
      (SpatialFramedLink.sphereLink L) z = z / Canon.RibbonValue.surgeryFactor k C L := by
  rw [surgeryFactor_eq k C h, ReshetikhinTuraev.stabilisedEvaluation]

end Published2.Links.SpinModular
