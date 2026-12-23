/-
The flat four-chain of ℝ³ in ℂ³.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.FourChain
import Canon.Lemmas.FurtherProofs.SkeinCount.BentChain

/-!
# The flat four-chain

## Main definition

* `SkeinCount.flatChain`: the space `y₁ = y₂ = 0` of `ℂ³`, cut along `ℝ³`.
-/

noncomputable section

open SkeinsOnBranes
open scoped Manifold ContDiff

namespace SkeinCount

/-- The space `y₁ = y₂ = 0`, cut along `ℝ³`, is a four-chain for `∂/∂x₃`. -/
theorem isFourChain_chainMap :
    IsFourChain Flat.complexStructure Flat.real (.euclidean 3) (fun _ => Flat.field)
      Flat.chainOrientation Flat.chainMap Flat.boundaryParam :=
  bentMap_id_neg ▸
    { isAlmostComplexStructure := Flat.isAlmostComplexStructure
      exists_isLagrangianEmbedding := ⟨_, Flat.isTamed, Flat.isLagrangian⟩
      contMDiff_field := contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
      field_ne_zero := fun _ => Flat.field_ne_zero
      contMDiff := contMDiff_bentMap contDiff_id contDiff_neg
      isProperMap := isProperMap_bentMap isProperMap_id (Homeomorph.neg ℝ).isProperMap
      isBoundary := Flat.isBoundary_boundaryParam
      apply_edge := bentMap_boundaryParam rfl neg_zero
      mem_range := mem_range_of_bentMap (fun _ => ne_of_gt) fun _ ht => neg_ne_zero.2 ht.ne'
      exists_ray := Sum.rec
        (exists_ray_up contDiff_id contDiff_neg (hasDerivAt_id 0) (hasDerivAt_neg 0))
        (exists_ray_down contDiff_id contDiff_neg (hasDerivAt_id 0) (hasDerivAt_neg 0)) }

/-- The space `y₁ = y₂ = 0`, cut along `ℝ³`, as a four-chain for the field `∂/∂x₃`. -/
def flatChain : FourChain Flat.complexStructure Flat.real (.euclidean 3) fun _ => Flat.field where
  __ := isFourChain_chainMap
  carrier := Flat.Chain
  orientation := Flat.chainOrientation
  toFun := Flat.chainMap
  edge := Flat.boundaryParam

end SkeinCount
