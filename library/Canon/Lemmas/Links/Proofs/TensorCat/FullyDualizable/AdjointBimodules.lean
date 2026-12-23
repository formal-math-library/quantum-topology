import Canon.Lemmas.Links.Proofs.TensorCat.FullyDualizable.AdjointFunctors
import Canon.Lemmas.Links.Proofs.TensorCat.FullyDualizable.RightZigzag
import Canon.Other.Proofs.HigherCategory.TensorMorita.Dualizable

/-!
# Adjunctions of finite bimodule categories

An adjunction of finite bimodule categories in the sense of `TensorCat.FinBimodCat.Adjunction` is
one in the sense of `Canon.BimoduleAdjunction`. The same holds for infinite chains of adjunctions
whose units and counits lie in such chains again.

## Main results

* `Published.Links.IsFullyDualizable.bimoduleAdjunction`
* `Published.Links.IsFullyDualizable.hasFullAdjointChain_toOther`
-/

namespace Published.Links.IsFullyDualizable

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat

universe w

variable {k : Type w} [Field k] {C D : Canon.FiniteTensorCat.{w, w, w + 1} k}
  {F : FinBimodCat k (FinTensorCat.ofOther C) (FinTensorCat.ofOther D)}
  {G : FinBimodCat k (FinTensorCat.ofOther D) (FinTensorCat.ofOther C)}

/-- An adjunction of finite bimodule categories is an adjunction in the sense of
`Canon.BimoduleAdjunction`. -/
noncomputable def bimoduleAdjunction (adj : Adjunction F G) :
    Canon.BimoduleAdjunction (C := C) (D := D) F.toOther G.toOther where
  unitTarget := adj.GF.toOther
  counitSource := adj.FG.toOther
  unitBalanced := adj.compGF.toOther
  unitBalanced_isRelativeTensor := adj.compGF.isRelativeTensor_toOther
  counitBalanced := adj.compFG.toOther
  counitBalanced_isRelativeTensor := adj.compFG.isRelativeTensor_toOther
  unit := toOtherFunctor adj.unit
  counit := toOtherFunctor adj.counit
  left_triangle := nonempty_bimoduleZigzagLeft adj
  right_triangle := nonempty_bimoduleZigzagRight adj

/-- An infinite chain of adjunctions of finite bimodule categories, whose units and counits are
part of infinite chains of adjunctions of bimodule functors, is a full chain of adjunctions in the
sense of `Canon.FiniteBimoduleCat.HasFullAdjointChain`. -/
theorem hasFullAdjointChain_toOther {c : AdjunctionChain F} (hc : c.HasAdjointChains) :
    Canon.FiniteBimoduleCat.HasFullAdjointChain (A := C) (B := D) F.toOther :=
  ⟨fun n => (c.forward n).toOther, fun n => (c.backward n).toOther,
    fun n => bimoduleAdjunction (c.adjunction n), fun n => bimoduleAdjunction (c.adjunction' n),
    congrArg FinBimodCat.toOther c.forward_zero, fun n =>
      ⟨hasAdjointChain_toOtherFunctor (hc n).1, hasAdjointChain_toOtherFunctor (hc n).2.1,
        hasAdjointChain_toOtherFunctor (hc n).2.2.1, hasAdjointChain_toOtherFunctor (hc n).2.2.2⟩⟩

end Published.Links.IsFullyDualizable
