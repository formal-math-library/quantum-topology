/-
Bialgebras in Mathlib's sense over a power series ring satisfy the bialgebra axioms of the
completed tensor product.
-/
import Canon.Hadic.Bialgebra
import Canon.Lemmas.Hadic.Bialgebra
import Mathlib.RingTheory.Bialgebra.Basic

/-!
# Bialgebras in Mathlib's sense as `h`-adic bialgebras

A bialgebra `H` over `k⟦X⟧`, in Mathlib's sense, has its coproduct in the algebraic tensor square
`H ⊗ H`.  Followed by the canonical map to the completed tensor square `H ⊗̂ H`, this coproduct and
the counit of `H` satisfy the axioms `Hadic.IsBialgebra`.
-/

open PowerSeries TensorProduct

namespace Hadic

/-- A bialgebra over `k⟦X⟧`, in Mathlib's sense, satisfies the axioms `Hadic.IsBialgebra` for its
coproduct, read in the completed tensor square, and its counit. -/
theorem isBialgebra_of_bialgebra (k : Type*) [CommRing k] (H : Type*) [Ring H]
    [Bialgebra k⟦X⟧ H] :
    IsBialgebra k ((toCompletion k (H ⊗[k⟦X⟧] H)).comp (Bialgebra.comulAlgHom k⟦X⟧ H))
      (Bialgebra.counitAlgHom k⟦X⟧ H) where
  coassoc := AlgHom.ext fun x => by
    -- the maps from the algebraic tensor cubes to the completed ones
    let L : (H ⊗[k⟦X⟧] H) ⊗[k⟦X⟧] H →ₐ[k⟦X⟧] completedTensor k (completedTensor k H H) H :=
      (completedTensorMap k (toCompletion k (H ⊗[k⟦X⟧] H)) (AlgHom.id k⟦X⟧ H)).comp
        (toCompletion k ((H ⊗[k⟦X⟧] H) ⊗[k⟦X⟧] H))
    let R : H ⊗[k⟦X⟧] (H ⊗[k⟦X⟧] H) →ₐ[k⟦X⟧] completedTensor k H (completedTensor k H H) :=
      (completedTensorMap k (AlgHom.id k⟦X⟧ H) (toCompletion k (H ⊗[k⟦X⟧] H))).comp
        (toCompletion k (H ⊗[k⟦X⟧] (H ⊗[k⟦X⟧] H)))
    have hL : ∀ (z : H ⊗[k⟦X⟧] H) (c : H),
        L (z ⊗ₜ[k⟦X⟧] c) = tmul k (toCompletion k (H ⊗[k⟦X⟧] H) z) c := fun z c =>
      completedTensorMap_tmul k (toCompletion k (H ⊗[k⟦X⟧] H)) (AlgHom.id k⟦X⟧ H) z c
    have hR : ∀ (a : H) (z : H ⊗[k⟦X⟧] H),
        R (a ⊗ₜ[k⟦X⟧] z) = tmul k a (toCompletion k (H ⊗[k⟦X⟧] H) z) := fun a z =>
      completedTensorMap_tmul k (AlgHom.id k⟦X⟧ H) (toCompletion k (H ⊗[k⟦X⟧] H)) a z
    -- the associativity maps of the algebraic and of the completed tensor cube agree
    have e : ((completedTensorAssoc k H).comp L).toLinearMap =
        (R.comp (Algebra.TensorProduct.assoc k⟦X⟧ k⟦X⟧ k⟦X⟧ H H H).toAlgHom).toLinearMap :=
      TensorProduct.ext_threefold fun a b c =>
        ((congrArg (completedTensorAssoc k H) (hL (a ⊗ₜ[k⟦X⟧] b) c)).trans
          (completedTensorAssoc_tmul k H a b c)).trans (hR a (b ⊗ₜ[k⟦X⟧] c)).symm
    have c1 := completedTensorMap_comp k (toCompletion k (H ⊗[k⟦X⟧] H))
      (Bialgebra.comulAlgHom k⟦X⟧ H) (AlgHom.id k⟦X⟧ H) (AlgHom.id k⟦X⟧ H)
    have c2 := completedTensorMap_comp k (AlgHom.id k⟦X⟧ H) (AlgHom.id k⟦X⟧ H)
      (toCompletion k (H ⊗[k⟦X⟧] H)) (Bialgebra.comulAlgHom k⟦X⟧ H)
    have e1 : completedTensorMap k
        ((toCompletion k (H ⊗[k⟦X⟧] H)).comp (Bialgebra.comulAlgHom k⟦X⟧ H))
        (AlgHom.id k⟦X⟧ H) (toCompletion k (H ⊗[k⟦X⟧] H) (Coalgebra.comul x)) =
        L (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k⟦X⟧ H)
          (AlgHom.id k⟦X⟧ H) (Coalgebra.comul x)) :=
      (AlgHom.congr_fun c1 _).trans (congrArg
        (completedTensorMap k (toCompletion k (H ⊗[k⟦X⟧] H)) (AlgHom.id k⟦X⟧ H))
        (completedTensorMap_toCompletion k (Bialgebra.comulAlgHom k⟦X⟧ H) (AlgHom.id k⟦X⟧ H)
          (Coalgebra.comul x)))
    have e2 : completedTensorMap k (AlgHom.id k⟦X⟧ H)
        ((toCompletion k (H ⊗[k⟦X⟧] H)).comp (Bialgebra.comulAlgHom k⟦X⟧ H))
        (toCompletion k (H ⊗[k⟦X⟧] H) (Coalgebra.comul x)) =
        R (Algebra.TensorProduct.map (AlgHom.id k⟦X⟧ H)
          (Bialgebra.comulAlgHom k⟦X⟧ H) (Coalgebra.comul x)) :=
      (AlgHom.congr_fun c2 _).trans (congrArg
        (completedTensorMap k (AlgHom.id k⟦X⟧ H) (toCompletion k (H ⊗[k⟦X⟧] H)))
        (completedTensorMap_toCompletion k (AlgHom.id k⟦X⟧ H) (Bialgebra.comulAlgHom k⟦X⟧ H)
          (Coalgebra.comul x)))
    have e3 : Algebra.TensorProduct.assoc k⟦X⟧ k⟦X⟧ k⟦X⟧ H H H
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k⟦X⟧ H) (AlgHom.id k⟦X⟧ H)
          (Coalgebra.comul x)) =
        Algebra.TensorProduct.map (AlgHom.id k⟦X⟧ H) (Bialgebra.comulAlgHom k⟦X⟧ H)
          (Coalgebra.comul x) := Coalgebra.coassoc_apply x
    exact ((congrArg (completedTensorAssoc k H) e1).trans (LinearMap.congr_fun e _)).trans
      ((congrArg R e3).trans e2.symm)
  counit_comul x :=
    (completedTensorMap_toCompletion k (Bialgebra.counitAlgHom k⟦X⟧ H) (AlgHom.id k⟦X⟧ H)
      (Coalgebra.comul x)).trans
      (congrArg (toCompletion k (k⟦X⟧ ⊗[k⟦X⟧] H)) (Coalgebra.rTensor_counit_comul x))
  comul_counit x :=
    (completedTensorMap_toCompletion k (AlgHom.id k⟦X⟧ H) (Bialgebra.counitAlgHom k⟦X⟧ H)
      (Coalgebra.comul x)).trans
      (congrArg (toCompletion k (H ⊗[k⟦X⟧] k⟦X⟧)) (Coalgebra.lTensor_counit_comul x))

end Hadic
