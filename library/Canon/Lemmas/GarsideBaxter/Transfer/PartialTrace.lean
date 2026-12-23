/-
The partial trace of operators on a tensor product over a weight space of the first factor.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.Trace
import Mathlib.LinearAlgebra.Contraction

/-!
# Partial traces

For type one modules `V`, `W` the partial trace over the weight space `V_y` takes an operator on
`V ⊗ W` to one on `W`; it takes the mode `θ_m` to the coefficient of `u^y z^m` of the transfer
matrix without its Cartan factor, as only the imaginary degree has a trace.

## Main declarations

* `GarsideBaxter.Transfer.partialTrace`, `partialTrace_map`.
* `GarsideBaxter.Transfer.partialTrace_thetaMode`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open GarsideBaxter.Borel (loopK)
open scoped ModuleCat

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

variable (V W : TypeOneModule C q)

/-- The partial trace over the weight space of weight `y` of the first factor. -/
noncomputable def partialTrace (y : I → ℤ) :
    End ℂ (Borel.restrict C q V ⊗[ℂ] W) →ₗ[ℂ] End ℂ W :=
  TensorProduct.lift ((LinearMap.lsmul ℂ (End ℂ W)).comp
      (blockTrace (Borel.weightSpace C q (Borel.restrict C q V)) (Borel.weightCharacter C q y))) ∘ₗ
    (homTensorHomEquiv ℂ (Borel.restrict C q V) W (Borel.restrict C q V) W).symm.toLinearMap

/-- The partial trace of a tensor of two operators. -/
theorem partialTrace_map (y : I → ℤ) (f : End ℂ (Borel.restrict C q V)) (g : End ℂ W) :
    partialTrace V W y (TensorProduct.map f g) =
      blockTrace (Borel.weightSpace C q (Borel.restrict C q V)) (Borel.weightCharacter C q y) f •
        g := by
  have h : TensorProduct.map f g =
      homTensorHomEquiv ℂ (Borel.restrict C q V) W (Borel.restrict C q V) W (f ⊗ₜ g) := by
    rw [homTensorHomEquiv_apply, TensorProduct.homTensorHomMap_apply]
  rw [h, partialTrace, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

/-- The partial trace of a tensor of the algebras. -/
theorem partialTrace_pairEnd (y : I → ℤ) (t : borel C q ⊗[ℂ] QuantumLoop C q) :
    partialTrace V W y (pairEnd (Borel.restrict C q V) W t) =
      TensorProduct.lift ((LinearMap.lsmul ℂ (End ℂ W)).compl₁₂
        (weightTrace C q (Borel.restrict C q V) y) W.loopEnd.toLinearMap) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | tmul a x =>
    have h : pairEnd (Borel.restrict C q V) W (a ⊗ₜ x) =
        TensorProduct.map (Algebra.lsmul ℂ ℂ (Borel.restrict C q V) a) (W.loopEnd x) :=
      TensorProduct.ext' fun v w => pairEnd_tmul a x v w
    rw [h, partialTrace_map]
    rfl

variable {V W} {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}

/-- **The partial trace of a mode is a coefficient of the transfer matrix.** -/
theorem partialTrace_thetaMode (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (h : ℂ) (m : ℕ) (y : I → ℤ) :
    partialTrace V W y (thetaMode (Borel.restrict C q V) W Θ m) * cartanFactor C q h y W =
      twistedTrace C q Θ h (Borel.restrict C q V) W m y := by
  rw [transferCoefficient_def, ← partialTrace_pairEnd]
  congr 1
  set Φ := partialTrace V W y
  refine (Φ.toAddMonoidHom.map_finsum_mem'
    (finite_pairEnd_ne_zero (V := Borel.restrict C q V) (W := W) hC hq hΘ m)).trans ?_
  rw [finsum_mem_def, finsum_eq_single _ (imaginaryDegree C m) fun β hβ => ?_,
    Set.indicator_of_mem (show imaginaryDegree C m ∈ {β : Option I → ℕ | β none = m} from rfl)]
  · rfl
  by_cases hm : β none = m
  · rw [Set.indicator_of_mem (show β ∈ {β : Option I → ℕ | β none = m} from hm)]
    have hγ : degreeRoot C β ≠ 0 := fun h0 => hβ
      (degreeRoot_injOn C m hm rfl (h0.trans (degreeRoot_imaginaryDegree C m).symm))
    change Φ (pairEnd (Borel.restrict C q V) W (Θ β)) = 0
    rw [partialTrace_pairEnd]
    refine (Submodule.span_le (p := LinearMap.ker (TensorProduct.lift
      ((LinearMap.lsmul ℂ (End ℂ W)).compl₁₂ (weightTrace C q (Borel.restrict C q V) y)
        W.loopEnd.toLinearMap)))).2 ?_ (rMatrix_mem_span hΘ β)
    rintro _ ⟨l, l', hl, -, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
      weightTrace_eq, spaceTrace_eq_zero_of_adWeight hC hq (Baxter.iSup_weightSpace_restrict V) hγ
        (mem_adWeight_of_mem_raisingSpan (rMatrix_nodePair hΘ)
          (Submodule.subset_span ⟨l, hl, rfl⟩))]
    simp
  · exact Set.indicator_of_notMem (s := {β : Option I → ℕ | β none = m}) hm _

end GarsideBaxter.Transfer
