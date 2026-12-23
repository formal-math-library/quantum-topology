/-
The coevaluation of weight representations of the proofs and the official coevaluation.
-/
import Canon.Lemmas.Links2.Proofs.WeightRepresentation.Action

/-!
# Evaluation and coevaluation of weight representations

A weight representation over a field is a representation of the official quantum group, and its dual
is the official dual.  Under these identifications the coevaluation `1 ⟶ V ⊗ V*` and the evaluation
`V* ⊗ V ⟶ 1` of the proofs are the official ones of `HopfAlgebra.FDRep`.

## Main statements

* `Published2.Links.WeightRepresentation.map_coevaluation`: the coevaluations agree.
* `Published2.Links.WeightRepresentation.map_evaluation`: the evaluations agree.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Published2.Links.WeightRepresentation

universe u v w

variable {I : Type w} {X : Type v} [AddCommGroup X] {D : Canon.CartanDatum I}
  {R : Canon.RootDatum D X} {k : Type u} [Field k] {q : kˣ} (V : Canon.WeightRepresentation R q)
  (hq : ∀ i, ((q ^ D.d i : kˣ) : k) ≠ (((q ^ D.d i)⁻¹ : kˣ) : k))

/-- The tensor of the identity is the value of Mathlib's coevaluation at `1`. -/
theorem coevaluationTensor_eq : V.coevaluationTensor = _root_.coevaluation k V.space 1 := by
  refine V.tensorDualEquiv.injective ?_
  rw [Canon.WeightRepresentation.coevaluationTensor, LinearEquiv.apply_symm_apply]
  refine LinearMap.ext fun v => ?_
  simpa [coevaluation_apply_one, Canon.WeightRepresentation.tensorDualEquiv, dualTensorHomEquiv,
    dualTensorHom_apply] using ((Module.Basis.ofVectorSpace k V.space).sum_repr v).symm

/-- The coevaluation of a weight representation over a field is the official one of the
representation of the quantum group that it gives, with the unit, the dual and the tensor product of
the proofs identified with the official ones. -/
theorem map_coevaluation : (toFDRep hq).map V.coevaluation =
    (unitIso hq).inv ≫ HopfAlgebra.FDRep.coevaluation ((toFDRep hq).obj V) ≫
      ((toFDRep hq).obj V ◁ (dualIso V hq).hom) ≫ (tensorIso V V.dual hq).hom := by
  refine HopfAlgebra.FDRep.Hom.ext (LinearMap.ext_ring ?_)
  change (1 : k) • V.coevaluationTensor = TensorProduct.map LinearMap.id LinearMap.id
    (_root_.coevaluation k V.space 1)
  rw [one_smul, TensorProduct.map_id, coevaluationTensor_eq]
  rfl

/-- The evaluation of a weight representation over a field is the official one of the representation
of the quantum group that it gives, under the same identifications. -/
theorem map_evaluation : (toFDRep hq).map V.evaluation =
    (tensorIso V.dual V hq).inv ≫ ((dualIso V hq).inv ▷ (toFDRep hq).obj V) ≫
      HopfAlgebra.FDRep.evaluation ((toFDRep hq).obj V) ≫ (unitIso hq).hom :=
  HopfAlgebra.FDRep.Hom.ext (TensorProduct.ext' fun _ _ => rfl)

end Published2.Links.WeightRepresentation
