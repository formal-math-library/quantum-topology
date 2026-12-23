/-
Points of a group over the dual numbers.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.Charts
import Canon.Lemmas.FurtherProofs.BundleQuotient.OrbitDimension
import Canon.Lemmas.FurtherProofs.BundleQuotient.TangentPoint

/-!
# Tangent vectors of a group as points over the dual numbers

A point derivation is the derivative of a point over the dual numbers.  It keeps a point of a scheme
on which the group acts exactly if it is in the Lie algebra of the stabiliser.

## Main results

* `RightComodule.IsAlgebraCoaction.translate_dualPoint_eq_iff`: the stabiliser.
-/

noncomputable section

open Coalgebra HopfAlgebra TensorProduct

universe u

variable {k L B : Type u} [Field k] [CommRing L] [HopfAlgebra k L] [CommRing B] [Algebra k B]
  {P : RightComodule k L B} (hP : P.IsAlgebraCoaction)

/-- The translate of a point by `1 + ε ξ`. -/
theorem RightComodule.IsAlgebraCoaction.translate_dualPoint (x : B →ₐ[k] k)
    (ξ : PointDerivation k L) (b : B) :
    hP.translate ((Algebra.ofId k (TrivSqZeroExt k k)).comp x) ξ.dualPoint b =
      TrivSqZeroExt.inl (x b) + TrivSqZeroExt.inr (x (P.lieAction ξ b)) := by
  have h (z : B ⊗[k] L) : Algebra.TensorProduct.lift ((Algebra.ofId k (TrivSqZeroExt k k)).comp x)
      ξ.dualPoint (fun _ _ ↦ Commute.all _ _) z =
      TrivSqZeroExt.inl (x (TensorProduct.rid k B ((counit (R := k)).lTensor B z))) +
        TrivSqZeroExt.inr (x (TensorProduct.rid k B
          ((PointDerivation.toForm k L ξ).lTensor B z))) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b f =>
      refine TrivSqZeroExt.ext ?_ ?_ <;>
        simp [PointDerivation.dualPoint_apply, TrivSqZeroExt.algebraMap_eq_inl, mul_comm]
    | add y z hy hz =>
      simp only [map_add, hy, hz, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]
      abel
  refine (h (P.coact b)).trans ?_
  rw [P.rid_lTensor_counit_coact]
  rfl

/-- The points `1 + ε ξ` that keep a point are those of its stabiliser. -/
theorem RightComodule.IsAlgebraCoaction.translate_dualPoint_eq_iff {x : B →ₐ[k] k}
    {ξ : PointDerivation k L} :
    hP.translate ((Algebra.ofId k (TrivSqZeroExt k k)).comp x) ξ.dualPoint =
      (Algebra.ofId k (TrivSqZeroExt k k)).comp x ↔ ξ ∈ P.lieStabilizer x.toLinearMap := by
  rw [mem_lieStabilizer, AlgHom.ext_iff]
  refine forall_congr' fun b ↦ ?_
  rw [translate_dualPoint]
  simp [TrivSqZeroExt.ext_iff, TrivSqZeroExt.algebraMap_eq_inl]
