/-
The twist eigenvalues of the typical modules: the proofs' scalar and the official one.
-/
import Canon.CategoryTheory.Linear.TwistEigenvalue
import Canon.Lemmas.QuantumGroup.UnrolledDuality
import Canon.Lemmas.QuantumGroup.UnrolledUniversal
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.ModelTwist
import Canon.QuantumGroup.UnrolledBraiding
import Canon.QuantumGroup.UnrolledTwist

/-!
# The twist eigenvalues of the typical modules

The twist scalars of the two edges of a pair in the model graph, coloured by `V_a` and `V_(a + 2s)`,
are the eigenvalues of the twist of the category of weight modules on these two modules.

## Main results

* `twistScalar_eq_simpleTwistEigenvalue`
-/

open CategoryTheory QuantumGroup.UnrolledSl2

namespace Published3.Links

variable (r : ℕ) [NeZero r]

/-- The twist scalar of an edge is the twist eigenvalue of the typical module of its colour. -/
theorem twistScalar_eq_simpleTwistEigenvalue (a : ℂ) (s : ℤ) (σ : Bool) :
    Canon.JohnsonModel.twistScalar r a s σ =
      simpleTwistEigenvalue ℂ ⟨WeightModuleB.twist r, WeightModuleB.isRibbon_of_ribbonSum _
        fun V v => (WeightModuleB.ribbonOperatorEquiv V).apply_symm_apply v⟩
        (typicalModule r (if σ then a + 2 * s else a))
        (typicalModule_smul_id_bijective (NeZero.pos r) _) := by
  set α : ℂ := if σ then a + 2 * s else a
  refine ((Equiv.symm_apply_eq _).2 ?_).symm
  refine ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (LinearMap.ext fun v => ?_))
  refine (LinearEquiv.symm_apply_eq (WeightModuleB.ribbonOperatorEquiv (typicalModule r α))).2 ?_
  show v = WeightModuleB.ribbonSum (typicalModule r α) (Canon.JohnsonModel.twistScalar r a s σ • v)
  have h : Canon.JohnsonModel.twistScalar r a s σ *
      CGP.qPow r ((r - 1 : ℕ) * (α + r - 1) - (α + r - 1) ^ 2 / 2) = 1 := by
    rw [Canon.JohnsonModel.twistScalar, Canon.qPow, CGP.qPow, ← Complex.exp_add,
      Nat.cast_pred (NeZero.pos r)]
    convert Complex.exp_zero using 2
    ring
  rw [map_smul, WeightModuleB.ribbonSum_typicalModule_apply, smul_smul, h, one_smul]

end Published3.Links
