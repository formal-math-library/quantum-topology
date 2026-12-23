/-
Enhanced Yang–Baxter operators, their braid representations and their numbers of braids agree.
-/
import Canon.Lemmas.SharedLemmasB.BraidWordOperators
import Canon.Lemmas.SharedLemmasB.Proofs.BraidExponent
import Canon.Lemmas.YangBaxter.OpenStrand
import Canon.Other.Proofs.QuantumInvariant.YangBaxter

/-!
# Enhanced Yang–Baxter operators

An enhanced Yang–Baxter operator `(R, μ, a, b)` is defined three times:
`Canon.EnhancedYangBaxterOperator k V` over a commutative ring `k`, for finite free modules `V`;
`EnhancedYangBaxterOperator K V` over a field `K`, for non-zero finite-dimensional spaces `V`; and
`YangBaxter.EnhancedYangBaxterOperator V` over `ℂ`, for finite-dimensional spaces `V`.  Where two of
them are defined they are the same quadruples, and they give the same representations of the braid
groups and the same numbers of braids.

## Main results

* `Published.Links.EnhancedOperator.fieldEquiv`, `Published.Links.EnhancedOperator.complexEquiv`:
  the quadruples correspond, with the same `R`, `μ`, `a` and `b`.
* `Published.Links.EnhancedOperator.braidRepresentation_fieldEquiv`,
  `Published.Links.EnhancedOperator.braidRep_complexEquiv`: so do the representations.
* `Published.Links.EnhancedOperator.invariant_complexEquiv`: so do the numbers of braids.
-/

open TensorProduct

noncomputable section

namespace Published.Links.EnhancedOperator

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The Yang–Baxter equation on `(V ⊗ V) ⊗ V` is the one on `V ⊗ (V ⊗ V)`. -/
theorem yangBaxter_iff (R : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) :
    R.toLinearMap.rTensor V * (TensorProduct.assoc K V V V).symm.conj (R.toLinearMap.lTensor V) *
          R.toLinearMap.rTensor V =
        (TensorProduct.assoc K V V V).symm.conj (R.toLinearMap.lTensor V) *
            R.toLinearMap.rTensor V *
          (TensorProduct.assoc K V V V).symm.conj (R.toLinearMap.lTensor V) ↔
      (TensorProduct.assoc K V V V).conj (R.toLinearMap.rTensor V) * R.toLinearMap.lTensor V *
          (TensorProduct.assoc K V V V).conj (R.toLinearMap.rTensor V) =
        R.toLinearMap.lTensor V * (TensorProduct.assoc K V V V).conj (R.toLinearMap.rTensor V) *
          R.toLinearMap.lTensor V :=
  (SharedLemmasB.isYangBaxterOperator_iff R).symm

variable [FiniteDimensional K V]

/-- `Canon.EnhancedYangBaxterOperator` agrees with `EnhancedYangBaxterOperator`: over a field and on
a non-zero space, the only case of the second, the quadruples `(R, μ, a, b)` of the two are the
same. -/
@[simps]
def fieldEquiv [Nontrivial V] :
    Canon.EnhancedYangBaxterOperator K V ≃ EnhancedYangBaxterOperator K V where
  toFun e :=
    { R := e.R
      μ := e.μ
      a := e.a
      b := e.b
      yangBaxter := (yangBaxter_iff e.R).1 e.yangBaxter
      commute_map_μ := e.commute_map
      partialTrace_R := e.partialTrace_R
      partialTrace_R_symm := e.partialTrace_R_symm }
  invFun e :=
    { R := e.R
      μ := e.μ
      a := e.a
      b := e.b
      yangBaxter := (yangBaxter_iff e.R).2 e.yangBaxter
      commute_map := e.commute_map_μ
      partialTrace_R := e.partialTrace_R
      partialTrace_R_symm := e.partialTrace_R_symm }
  left_inv _ := rfl
  right_inv _ := rfl

/-- An operator of `V ⊗ V` acts in the same way on two neighbouring factors of a tensor power. -/
theorem adjacentSite_eq_pairMap (n : ℕ) (i : Fin (n - 1)) (X : Module.End K (V ⊗[K] V)) :
    YangBaxter.adjacentSite K V n i X =
      Canon.pairMap X (Canon.EnhancedYangBaxterOperator.left_ne_right i) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  refine (YangBaxter.adjacentSite_tprod n i X v).trans
    (Eq.trans ?_ (Canon.pairMap_tprod X _ v).symm)
  exact DFunLike.congr_fun (YangBaxter.eq_insertTwo _ v _
    fun x y => Canon.insertPair_tmul _ v x y).symm _

/-- `Canon.EnhancedYangBaxterOperator.braidRep` agrees with
`EnhancedYangBaxterOperator.braidRepresentation`: corresponding quadruples give the same operator
for every braid. -/
theorem braidRepresentation_fieldEquiv [Nontrivial V] (e : Canon.EnhancedYangBaxterOperator K V)
    (n : ℕ) (β : Braid.BraidGroup n) :
    ((fieldEquiv e).braidRepresentation n β).toLinearMap =
      (e.braidRep n (Bridge.Braid.groupEquiv n β)).val := by
  have h : (LinearMap.GeneralLinearGroup.generalLinearEquiv K (⨂[K]^n V)).symm.toMonoidHom.comp
      ((fieldEquiv e).braidRepresentation n) =
      (e.braidRep n).comp (Bridge.Braid.groupEquiv n).toMonoidHom := by
    refine Braid.BraidGroup.hom_ext fun i => Units.ext ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
      MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MonoidHom.coe_coe,
      Bridge.Braid.groupEquiv_σ, Canon.EnhancedYangBaxterOperator.braidRep_σ,
      EnhancedYangBaxterOperator.braidRepresentation, MonoidHom.comp_apply,
      Braid.BraidGroup.lift_σ]
    exact adjacentSite_eq_pairMap n i e.R.toLinearMap
  exact congrArg Units.val (DFunLike.congr_fun h β)

end Field

section Complex

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- `Canon.EnhancedYangBaxterOperator` agrees with `YangBaxter.EnhancedYangBaxterOperator`: over
the complex numbers, the only case of the second, the quadruples `(R, μ, a, b)` of the two are the
same. -/
@[simps]
def complexEquiv :
    Canon.EnhancedYangBaxterOperator ℂ V ≃ YangBaxter.EnhancedYangBaxterOperator V where
  toFun e :=
    { R := e.R
      μ := e.μ
      a := e.a
      b := e.b
      yang_baxter := e.yangBaxter
      comm := e.commute_map
      trace_R := by
        rw [← OpenStrand.partialTrace_eq_partialTraceRight, ← Units.val_mul]
        exact e.partialTrace_R
      trace_R_symm := by
        rw [← OpenStrand.partialTrace_eq_partialTraceRight, ← Units.val_inv_eq_inv_val,
          ← Units.val_mul]
        exact e.partialTrace_R_symm }
  invFun e :=
    { R := e.R
      μ := e.μ
      a := e.a
      b := e.b
      yangBaxter := e.yang_baxter
      commute_map := e.comm
      partialTrace_R := by
        have h := e.trace_R
        rw [← OpenStrand.partialTrace_eq_partialTraceRight, ← Units.val_mul] at h
        exact h
      partialTrace_R_symm := by
        have h := e.trace_R_symm
        rw [← OpenStrand.partialTrace_eq_partialTraceRight, ← Units.val_inv_eq_inv_val,
          ← Units.val_mul] at h
        exact h }
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Canon.EnhancedYangBaxterOperator.braidRep` agrees with
`YangBaxter.EnhancedYangBaxterOperator.braidRep`: corresponding quadruples give the same
representation of every braid group, for the isomorphism of the two braid groups that keeps the
generators. -/
theorem braidRep_complexEquiv (e : Canon.EnhancedYangBaxterOperator ℂ V) (n : ℕ)
    (β : Braid.BraidGroup n) :
    (complexEquiv e).braidRep n β = e.braidRep n (Bridge.Braid.groupEquiv n β) := by
  refine DFunLike.congr_fun (Braid.BraidGroup.hom_ext (φ := (complexEquiv e).braidRep n)
    (ψ := (e.braidRep n).comp (Bridge.Braid.groupEquiv n).toMonoidHom)
    fun i => Units.ext ?_) β
  rw [YangBaxter.EnhancedYangBaxterOperator.braidRep, Braid.BraidGroup.lift_σ,
    MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, Bridge.Braid.groupEquiv_σ,
    Canon.EnhancedYangBaxterOperator.braidRep_σ]
  exact adjacentSite_eq_pairMap n i e.R.toLinearMap

/-- `Canon.EnhancedYangBaxterOperator.invariant` agrees with
`YangBaxter.EnhancedYangBaxterOperator.invariant`: corresponding quadruples attach the same number
to every braid. -/
theorem invariant_complexEquiv (e : Canon.EnhancedYangBaxterOperator ℂ V) {n : ℕ}
    (β : Braid.BraidGroup n) :
    (complexEquiv e).invariant β = e.invariant (Bridge.Braid.groupEquiv n β) := by
  rw [YangBaxter.EnhancedYangBaxterOperator.invariant, braidRep_complexEquiv,
    Canon.EnhancedYangBaxterOperator.invariant, SharedLemmasB.exponentSum_groupEquiv]
  simp [Module.End.mul_eq_comp]

end Complex

end Published.Links.EnhancedOperator
