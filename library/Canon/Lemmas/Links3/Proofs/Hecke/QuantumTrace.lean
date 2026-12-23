/-
The pivot trace of the Hecke algebra on words as the quantum trace on the tensor power.
-/
import Canon.Lemmas.Hecke.GenericSemisimple
import Canon.Lemmas.Hecke.PivotTrace
import Canon.Lemmas.Links3.Hecke.QuantumTrace
import Canon.Lemmas.QuantumSchurWeyl.Transport
import Canon.Published.Hecke.TensorSpace
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# The quantum trace on words

The Hecke algebra acts on the tensor power of `V = K^N`, and the quantum trace of this action over
the tensor power is a scalar. The proofs about the `sl_N` invariants compute this scalar for the
Hecke algebra with the relation `T² = (t - 1) T + t`, `t = s²`, as a weighted trace on the
combinations of words. The enhancement of the R-matrix has the weights of the letters on its
diagonal, and after the scaling of the generators by `s` the weighted trace is the quantum trace.

## Main results

* `Published3.Links.HeckeTrace.vectorEnhancement_eq`
* `Published3.Links.HeckeTrace.exists_quantumTrace_eq`
-/

open HeckeAlgebraB HeckeAlgebraB.TensorRep QuantumSchurWeyl
open Published.Hecke (tensorRep)

open scoped TensorProduct

namespace Published3.Links.HeckeTrace

variable {K : Type*} [Field K] {s : K}

/-- **The enhancement is the diagonal operator of the pivot weights.** -/
theorem vectorEnhancement_eq (hs : s ≠ 0) (N : ℕ) :
    vectorEnhancement (Units.mk0 s hs) N = Matrix.toLin' (Matrix.diagonal (pivotWt s N)) := by
  rw [vectorEnhancement]
  congr 2
  funext a
  exact (pivotWt_eq_zp hs N a).symm

/-- The enhancement in every factor, in the basis of words. -/
private theorem toWords_enhancement (hs : s ≠ 0) (N n : ℕ) (f : Fin n → Fin N) :
    toWords K N n (PiTensorProduct.map fun _ => vectorEnhancement (Units.mk0 s hs) N) (bas f) =
      (∏ j, pivotWt s N (f j)) • bas f := by
  have h : ∀ a : Fin N, vectorEnhancement (Units.mk0 s hs) N (Pi.basisFun K (Fin N) a) =
      pivotWt s N a • Pi.basisFun K (Fin N) a := fun a => by
    rw [vectorEnhancement_eq, Matrix.toLin'_apply, Pi.basisFun_apply]
    ext b
    rcases eq_or_ne b a with rfl | hb
    · simp [Matrix.mulVec_diagonal]
    · simp [Matrix.mulVec_diagonal, hb]
  rw [toWords_bas, PiTensorProduct.map_tprod]
  simp only [h]
  rw [MultilinearMap.map_smul_univ, map_smul, wordEquiv_tprod]

/-- The trace of an operator on the tensor power as a sum over the words. -/
private theorem trace_eq_sum {N n : ℕ} (A : Module.End K (⨂[K]^n (Fin N → K))) :
    LinearMap.trace K _ A = ∑ f, toWords K N n A (bas f) f := by
  classical
  rw [← LinearMap.trace_conj' A (wordEquiv K N n), LinearMap.trace_eq_matrix_trace K
    (Finsupp.basisSingleOne (R := K) (ι := Fin n → Fin N)), Matrix.trace]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Finsupp.coe_basisSingleOne]
  rfl

/-- The weighted trace on the tensor power as a weighted trace on words. -/
private theorem trace_mul_enhancement (hs : s ≠ 0) (N n : ℕ)
    (A : Module.End K (⨂[K]^n (Fin N → K))) :
    LinearMap.trace K _
        (A * PiTensorProduct.map fun _ => vectorEnhancement (Units.mk0 s hs) N) =
      wordTrace (pivotWt s N) n (toWords K N n A) := by
  rw [trace_eq_sum, wordTrace_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_mul, Module.End.mul_apply, toWords_enhancement, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- Equal parameters identify the generators. -/
private theorem congrParam_T {a a' b b' : K} (ha : a = a') (hb : b = b') {n : ℕ}
    (i : Fin (n - 1)) : congrParam n ha hb (T a b i) = T a' b' i := by
  subst ha hb
  rfl

/-- **The pivot trace is the quantum trace.** There is an isomorphism `φ` of the Hecke algebras that
scales every generator by `s⁻¹`, such that the quantum trace of the action of `x` on the tensor
power is the pivot trace on words of `φ x`. -/
theorem exists_quantumTrace_eq (hs : s ≠ 0) {t : K} (ht : s * s = t) (N n : ℕ) :
    ∃ φ : HeckeAlgebraB K ((Units.mk0 s hs : Kˣ) - (((Units.mk0 s hs)⁻¹ : Kˣ) : K)) 1 n ≃ₐ[K]
        HeckeAlgebraB K (t - 1) t n,
      (∀ i, φ (T _ _ i) = s⁻¹ • T _ _ i) ∧
        ∀ x, quantumTrace K (⨂[K]^n (Fin N → K))
            (PiTensorProduct.map fun _ => vectorEnhancement (Units.mk0 s hs) N)
            ((tensorRep (Units.mk0 s hs) N n x).lTensor K) =
          pivotTrace N t s ht n (φ x) • 1 := by
  subst ht
  let φ := (rescale n (Units.mk0 s hs) ((Units.mk0 s hs : Kˣ) -
    (((Units.mk0 s hs)⁻¹ : Kˣ) : K)) 1).trans (congrParam n (a' := s * s - 1) (b' := s * s)
      (by simp [mul_sub, hs]) (by simp [sq]))
  have hφ : ∀ i, φ (T _ _ i) = s⁻¹ • T _ _ i := fun i => by
    change congrParam n _ _ (rescaleHom n _ _ _ (T _ _ i)) = _
    rw [rescaleHom_T, map_smul, congrParam_T, Units.val_inv_eq_inv_val, Units.val_mk0]
  have h : (rep (I := Fin N) (s * s) s (fun _ => s * s) rfl (fun _ => Or.inl rfl) n).comp
      φ.toAlgHom = (toWords K N n).toAlgHom.comp (tensorRep (Units.mk0 s hs) N n) :=
    algHom_ext _ _ fun i => by
      refine (congrArg (rep (I := Fin N) (s * s) s (fun _ => s * s) rfl (fun _ => Or.inl rfl) n)
        (hφ i)).trans ?_
      rw [map_smul, rep_T]
      refine Eq.trans ?_ (congrArg (toWords K N n) (lift_T _ _ _ _ _ _ i)).symm
      exact (conj_adjacentOperator (Units.mk0 s hs) i).symm
  refine ⟨φ, hφ, fun x => (quantumTrace_lTensor _ _).trans (congrArg (· • 1) ?_)⟩
  exact (trace_mul_enhancement hs N n _).trans
    (congrArg (wordTrace (pivotWt s N) n) (DFunLike.congr_fun h x)).symm

end Published3.Links.HeckeTrace
