/-
The standard R-matrix of the proofs is the official universal R-matrix.
-/
import Canon.Lemmas.SharedLemmasB.DrinfeldRMatrixFlip
import Canon.Lemmas.Links2.Proofs.QuantumGroup.FormalRMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.UniversalR.Existence

/-!
# The standard R-matrix of the quantum group over formal power series

The predicate `Canon.FormalQuantumGroup.IsStandardRMatrix` of the proofs on series over the tensor
square of a free algebra holds exactly for the series whose class is the official universal
R-matrix `D Θ⁻¹` of the `h`-adic quantum group at `v = e^{h/2}`. The flip of this R-matrix is
Drinfeld's, for the opposite coproduct.

## Main statements

* `Published2.Links.FormalUh.isStandardRMatrix_iff`: the series of `universalRMatrix`.
* `Published2.Links.FormalUh.isStandardRMatrix_iff_isDrinfeldRMatrix`: over a field, the flip is
  Drinfeld's universal R-matrix.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open scoped TensorProduct

namespace Published2.Links.FormalUh

open QuantumGroup (CartanDatum UhB)
open QuantumGroup.UhB (halfParameter)

variable {I : Type*} [Fintype I] [DecidableEq I]

section Ring

variable {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {d : I → kˣ}
  (hd : ∀ i, (d i : k) = C.d i)

/-- The universal R-matrix of a word in the proofs is the official one. -/
theorem square_universalRMatrix_eq (hC : C.IsFiniteType) (w : {w : List I // C.IsLongestWord w}) :
    square hd (UhB.universalRMatrix k C hC w) =
      tensorMk C.toOther.a d (universalRMatrix C.toOther.a d w) := by
  refine (square_rMatrixOp hd hC w).trans (congrArg (tensorMk C.toOther.a d) ?_)
  rw [universalRMatrix]
  refine congrArg _ (Hopf.ringInverse_eq_of_mul_eq_one ?_ ?_).symm
  · rw [PowerSeries.mul_invOfUnit _ _ (by simpa using constantCoeff_quasiRMatrix C.toOther.a d w)]
  · rw [PowerSeries.invOfUnit_mul _ _ (by simpa using constantCoeff_quasiRMatrix C.toOther.a d w)]

/-- A series over the tensor square of the free algebra is a standard R-matrix of the proofs
exactly when its class is the official universal R-matrix `D Θ⁻¹` at `v = e^{h/2}`, for every
Cartan datum of finite type with its symmetrisers as scalings and every longest word. -/
theorem isStandardRMatrix_iff (hC : C.IsFiniteType) (w : {w : List I // C.IsLongestWord w})
    (R : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    IsStandardRMatrix C.toOther.a d R ↔
      tensorMk C.toOther.a d R = square hd (UhB.universalRMatrix k C hC w) := by
  have hsym : ∀ i j, (d i : k) * C.toOther.a i j = d j * C.toOther.a j i := fun i j => by
    rw [hd, hd]
    exact_mod_cast congrArg (Int.cast : ℤ → k) (C.symm i j)
  have hU := isUniversalR_universalRMatrix (k := k) (C.isFiniteType_toOther hC) hsym
    (C.isLongestWord_toOther w.2)
  rw [square_universalRMatrix_eq, tensorMk_eq_tensorMk_iff]
  refine ⟨fun h => h.sub_mem hU, fun h => ⟨hU.exists_word, ?_, hsym⟩⟩
  obtain ⟨M, hM, hR⟩ := hU.mul_quasiRMatrix
  refine ⟨M, hM, fun D w' ha hw' => ?_⟩
  have := add_mem (TwoSidedIdeal.mul_mem_right _ _ (quasiRMatrix C.toOther.a d w') h)
    (hR D w' ha hw')
  rwa [sub_mul, sub_add_sub_cancel] at this

end Ring

/-- Over a field of characteristic zero a series is a standard R-matrix of the proofs exactly when
the flip of its class is Drinfeld's universal R-matrix, which belongs to the opposite coproduct. -/
theorem isStandardRMatrix_iff_isDrinfeldRMatrix {k : Type*} [Field k] [CharZero k]
    {C : CartanDatum I} {d : I → kˣ} (hd : ∀ i, (d i : k) = C.d i) (hC : C.IsFiniteType)
    (R : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    IsStandardRMatrix C.toOther.a d R ↔
      UhB.IsDrinfeldRMatrix k C (halfParameter k) hC
        (Hadic.completedTensorComm k (UhB k C (halfParameter k)) (UhB k C (halfParameter k))
          ((square hd).symm (tensorMk C.toOther.a d R))) := by
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  rw [isStandardRMatrix_iff hd hC ⟨w, hw⟩,
    SharedLemmasB.DrinfeldRMatrixFlip.isDrinfeldRMatrix_iff_eq_comm_universalRMatrix k C hC ⟨w, hw⟩,
    (Function.LeftInverse.injective (Hadic.completedTensorComm_completedTensorComm k)).eq_iff,
    AlgEquiv.symm_apply_eq]

end Published2.Links.FormalUh
