import Canon.Lemmas.KazhdanWenzl.BCD.MatrixModel.Charge
import Canon.Lemmas.Links3.Proofs.KazhdanWenzl.BraidDatumCharge
import Canon.Lemmas.Links3.Proofs.KazhdanWenzl.BraidDatumStrands
import Canon.Lemmas.Links3.Proofs.YangBaxter.CloseStrands

/-!
# The charged traces of a braiding datum

The proofs about braiding data on words take two traces of an array: the charged sum of its diagonal
coefficients, `KazhdanWenzl.BraidDatum.charged`, and its closure on the last strand by the cup and
the cap, `KazhdanWenzl.BraidDatum.close`. On the tensor powers of `V = ι → k` both are cases of the
official `Published3.YangBaxter.closeStrands`, which closes the last strands of an operator, each
with an endomorphism of `V`. Here this endomorphism is the charge of the Kauffman braiding.

The closure of the proofs is also defined for arrays between words of two lengths.

## Main results

* `Published3.Links.BraidDatum.closeStrands_eq_charged`: the charged sum closes all strands.
* `Published3.Links.BraidDatum.closeStrands_eq_close`: the closure of the last strand.
-/

open Matrix KazhdanWenzl KazhdanWenzl.WordArray

namespace Published3.Links.BraidDatum

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

/-- The matrix of the operator of an array. -/
theorem toMatrix_arrayOp (m n : ℕ) (f : Arr k ι) :
    LinearMap.toMatrix (wordBasis k ι m) (wordBasis k ι n) (arrayOp m n f) =
      of fun L K => f (List.ofFn K) (List.ofFn L) :=
  LinearMap.toMatrix_toLin _ _ _

variable {P : TubaWenzl.Param k} (B : BraidDatum P ι)

/-- The matrix of the charge is diagonal. -/
theorem toMatrix'_charge :
    LinearMap.toMatrix' (toKauffman B).charge.toLinearMap = diagonal B.μ := by
  ext i j
  rw [LinearMap.toMatrix'_apply, LinearEquiv.coe_coe, charge_toKauffman, diagonal_apply]
  by_cases h : i = j <;> simp [h]

/-- **The charged sum closes all strands.** The charged sum of the diagonal coefficients is the only
entry of the operator on no strands that is left when all strands are closed with the charge. -/
theorem closeStrands_eq_charged (n : ℕ) (f : Arr k ι) (a b : Fin 0 → ι) :
    YangBaxter.closeStrands
        (fun _ : Fin n => LinearMap.toMatrix' (toKauffman B).charge.toLinearMap)
        (LinearMap.toMatrix (wordBasis k ι (0 + n)) (wordBasis k ι (0 + n))
          (arrayOp (0 + n) (0 + n) f)) a b =
      B.charged n f := by
  rw [toMatrix'_charge, toMatrix_arrayOp, closeStrands_diagonal, B.charged_apply, words,
    Finset.sum_image List.ofFn_injective.injOn]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [of_apply, List.ofFn_fin_append, List.ofFn_fin_append]
  simp [wordWeight, List.map_ofFn, List.prod_ofFn]

/-- **The closure of the last strand.** The closure of the last strand by the cup and the cap is the
operator that is left when this strand is closed with the charge. -/
theorem closeStrands_eq_close (n : ℕ) (f : Arr k ι) :
    YangBaxter.closeStrands
        (fun _ : Fin 1 => LinearMap.toMatrix' (toKauffman B).charge.toLinearMap)
        (LinearMap.toMatrix (wordBasis k ι (n + 1)) (wordBasis k ι (n + 1))
          (arrayOp (n + 1) (n + 1) f)) =
      LinearMap.toMatrix (wordBasis k ι n) (wordBasis k ι n) (arrayOp n n (B.close n n f)) := by
  rw [toMatrix'_charge, toMatrix_arrayOp, toMatrix_arrayOp]
  ext a b
  refine (closeStrands_diagonal _ _ _ _).trans
    (Eq.trans ?_ (B.close_coeff f List.length_ofFn List.length_ofFn).symm)
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ fun x => ?_
  rw [of_apply, List.ofFn_fin_append, List.ofFn_fin_append]
  simp

end Published3.Links.BraidDatum
