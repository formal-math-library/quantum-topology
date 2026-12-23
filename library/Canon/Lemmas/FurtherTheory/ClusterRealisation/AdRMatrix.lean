import Canon.QuantumGroup.ClusterRealisation.RMatrix.Conjugation

/-!
# Lemmas on conjugation by the R-matrix

## Main results

* `FurtherTheory.ClusterRealisation.universalRImage_mul_ofCompletion`: the defining equation, free
  of inverses.
* `FurtherTheory.ClusterRealisation.adRMatrix_mul_quasiRMatrix`: conjugation by the R-matrix is
  that by the Cartan factor, followed by that by the quasi R-matrix.
* `FurtherTheory.ClusterRealisation.flipCompletion_mul`: the flip of the completion is
  multiplicative.
-/

namespace FurtherTheory.ClusterRealisation

open QuantumGroup.ClusterRealisation

variable {n : ℕ} {k : Type*} [Field k] {v : kˣ}

/-- `R x = Ad_R(x) R` in the extension by the Cartan factor. -/
theorem universalRImage_mul_ofCompletion (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1)
    (x : DoubleTorus k v n) :
    universalRImage v * ofCompletion v (toCompletion v x) =
      ofCompletion v (adRMatrix v hv x) * universalRImage v := by
  have h : ofCompletion v (adRMatrix v hv x) =
      ConjAct.toConjAct (universalRUnit v hv) • ofCompletion v (toCompletion v x) :=
    congrArg Subtype.val ((AlgEquiv.ofInjective (ofCompletion v)
      (ofCompletion_injective v n)).apply_symm_apply ⟨_, conj_universalRUnit_mem v hv x⟩)
  rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, Units.eq_mul_inv_iff_mul_eq] at h
  exact h.symm

/-- `Ad_R(x) R̄ = R̄ Ad_𝒦(x)`. -/
theorem adRMatrix_mul_quasiRMatrix (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1)
    (x : DoubleTorus k v n) :
    adRMatrix v hv x * quasiRMatrix v = quasiRMatrix v * toCompletion v (adCartan v x) := by
  have h := universalRImage_mul_ofCompletion hv x
  rw [universalRImage, mul_assoc, cartanFactor_mul_ofCompletion, ← mul_assoc, ← mul_assoc,
    ← map_mul, ← map_mul] at h
  exact (ofCompletion_injective v n ((cartanFactor v).isUnit.mul_right_cancel h)).symm

/-- The flip of the completion is multiplicative. -/
theorem flipCompletion_mul (x y : Completion k v n) :
    flipCompletion v (x * y) = flipCompletion v x * flipCompletion v y := by
  simpa using flipCompletion_list_prod (v := v) [x, y]

/-- The flip of the completion fixes `1`. -/
theorem flipCompletion_one : flipCompletion v (1 : Completion k v n) = 1 := by
  simpa using flipCompletion_list_prod (v := v) (n := n) []

end FurtherTheory.ClusterRealisation
