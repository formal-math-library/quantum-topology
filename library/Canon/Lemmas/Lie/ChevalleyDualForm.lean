import Canon.Lemmas.Lie.BasisRootBase
import Canon.Lemmas.Lie.Sl2TraceForm
import Canon.Lemmas.Lie.Sp4Chevalley

/-!
# Square lengths of the simple roots of `sl₂` and `sp₄`

The inner products of the simple roots of the Chevalley generators of `sl₂` and of `sp₄` in
the forms that multiples of the trace form induce on the dual of the Cartan subalgebra,
`LieSubalgebra.dualForm`.

* `sl₂`: in `c • tr (x y)` the root has square length `2 / c`; in the form `tr (x yᵀ)`, which is
  not invariant, it has square length `2`.
* `sp₄`: in `c • tr (x y)` the simple roots have the inner products
  `(α_i, α_j) = α_i (h_j) / (c * tr (f_j e_j))`, with `tr (f_0 e_0) = 2` and `tr (f_1 e_1) = 1`:
  in half the trace form the square lengths are `2` and `4`, and `(α_0, α_1) = -2`.
-/

namespace LieAlgebra

namespace Sl2Chevalley

open SpecialLinear

attribute [local instance] LieRing.ofAssociativeRing

variable (K : Type*) [Field K] [CharZero K]

omit [CharZero K] in
/-- The trace form of `sl₂` has the value `1` on `f`, `e`. -/
theorem traceForm_f_e : traceForm K (f K) (e K) = 1 := by
  rw [traceForm_apply]
  simp [e, f, val_single]

omit [CharZero K] in
/-- A multiple of the trace form of `sl₂` is invariant. -/
theorem lieInvariant_smul_traceForm (c : K) :
    (c • traceForm K).lieInvariant (sl (Fin 2) K) := fun x y z => by
  simp only [LinearMap.smul_apply, lieInvariant_traceForm K x y z, smul_neg]

/-- In the form that `c • tr (x y)` induces on the dual of the Cartan subalgebra of `sl₂` the
root has square length `2 / c`. -/
theorem dualForm_smul_traceForm {c : K} (hc : c ≠ 0) :
    (cartan K).dualForm (c • traceForm K) ((basis K).baseSupp ()) ((basis K).baseSupp ()) =
      2 / c := by
  have h1 : ∀ j, (c • traceForm K) ((basis K).f j) ((basis K).e j) = c := fun _ => by
    change (c • traceForm K) (f K) (e K) = c
    rw [LinearMap.smul_apply, LinearMap.smul_apply, traceForm_f_e, smul_eq_mul, mul_one]
  rw [(basis K).dualForm_baseSupp_of_lieInvariant (lieInvariant_smul_traceForm K c)
    (fun j => by rw [h1 j]; exact hc), h1]
  simp [basis]

/-- In the form that `tr (x yᵀ)` induces on the dual of the Cartan subalgebra of `sl₂` the root
has square length `2`. -/
theorem dualForm_entryForm :
    (cartan K).dualForm (entryForm K) ((basis K).baseSupp ()) ((basis K).baseSupp ()) = 2 := by
  rw [(basis K).dualForm_baseSupp_of_apply_eq (fun j => (basis K).h' j)
    (fun j x => (basis K).apply_eq_baseSupp_of_forall_apply_h (h K) j (fun k => by
      change entryForm K (h K) (h K) = _
      rw [entryForm_h_h]
      simp [basis]) x)]
  exact entryForm_h_h K

end Sl2Chevalley

namespace Sp4Chevalley

attribute [local instance] LieRing.ofAssociativeRing

/-- The trace form of `sp₄` has the values `tr (f_0 e_0) = 2` and `tr (f_1 e_1) = 1`. -/
theorem traceForm_f_e (i : Fin 2) : traceForm (f i) (e i) = ![2, 1] i := by
  fin_cases i <;> norm_num [f, e, traceForm_spFour]

/-- A multiple of the trace form of `sp₄` is invariant. -/
theorem lieInvariant_smul_traceForm (c : ℚ) :
    (c • traceForm).lieInvariant (LieAlgebra.Symplectic.sp (Fin 2) ℚ) := fun x y z => by
  simp only [LinearMap.smul_apply, lieInvariant_traceForm x y z, smul_neg]

/-- In the form that `c • tr (x y)` induces on the dual of the Cartan subalgebra of `sp₄` the
simple roots have the inner products `(α_i, α_j) = α_i (h_j) / (c * tr (f_j e_j))`. -/
theorem dualForm_smul_traceForm {c : ℚ} (hc : c ≠ 0) (i j : Fin 2) :
    cartan.dualForm (c • traceForm) (basis.baseSupp i) (basis.baseSupp j) =
      basis.A i j / (c * ![2, 1] j) := by
  have h1 : ∀ j, (c • traceForm) (basis.f j) (basis.e j) = c * ![2, 1] j := fun j => by
    change (c • traceForm) (f j) (e j) = _
    rw [LinearMap.smul_apply, LinearMap.smul_apply, traceForm_f_e, smul_eq_mul]
  rw [basis.dualForm_baseSupp_of_lieInvariant (lieInvariant_smul_traceForm c)
    (fun j => by rw [h1 j]; fin_cases j <;> simpa using hc), h1]

/-- In half the trace form of `sp₄` the simple roots have the square lengths `2` and `4` and
the inner product `-2`. -/
theorem dualForm_half_traceForm :
    cartan.dualForm ((1 / 2 : ℚ) • traceForm) (basis.baseSupp 0) (basis.baseSupp 0) = 2 ∧
      cartan.dualForm ((1 / 2 : ℚ) • traceForm) (basis.baseSupp 1) (basis.baseSupp 1) = 4 ∧
      cartan.dualForm ((1 / 2 : ℚ) • traceForm) (basis.baseSupp 0) (basis.baseSupp 1) = -2 ∧
      cartan.dualForm ((1 / 2 : ℚ) • traceForm) (basis.baseSupp 1) (basis.baseSupp 0) = -2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [dualForm_smul_traceForm (by norm_num)] <;>
    norm_num [basis]

end Sp4Chevalley

end LieAlgebra
