import Canon.Lemmas.Links.Proofs.ToricCode.Cocycle
import Canon.Lemmas.ToricCode.CodeSpace
import Canon.Published.ToricCode.LogicalState

/-!
# The basis states of the toric code, in two forms

The code space of the toric code on the square lattice on the torus has a basis of four vectors,
the sums of the cocycles with given sums along a horizontal and a vertical loop. The library has
the sums themselves, as `ToricCode.classVec`, and the unit vectors proportional to them, as
`Published.ToricCode.logicalState`.

## Main results

* `Published.Links.ToricCodeState.classVec_eq`: the factor between them is `√2 ^ (L ^ 2 - 1)`.
* `Published.Links.ToricCodeState.classVec_eq_logicalState_iff`: so they are equal only for `L = 1`.
-/

namespace Published.Links.ToricCodeState

open CombinatorialMapB

variable {L : ℕ} [NeZero L]

/-- The sum along the horizontal loop at height `y` is the sum over the row `y`. -/
theorem straightLoop_zero_dotProduct (y : ZMod L) (z : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    Published.ToricCode.straightLoop 0 y ⬝ᵥ z = ToricCode.rowSum z y := by
  simp [dotProduct, Published.ToricCode.straightLoop, ToricCode.rowSum,
    Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The sum along the vertical loop at the abscissa `x` is the sum over the column `x`. -/
theorem straightLoop_one_dotProduct (x : ZMod L) (z : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    Published.ToricCode.straightLoop 1 x ⬝ᵥ z = ToricCode.colSum z x := by
  simp [dotProduct, Published.ToricCode.straightLoop, ToricCode.colSum,
    Fintype.sum_prod_type, Fin.sum_univ_two]

variable (L) in
/-- **The two forms of the basis states of the toric code are proportional**: the sum
`ToricCode.classVec` of the cocycles in a class is `√2 ^ (L ^ 2 - 1)` times the unit vector
`Published.ToricCode.logicalState` of the same class. -/
theorem classVec_eq (q : ZMod 2 × ZMod 2) : ToricCode.classVec L q =
    (√2 ^ (L ^ 2 - 1) : ℝ) • Published.ToricCode.logicalState L q.1 q.2 := by
  classical
  rw [Published.ToricCode.logicalState, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  ext z
  rw [ToricCode.classVec_apply]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.single_apply, Finset.sum_ite_eq,
    Finset.mem_filter, Finset.mem_univ, true_and, ← ToricCodeCocycle.isCocycle_iff,
    straightLoop_zero_dotProduct, straightLoop_one_dotProduct]

/-- The sum `ToricCode.classVec` is itself a unit vector, and so `Published.ToricCode.logicalState`,
only for `L = 1`, where each class has a single cocycle. -/
theorem classVec_eq_logicalState_iff (q : ZMod 2 × ZMod 2) :
    ToricCode.classVec L q = Published.ToricCode.logicalState L q.1 q.2 ↔ L = 1 := by
  refine ⟨fun h => ?_, fun h => by simp [classVec_eq, h]⟩
  have h1 := congrArg (fun v => v.ofLp (ToricCode.classRep 0 0 q)) (classVec_eq L q)
  rw [← h] at h1
  simp only [PiLp.smul_apply, ToricCode.classVec_apply_classRep, if_true, Complex.real_smul,
    mul_one] at h1
  have h2 : √2 ^ (L ^ 2 - 1) = 1 := by exact_mod_cast h1.symm
  have h3 : L ^ 2 - 1 = 0 := by
    by_contra h0
    exact (one_lt_pow₀ (Real.lt_sqrt_of_sq_lt (by norm_num)) h0).ne' h2
  have h4 : 0 < L := Nat.pos_of_neZero L
  nlinarith [Nat.sub_eq_zero_iff_le.1 h3]

end Published.Links.ToricCodeState
