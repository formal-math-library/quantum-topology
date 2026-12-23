import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Lie.InvariantForm
import Canon.Lemmas.Lie.Sl2Chevalley

/-!
# The trace form of `sl₂`

The trace form `(x, y) ↦ tr (x y)` of the Lie algebra of `2 × 2` matrices of trace zero: its
values in coordinates, its symmetry, invariance and nondegeneracy, and its value `2` on the
Cartan element `h`.  For comparison, the form `(x, y) ↦ tr (x yᵀ)`, which is symmetric and
nondegenerate and has the same value on `h` but vanishes on the pair `e`, `f`.

## Main definitions

* `LieAlgebra.Sl2Chevalley.traceForm`: the trace form of `sl₂`.
* `LieAlgebra.Sl2Chevalley.entryForm`: the form `tr (x yᵀ)` of `sl₂`.
-/

namespace LieAlgebra

namespace Sl2Chevalley

open SpecialLinear

attribute [local instance] LieRing.ofAssociativeRing

variable (K : Type*) [Field K]

/-- The trace form `(x, y) ↦ tr (x y)` of `sl₂`. -/
def traceForm : LinearMap.BilinForm K (sl (Fin 2) K) :=
  ((LinearMap.mul K (Matrix (Fin 2) (Fin 2) K)).compr₂
    (Matrix.traceLinearMap (Fin 2) K K)).compl₁₂
    (sl (Fin 2) K).toSubmodule.subtype (sl (Fin 2) K).toSubmodule.subtype

/-- The trace form of `sl₂` in the three coordinates of a matrix of trace zero. -/
theorem traceForm_apply (x y : sl (Fin 2) K) :
    traceForm K x y =
      2 * x.val 0 0 * y.val 0 0 + x.val 0 1 * y.val 1 0 + x.val 1 0 * y.val 0 1 := by
  change Matrix.trace (x.val * y.val) = _
  rw [Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, val_one_one K x,
    val_one_one K y]
  ring

/-- The trace form of `sl₂` is symmetric. -/
theorem isSymm_traceForm : (traceForm K).IsSymm :=
  ⟨fun x y => Matrix.trace_mul_comm x.val y.val⟩

/-- The trace form of `sl₂` is invariant. -/
theorem lieInvariant_traceForm : (traceForm K).lieInvariant (sl (Fin 2) K) := by
  intro x y z
  change Matrix.trace ((x.val * y.val - y.val * x.val) * z.val) =
    -Matrix.trace (y.val * (x.val * z.val - z.val * x.val))
  rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, neg_sub, Matrix.mul_assoc x.val,
    Matrix.trace_mul_comm x.val, Matrix.mul_assoc y.val z.val, Matrix.mul_assoc y.val x.val]

/-- The trace form of `sl₂` has the value `2` on the Cartan element `h`. -/
theorem traceForm_h_h : traceForm K (h K) (h K) = 2 := by
  rw [traceForm_apply]
  simp [h, val_singleSubSingle]

/-- The trace form of `sl₂` is nondegenerate in characteristic zero. -/
theorem nondegenerate_traceForm [CharZero K] : (traceForm K).Nondegenerate := by
  refine (isSymm_traceForm K).isRefl.nondegenerate_iff_separatingLeft.2 fun x hx => ?_
  have hh := hx (h K)
  have he := hx (e K)
  have hf := hx (f K)
  rw [traceForm_apply] at hh he hf
  simp [h, e, f, val_singleSubSingle, val_single] at hh he hf
  rw [decomp K x, hh, he, hf]
  simp

/-- The form `(x, y) ↦ tr (x yᵀ)` of `sl₂`. -/
def entryForm : LinearMap.BilinForm K (sl (Fin 2) K) :=
  ((LinearMap.mul K (Matrix (Fin 2) (Fin 2) K)).compr₂
    (Matrix.traceLinearMap (Fin 2) K K)).compl₁₂
    (sl (Fin 2) K).toSubmodule.subtype
    ((Matrix.transposeLinearEquiv (Fin 2) (Fin 2) K K).toLinearMap ∘ₗ
      (sl (Fin 2) K).toSubmodule.subtype)

/-- The form `tr (x yᵀ)` of `sl₂` is symmetric. -/
theorem isSymm_entryForm : (entryForm K).IsSymm := by
  refine ⟨fun x y => ?_⟩
  change Matrix.trace (x.val * y.val.transpose) = Matrix.trace (y.val * x.val.transpose)
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The form `tr (x yᵀ)` of `sl₂` in the three coordinates of a matrix of trace zero. -/
theorem entryForm_apply (x y : sl (Fin 2) K) :
    entryForm K x y =
      2 * x.val 0 0 * y.val 0 0 + x.val 0 1 * y.val 0 1 + x.val 1 0 * y.val 1 0 := by
  change Matrix.trace (x.val * y.val.transpose) = _
  rw [Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    val_one_one K x, val_one_one K y]
  ring

/-- The form `tr (x yᵀ)` of `sl₂` is nondegenerate in characteristic zero. -/
theorem nondegenerate_entryForm [CharZero K] : (entryForm K).Nondegenerate := by
  refine (isSymm_entryForm K).isRefl.nondegenerate_iff_separatingLeft.2 fun x hx => ?_
  have hh := hx (h K)
  have he := hx (e K)
  have hf := hx (f K)
  rw [entryForm_apply] at hh he hf
  simp [h, e, f, val_singleSubSingle, val_single] at hh he hf
  rw [decomp K x, hh, he, hf]
  simp

/-- The form `tr (x yᵀ)` of `sl₂` has the value `2` on `h`, as the trace form. -/
theorem entryForm_h_h : entryForm K (h K) (h K) = 2 := by
  change Matrix.trace ((h K).val * (h K).val.transpose) = 2
  simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, h, val_singleSubSingle]
  norm_num

/-- The form `tr (x yᵀ)` of `sl₂` vanishes on `e` and `f`. -/
theorem entryForm_e_f : entryForm K (e K) (f K) = 0 := by
  change Matrix.trace ((e K).val * (f K).val.transpose) = 0
  simp [Matrix.trace, e, f, val_single]

end Sl2Chevalley

end LieAlgebra
