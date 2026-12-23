/-
The special linear Lie algebra is simple, with Killing form a multiple of the trace form.
-/
import Canon.Lemmas.LieAlgebra.Classification.ClassicalA
import Canon.Lemmas.LieAlgebra.Classification.SimpleOfBasis
import Canon.Lemmas.LieAlgebra.Classification.TraceForm
import Mathlib.Algebra.Lie.Semisimple.Lemmas
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The special linear Lie algebra

## Main results

* `SlTrace.isSimple_sl`: `sl_n` is simple for `n ≥ 2`.
* `SlTrace.killingForm_sl`: its Killing form is `2 n` times the trace form.
-/

open LieAlgebra LieAlgebra.SpecialLinear Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SlTrace

variable {K : Type*} [Field K]

/-- A set of nodes of the diagram of type `A` closed under neighbours is empty or everything. -/
theorem forall_of_cartanMatrix_A {k : ℕ} (p : Fin k → Prop)
    (h : ∀ i j, p i → CartanMatrix.A k j i ≠ 0 → p j) {i : Fin k} (hi : p i) (j : Fin k) :
    p j := by
  have step : ∀ a b : Fin k, (a : ℕ) + 1 = b → (p a ↔ p b) := fun a b hab => by
    constructor <;> intro hp <;> refine h _ _ hp ?_ <;>
      simp [CartanMatrix.A, Fin.ext_iff] <;> omega
  have up : ∀ d (a b : Fin k), (a : ℕ) + d = b → (p a ↔ p b) := fun d => by
    induction d with
    | zero => intro a b hab; rw [show a = b from Fin.ext (by omega)]
    | succ d ih =>
      intro a b hab
      exact (ih a ⟨a + d, by omega⟩ rfl).trans (step _ _ (by simp only; omega))
  rcases le_total (i : ℕ) j with hij | hij
  · exact (up (j - i) i j (by omega)).1 hi
  · exact (up (i - j) j i (by omega)).2 hi

/-- **The special linear Lie algebra is simple.** -/
theorem isSimple_sl (k : ℕ) : LieAlgebra.IsSimple ℂ (sl (Fin (k + 2)) ℂ) := by
  obtain ⟨H, b, hb⟩ := exists_basis_cartanMatrix_A (K := ℂ) (k := k + 1)
  have : Nonempty (Fin (k + 1)) := ⟨0⟩
  refine b.isSimple_of_nondegenerate
    (LieSubalgebra.matrixTraceForm_nondegenerate_sl (n := Fin (k + 2)) (R := ℂ) ?_)
    (LieSubalgebra.matrixTraceForm_lieInvariant _) fun p i j hi h => ?_
  · exact isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (by simp))
  · exact forall_of_cartanMatrix_A p (fun i j hi hA => h i j hi (hb ▸ hA)) hi j

/-- The trace of `Z ↦ A Z B` on square matrices is the product of the traces. -/
theorem trace_mulLeft_comp_mulRight {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι K) :
    LinearMap.trace K (Matrix ι ι K) (LinearMap.mulLeft K A ∘ₗ LinearMap.mulRight K B) =
      A.trace * B.trace := by
  rw [LinearMap.trace_eq_matrix_trace K (Matrix.stdBasis K ι ι)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Fintype.sum_prod_type,
    Matrix.stdBasis_eq_single, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.stdBasis, Matrix.mul_apply, Matrix.single, ite_and]

/-- **The Killing form of `sl_n` is `2 n` times the trace form.** -/
theorem killingForm_sl {n : ℕ} (x y : sl (Fin n) K) :
    killingForm K (sl (Fin n) K) x y = 2 * (n : K) * (x.1 * y.1).trace := by
  set T : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    (LieAlgebra.ad K (Matrix (Fin n) (Fin n) K) x.1).comp
      (LieAlgebra.ad K (Matrix (Fin n) (Fin n) K) y.1) with hT
  have hmem : ∀ z, T z ∈ (sl (Fin n) K).toSubmodule := fun z => by
    change Matrix.trace ⁅x.1, ⁅y.1, z⁆⁆ = 0
    rw [Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  have hres : (LieAlgebra.ad K (sl (Fin n) K) x).comp (LieAlgebra.ad K (sl (Fin n) K) y) =
      T.restrict (p := (sl (Fin n) K).toSubmodule) (fun z _ => hmem z) :=
    LinearMap.ext fun z => rfl
  have hdec : T = LinearMap.mulLeft K (x.1 * y.1) ∘ₗ LinearMap.mulRight K 1 -
      LinearMap.mulLeft K x.1 ∘ₗ LinearMap.mulRight K y.1 -
      LinearMap.mulLeft K y.1 ∘ₗ LinearMap.mulRight K x.1 +
      LinearMap.mulLeft K 1 ∘ₗ LinearMap.mulRight K (y.1 * x.1) := by
    refine LinearMap.ext fun z => ?_
    simp only [hT, LinearMap.comp_apply, LieAlgebra.ad_apply, Ring.lie_def, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    noncomm_ring
  rw [killingForm, LieModule.traceForm_apply_apply]
  refine (congrArg (LinearMap.trace K _) hres).trans ?_
  refine (LinearMap.trace_restrict_eq_of_forall_mem (sl (Fin n) K).toSubmodule T hmem).trans ?_
  rw [hdec, map_add, map_sub, map_sub,
    trace_mulLeft_comp_mulRight, trace_mulLeft_comp_mulRight, trace_mulLeft_comp_mulRight,
    trace_mulLeft_comp_mulRight, Matrix.trace_one, Matrix.trace_mul_comm y.1, Fintype.card_fin,
    show (x.1).trace = 0 from x.2, show (y.1).trace = 0 from y.2]
  ring

end SlTrace
