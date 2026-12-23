import Mathlib.Algebra.Lie.Basis.Basic
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Canon.Lemmas.Lie.RootModels

/-!
# Chevalley generators of `sp₄`

The symplectic Lie algebra `sp₄` of rational matrices, of type `B₂ = C₂`, in the coordinates
`LieSubalgebra.spFour`: root vectors `e_0`, `f_0` of the short simple root `α_0 = ε₁ - ε₂` and
`e_1`, `f_1` of the long simple root `α_1 = 2 ε₂`, the coroots `h_0`, `h_1`, their brackets, and
the `LieAlgebra.Basis` that they form.  Its matrix, with entries `α_i (h_j)`, has rows `(2, -1)`
and `(-2, 2)`: the smallest example in which it is not symmetric.  The trace form of `sp₄` is
given with its symmetry, invariance, nondegeneracy and values in coordinates.

## Main definitions

* `LieAlgebra.Sp4Chevalley.h`, `LieAlgebra.Sp4Chevalley.e`, `LieAlgebra.Sp4Chevalley.f`.
* `LieAlgebra.Sp4Chevalley.basis`: the Chevalley generators as a `LieAlgebra.Basis`.
* `LieAlgebra.Sp4Chevalley.isSimple`: `sp₄` is simple, as an instance.
* `LieAlgebra.Sp4Chevalley.traceForm`: the trace form `tr (x y)` of `sp₄`.
-/

namespace LieAlgebra

namespace Sp4Chevalley

open LieSubalgebra

attribute [local instance] LieRing.ofAssociativeRing

/-- An integer multiple of an element of `sp₄` in coordinates. -/
theorem zsmul_spFour (n : ℤ) (a b p q r s t u v w : ℚ) :
    n • spFour a b p q r s t u v w =
      spFour (n * a) (n * b) (n * p) (n * q) (n * r) (n * s) (n * t) (n * u) (n * v) (n * w) := by
  rw [← Int.cast_smul_eq_zsmul ℚ, smul_spFour]

/-- The negative of an element of `sp₄` in coordinates. -/
theorem neg_spFour (a b p q r s t u v w : ℚ) :
    -spFour a b p q r s t u v w = spFour (-a) (-b) (-p) (-q) (-r) (-s) (-t) (-u) (-v) (-w) := by
  rw [← neg_one_smul ℚ, smul_spFour]
  simp

/-- The coroots `h_0 = diag (1, -1, -1, 1)` and `h_1 = diag (0, 1, 0, -1)` of `sp₄`. -/
def h (i : Fin 2) : LieAlgebra.Symplectic.sp (Fin 2) ℚ :=
  ![spFour 1 (-1) 0 0 0 0 0 0 0 0, spFour 0 1 0 0 0 0 0 0 0 0] i

/-- The root vectors `e_0`, `e_1` of the simple roots `α_0 = ε₁ - ε₂` (short) and `α_1 = 2 ε₂`
(long) of `sp₄`. -/
def e (i : Fin 2) : LieAlgebra.Symplectic.sp (Fin 2) ℚ :=
  ![spFour 0 0 1 0 0 0 0 0 0 0, spFour 0 0 0 0 0 0 1 0 0 0] i

/-- The root vectors `f_0`, `f_1` of the negatives of the simple roots of `sp₄`. -/
def f (i : Fin 2) : LieAlgebra.Symplectic.sp (Fin 2) ℚ :=
  ![spFour 0 0 0 1 0 0 0 0 0 0, spFour 0 0 0 0 0 0 0 0 0 1] i

/-- `[e_i, f_i] = h_i` in `sp₄`. -/
theorem lie_e_f (i : Fin 2) : ⁅e i, f i⁆ = h i := by
  fin_cases i <;> simp [e, f, h, spFour_lie]

/-- The coroots of `sp₄` commute. -/
theorem lie_h_h (i j : Fin 2) : ⁅h i, h j⁆ = 0 := by
  fin_cases i <;> fin_cases j <;> simp [h, spFour_lie, spFour_zero]

/-- `[h_j, e_i] = α_i (h_j) e_i` in `sp₄`, with `α_0 (h_1) = -1` and `α_1 (h_0) = -2`. -/
theorem lie_h_e (i j : Fin 2) :
    ⁅h j, e i⁆ = (!![2, -1; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ) i j • e i := by
  fin_cases i <;> fin_cases j <;>
    norm_num [h, e, spFour_lie, zsmul_spFour, neg_spFour]

/-- `[h_j, f_i] = -α_i (h_j) f_i` in `sp₄`. -/
theorem lie_h_f (i j : Fin 2) :
    ⁅h j, f i⁆ = -(!![2, -1; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ) i j • f i := by
  fin_cases i <;> fin_cases j <;>
    norm_num [h, f, spFour_lie, zsmul_spFour, neg_spFour]

/-- `[e_i, f_j] = 0` for `i ≠ j` in `sp₄`. -/
theorem lie_e_f_of_ne (i j : Fin 2) (hij : i ≠ j) : ⁅e i, f j⁆ = 0 := by
  fin_cases i <;> fin_cases j <;> simp [e, f, spFour_lie, spFour_zero] at hij ⊢

/-- The root vectors of the simple roots and of their negatives generate `sp₄`. -/
theorem lieSpan_e_f :
    LieSubalgebra.lieSpan ℚ (LieAlgebra.Symplectic.sp (Fin 2) ℚ)
      (Set.range e ∪ Set.range f) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  set S := LieSubalgebra.lieSpan ℚ (LieAlgebra.Symplectic.sp (Fin 2) ℚ)
      (Set.range e ∪ Set.range f) with hS
  have he : ∀ i, e i ∈ S := fun i => LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩)
  have hf : ∀ i, f i ∈ S := fun i => LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩)
  have hh : ∀ i, h i ∈ S := fun i => by
    rw [← lie_e_f]
    exact S.lie_mem (he i) (hf i)
  have hs : spFour 0 0 0 0 0 1 0 0 0 0 ∈ S := by
    have := S.lie_mem (he 0) (he 1)
    simpa [e, spFour_lie] using this
  have hr : spFour 0 0 0 0 2 0 0 0 0 0 ∈ S := by
    have := S.lie_mem (he 0) hs
    simpa [e, spFour_lie] using this
  have hv : spFour 0 0 0 0 0 0 0 0 (-1) 0 ∈ S := by
    have := S.lie_mem (hf 0) (hf 1)
    simpa [f, spFour_lie] using this
  have hu : spFour 0 0 0 0 0 0 0 2 0 0 ∈ S := by
    have := S.lie_mem (hf 0) hv
    simpa [f, spFour_lie] using this
  have e : x = x.1 (Sum.inl 0) (Sum.inl 0) • h 0 +
      (x.1 (Sum.inl 0) (Sum.inl 0) + x.1 (Sum.inl 1) (Sum.inl 1)) • h 1 +
      x.1 (Sum.inl 0) (Sum.inl 1) • e 0 + x.1 (Sum.inl 1) (Sum.inl 0) • f 0 +
      (x.1 (Sum.inl 0) (Sum.inr 0) / 2) • spFour 0 0 0 0 2 0 0 0 0 0 +
      x.1 (Sum.inl 0) (Sum.inr 1) • spFour 0 0 0 0 0 1 0 0 0 0 +
      x.1 (Sum.inl 1) (Sum.inr 1) • e 1 +
      (x.1 (Sum.inr 0) (Sum.inl 0) / 2) • spFour 0 0 0 0 0 0 0 2 0 0 +
      (-x.1 (Sum.inr 0) (Sum.inl 1)) • spFour 0 0 0 0 0 0 0 0 (-1) 0 +
      x.1 (Sum.inr 1) (Sum.inl 1) • f 1 := by
    conv_lhs => rw [eq_spFour x]
    simp only [h, e, f, Matrix.cons_val_zero, Matrix.cons_val_one, smul_spFour,
      spFour_add]
    congr 1 <;> ring
  rw [e]
  exact add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
    (S.smul_mem _ (hh 0)) (S.smul_mem _ (hh 1))) (S.smul_mem _ (he 0))) (S.smul_mem _ (hf 0)))
    (S.smul_mem _ hr)) (S.smul_mem _ hs)) (S.smul_mem _ (he 1))) (S.smul_mem _ hu))
    (S.smul_mem _ hv)) (S.smul_mem _ (hf 1))

/-- The coroots of `sp₄` are not zero. -/
theorem h_ne_zero (i : Fin 2) : h i ≠ 0 := by
  fin_cases i <;> exact spFour_ne_zero (by norm_num)

/-- The Cartan subalgebra of `sp₄` generated by the two coroots: the diagonal matrices. -/
def cartan : LieSubalgebra ℚ (LieAlgebra.Symplectic.sp (Fin 2) ℚ) :=
  LieSubalgebra.lieSpan ℚ (LieAlgebra.Symplectic.sp (Fin 2) ℚ) (Set.range h)

/-- The Chevalley generators of `sp₄`, of type `B₂ = C₂`: `α_0 (h_1) = -1` and
`α_1 (h_0) = -2`, so that the matrix of the generators is not symmetric. -/
def basis : LieAlgebra.Basis (Fin 2) cartan where
  A := !![2, -1; -2, 2]
  h := h
  e := e
  f := f
  cartan_eq_lieSpan := rfl
  span_ef := lieSpan_e_f
  linInd := by
    rw [linearIndependent_fin2]
    refine ⟨h_ne_zero 1, fun a ha => ?_⟩
    have h1 := congrArg
      (fun z : LieAlgebra.Symplectic.sp (Fin 2) ℚ => z.1 (Sum.inl 0) (Sum.inl 0)) ha
    simp [h, smul_spFour, coe_spFour] at h1
  nondegen := by
    apply Matrix.nondegenerate_of_det_ne_zero
    rw [Matrix.det_fin_two_of]
    norm_num
  sl2 i :=
    { h_ne_zero := h_ne_zero i
      lie_e_f := lie_e_f i
      lie_h_e_nsmul := by
        fin_cases i <;> norm_num [h, e, spFour_lie, ← Nat.cast_smul_eq_nsmul ℚ, smul_spFour]
      lie_h_f_nsmul := by
        fin_cases i <;>
          norm_num [h, f, spFour_lie, ← Nat.cast_smul_eq_nsmul ℚ, smul_spFour, neg_spFour] }
  lie_h_h := lie_h_h
  lie_h_e := lie_h_e
  lie_h_f := lie_h_f
  lie_e_f_ne := lie_e_f_of_ne

/-- The Lie algebra `sp₄` of rational matrices is simple. -/
instance isSimple : LieAlgebra.IsSimple ℚ (LieAlgebra.Symplectic.sp (Fin 2) ℚ) :=
  isSimple_sp_four

/-- The trace form `(x, y) ↦ tr (x y)` of `sp₄`. -/
def traceForm : LinearMap.BilinForm ℚ (LieAlgebra.Symplectic.sp (Fin 2) ℚ) :=
  ((LinearMap.mul ℚ (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ)).compr₂
    (Matrix.traceLinearMap (Fin 2 ⊕ Fin 2) ℚ ℚ)).compl₁₂
    (LieAlgebra.Symplectic.sp (Fin 2) ℚ).toSubmodule.subtype
    (LieAlgebra.Symplectic.sp (Fin 2) ℚ).toSubmodule.subtype

/-- The trace form of `sp₄` is symmetric. -/
theorem isSymm_traceForm : traceForm.IsSymm :=
  ⟨fun x y => Matrix.trace_mul_comm x.1 y.1⟩

/-- The trace form of `sp₄` is invariant. -/
theorem lieInvariant_traceForm :
    traceForm.lieInvariant (LieAlgebra.Symplectic.sp (Fin 2) ℚ) := by
  intro x y z
  change Matrix.trace ((x.1 * y.1 - y.1 * x.1) * z.1) =
    -Matrix.trace (y.1 * (x.1 * z.1 - z.1 * x.1))
  rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, neg_sub, Matrix.mul_assoc x.1,
    Matrix.trace_mul_comm x.1, Matrix.mul_assoc y.1 z.1, Matrix.mul_assoc y.1 x.1]

/-- The trace form of `sp₄` in coordinates. -/
theorem traceForm_spFour (a b p q r s t u v w a' b' p' q' r' s' t' u' v' w' : ℚ) :
    traceForm (spFour a b p q r s t u v w) (spFour a' b' p' q' r' s' t' u' v' w') =
      2 * a * a' + 2 * b * b' + 2 * p * q' + 2 * q * p' + r * u' + 2 * s * v' + t * w' +
        u * r' + 2 * v * s' + w * t' := by
  change Matrix.trace ((spFour a b p q r s t u v w).1 * (spFour a' b' p' q' r' s' t' u' v' w').1)
    = _
  simp [Matrix.trace, coe_spFour, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  ring

/-- The trace form of `sp₄` is nondegenerate. -/
theorem nondegenerate_traceForm : traceForm.Nondegenerate := by
  refine isSymm_traceForm.isRefl.nondegenerate_iff_separatingLeft.2 fun x hx => ?_
  rw [eq_spFour x] at hx ⊢
  generalize x.1 (Sum.inl 0) (Sum.inl 0) = a at hx ⊢
  generalize x.1 (Sum.inl 1) (Sum.inl 1) = b at hx ⊢
  generalize x.1 (Sum.inl 0) (Sum.inl 1) = p at hx ⊢
  generalize x.1 (Sum.inl 1) (Sum.inl 0) = q at hx ⊢
  generalize x.1 (Sum.inl 0) (Sum.inr 0) = r at hx ⊢
  generalize x.1 (Sum.inl 0) (Sum.inr 1) = s at hx ⊢
  generalize x.1 (Sum.inl 1) (Sum.inr 1) = t at hx ⊢
  generalize x.1 (Sum.inr 0) (Sum.inl 0) = u at hx ⊢
  generalize x.1 (Sum.inr 0) (Sum.inl 1) = v at hx ⊢
  generalize x.1 (Sum.inr 1) (Sum.inl 1) = w at hx ⊢
  have ha := hx (spFour 1 0 0 0 0 0 0 0 0 0)
  have hb := hx (spFour 0 1 0 0 0 0 0 0 0 0)
  have hq := hx (spFour 0 0 1 0 0 0 0 0 0 0)
  have hp := hx (spFour 0 0 0 1 0 0 0 0 0 0)
  have hu := hx (spFour 0 0 0 0 1 0 0 0 0 0)
  have hv := hx (spFour 0 0 0 0 0 1 0 0 0 0)
  have hw := hx (spFour 0 0 0 0 0 0 1 0 0 0)
  have hr := hx (spFour 0 0 0 0 0 0 0 1 0 0)
  have hs := hx (spFour 0 0 0 0 0 0 0 0 1 0)
  have ht := hx (spFour 0 0 0 0 0 0 0 0 0 1)
  rw [traceForm_spFour] at ha hb hp hq hr hs ht hu hv hw
  have ea : a = 0 := by linarith
  have eb : b = 0 := by linarith
  have ep : p = 0 := by linarith
  have eq : q = 0 := by linarith
  have er : r = 0 := by linarith
  have es : s = 0 := by linarith
  have et : t = 0 := by linarith
  have eu : u = 0 := by linarith
  have ev : v = 0 := by linarith
  have ew : w = 0 := by linarith
  rw [ea, eb, ep, eq, er, es, et, eu, ev, ew, spFour_zero]

end Sp4Chevalley

end LieAlgebra
