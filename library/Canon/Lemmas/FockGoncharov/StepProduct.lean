/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FockGoncharov.RibbonGraph
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The monodromy of a framed local system as a product of the matrices of the turns

The transports of a framed `PGL₂`-local system on a trivalent ribbon graph are known in frames at
the edge ends: the frame turns with the ends at a vertex, and the transport along an edge exchanges
the frames at its two ends by the coordinate of the edge.  In these frames the way back along a path
is the product of one matrix for each turn, and the traces of its powers are those of the monodromy.

## Main results

* `FockGoncharov.transport_mul_frame`: the transport along a path.
* `FockGoncharov.trace_stepProduct_pow`: the traces of the powers of the monodromy.
-/

open Matrix
open scoped MatrixGroups

namespace FockGoncharov

open TrivalentRibbonGraph

variable {E K : Type*} [Field K]

/-- The trace of the inverse of a matrix of size two. -/
theorem trace_inv_mul_det (X : GL (Fin 2) K) : X⁻¹.val.trace * X.val.det = X.val.trace := by
  have h := X.det_ne_zero
  rw [coe_units_inv, inv_def, adjugate_fin_two, trace_smul, Ring.inverse_eq_inv', smul_eq_mul]
  simp only [trace_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  field_simp
  ring

/-- If an invertible matrix of size two is conjugate in `PGL₂` to the inverse of another one, the
squares of the traces of their powers, divided by the determinants, agree. -/
theorem trace_pow_sq_mul_det_pow {A M : GL (Fin 2) K} {g : PGL(2, K)}
    (h : ProjGenLinGroup.mk M * g * ProjGenLinGroup.mk A = g) (n : ℕ) :
    (A.val ^ n).trace ^ 2 * M.val.det ^ n = (M.val ^ n).trace ^ 2 * A.val.det ^ n := by
  obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective g
  rw [← map_mul, ← map_mul, ProjGenLinGroup.mk_eq_mk_iff] at h
  obtain ⟨u, h⟩ := h
  have hM : M = g * (A * .scalar (Fin 2) u)⁻¹ * g⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq, ← mul_assoc, h]
  have hA : (A * GeneralLinearGroup.scalar (Fin 2) u).val = (u : K) • A.val := by
    ext i j
    simp [mul_comm]
  have hd : M.val.det * ((u : K) ^ 2 * A.val.det) = 1 := by
    have hd := congrArg (fun X : GL (Fin 2) K => X.val.det) h
    simp only [mul_assoc M, mul_assoc g] at hd
    rw [Units.val_mul, Units.val_mul, hA, det_mul, det_mul, det_smul, Fintype.card_fin] at hd
    exact mul_left_cancel₀ g.det_ne_zero (by linear_combination hd)
  have ht := trace_inv_mul_det ((A * GeneralLinearGroup.scalar (Fin 2) u) ^ n)
  rw [← inv_pow, Units.val_pow_eq_pow_val (A * _), hA, smul_pow, trace_smul, det_smul, det_pow,
    Fintype.card_fin, smul_eq_mul, ← trace_units_conj g, ← Units.val_mul, ← Units.val_mul,
    ← conj_pow, ← hM, Units.val_pow_eq_pow_val] at ht
  have hd' := congrArg (· ^ n) hd
  simp only [mul_pow, one_pow] at hd'
  generalize (A.val ^ n).trace = a at *
  generalize (M.val ^ n).trace = t at *
  linear_combination -A.val.det ^ n * (t + u ^ n * a * M.val.det ^ n) *
    (M.val.det ^ n * ht - t * hd') - a ^ 2 * M.val.det ^ n * hd'

variable {Γ : TrivalentRibbonGraph E} {T N : E × Bool → PGL(2, K)} {x : E → K}
  {hR : (!![-1, -1; 1, 0] : Matrix (Fin 2) (Fin 2) K).det ≠ 0}
  {hC : ∀ e, (!![0, -x e; 1, 0] : Matrix (Fin 2) (Fin 2) K).det ≠ 0}

/-- The transport along an edge followed by a turn, in the frames. -/
theorem transport_mul_frame (hx : ∀ e, x e ≠ 0)
    (hN : ∀ d, N (Γ.rot d) =
      N d * ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero !![-1, -1; 1, 0] hR))
    (hT : ∀ d, T d = N (otherEnd d) *
      ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero !![0, -x d.1; 1, 0] (hC d.1)) * (N d)⁻¹)
    (d : E × Bool) :
    T d * N d * ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, (x d.1)⁻¹]
        (by simpa using hx d.1)) = N (Γ.left d) ∧
      T d * N d * ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero
        !![1, 0; (x d.1)⁻¹, (x d.1)⁻¹] (by simpa using hx d.1)) = N (Γ.right d) := by
  have h1 : Γ.rot (Γ.left d) = otherEnd d := by simp [left]
  have h2 : Γ.right d = Γ.rot (otherEnd d) := rfl
  have hd := hx d.1
  rw [hT, inv_mul_cancel_right]
  constructor
  · rw [← h1, hN, mul_assoc, mul_assoc, mul_eq_left, ← map_mul, ← map_mul,
      ← ProjGenLinGroup.mk_scalar (-1), eq_comm, ProjGenLinGroup.mk_eq_mk_iff]
    refine ⟨1, Units.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two, hd]
  · rw [h2, hN, mul_assoc, ← map_mul]
    congr 2
    refine Units.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two, hd]

variable [DecidableEq E] {P : List (E × Bool) → Matrix (Fin 2) (Fin 2) K}

/-- The transport along a path, in the frames, for the product `P` of the matrices of its turns. -/
theorem exists_transport_mul_frame (hx : ∀ e, x e ≠ 0)
    (hN : ∀ d, N (Γ.rot d) =
      N d * ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero !![-1, -1; 1, 0] hR))
    (hT : ∀ d, T d = N (otherEnd d) *
      ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero !![0, -x d.1; 1, 0] (hC d.1)) * (N d)⁻¹)
    (hP₁ : ∀ d, P [d] = 1)
    (hP₂ : ∀ d d' r, P (d :: d' :: r) = (if d' = Γ.left d then !![1, 1; 0, (x d.1)⁻¹]
      else !![1, 0; (x d.1)⁻¹, (x d.1)⁻¹]) * P (d' :: r))
    (d : E × Bool) (t : List (E × Bool))
    (h : (d :: t).IsChain fun a b => b = Γ.left a ∨ b = Γ.right a) :
    ∃ A : GL (Fin 2) K, A.val = P (d :: t) ∧
      A.val.det * ((d :: t).dropLast.map fun e => x e.1).prod = 1 ∧
      ((d :: t).dropLast.map T).reverse.prod * N d * ProjGenLinGroup.mk A =
        N ((d :: t).getLast (by simp)) := by
  induction t generalizing d with
  | nil => exact ⟨1, by simp [hP₁]⟩
  | cons d' t ih =>
    rw [List.isChain_cons_cons] at h
    obtain ⟨A, hA, hdet, hAN⟩ := ih d' h.2
    obtain ⟨h1, h2⟩ := transport_mul_frame hx hN hT d
    have hd := hx d.1
    obtain ⟨B, hB, hBd, hBN⟩ : ∃ B : GL (Fin 2) K, B.val = (if d' = Γ.left d then
        !![1, 1; 0, (x d.1)⁻¹] else !![1, 0; (x d.1)⁻¹, (x d.1)⁻¹]) ∧ B.val.det * x d.1 = 1 ∧
        T d * N d * ProjGenLinGroup.mk B = N d' := by
      split_ifs with hl
      · exact ⟨_, rfl, by simp [GeneralLinearGroup.mkOfDetNeZero, det_fin_two, hd], hl ▸ h1⟩
      · exact ⟨_, rfl, by simp [GeneralLinearGroup.mkOfDetNeZero, det_fin_two, hd],
          h.1.resolve_left hl ▸ h2⟩
    refine ⟨B * A, by rw [Units.val_mul, hA, hB, hP₂], ?_, ?_⟩
    · rw [Units.val_mul, det_mul, List.dropLast_cons_cons, List.map_cons, List.prod_cons]
      linear_combination B.val.det * x d.1 * hdet + hBd
    · rw [List.dropLast_cons_cons, List.map_cons, List.reverse_cons, List.prod_append,
        List.prod_singleton, List.getLast_cons (by simp), ← hAN, ← hBN, map_mul]
      simp only [mul_assoc]

/-- **The traces of the powers of the monodromy.**  Along a closed path the product `P` of the
matrices of the turns, made unimodular by the product of the coordinates, and the monodromy `M`,
made unimodular by its determinant, have powers of the same trace, up to the sign. -/
theorem trace_stepProduct_pow (hx : ∀ e, x e ≠ 0)
    (hN : ∀ d, N (Γ.rot d) =
      N d * ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero !![-1, -1; 1, 0] hR))
    (hT : ∀ d, T d = N (otherEnd d) *
      ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero !![0, -x d.1; 1, 0] (hC d.1)) * (N d)⁻¹)
    (hP₁ : ∀ d, P [d] = 1)
    (hP₂ : ∀ d d' r, P (d :: d' :: r) = (if d' = Γ.left d then !![1, 1; 0, (x d.1)⁻¹]
      else !![1, 0; (x d.1)⁻¹, (x d.1)⁻¹]) * P (d' :: r))
    {d : E × Bool} {t : List (E × Bool)}
    (h : (d :: t ++ [d]).IsChain fun a b => b = Γ.left a ∨ b = Γ.right a) {M : GL (Fin 2) K}
    (hM : ProjGenLinGroup.mk M = ((d :: t).map T).reverse.prod) (n : ℕ) :
    (P (d :: t ++ [d]) ^ n).trace ^ 2 * ((d :: t).map fun e => x e.1).prod ^ n =
      (M.val ^ n).trace ^ 2 / M.val.det ^ n := by
  obtain ⟨A, hA, hdet, hAN⟩ := exists_transport_mul_frame hx hN hT hP₁ hP₂ d (t ++ [d]) h
  have h1 : (d :: (t ++ [d])).dropLast = d :: t := List.dropLast_concat (l₁ := d :: t)
  have h2 : (d :: (t ++ [d])).getLast (by simp) = d := List.getLast_concat (l := d :: t)
  rw [h1] at hdet
  rw [h1, h2, ← hM] at hAN
  have key := trace_pow_sq_mul_det_pow hAN n
  have hdet' := congrArg (· ^ n) hdet
  simp only [mul_pow, one_pow] at hdet'
  rw [eq_div_iff (pow_ne_zero n M.det_ne_zero), List.cons_append, ← hA]
  linear_combination ((d :: t).map fun e => x e.1).prod ^ n * key + (M.val ^ n).trace ^ 2 * hdet'

end FockGoncharov
