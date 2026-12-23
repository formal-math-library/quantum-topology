/-
The idempotent matrices of the representations: products, traces and conjugates.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.RelatorFamily
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.Winding

/-!
# The traces of the idempotents

The Toeplitz matrices of the representations with central holonomy are idempotent.  The trace of a
matrix that commutes with the representation on the image is a multiple of its trace.  The matrices
of conjugate representations are conjugate.

## Main results

* `FurtherTheory.Faithful.relatorIdem_mul_self`: the matrices are idempotent.
* `FurtherTheory.Faithful.trace_diagHom_mul_relatorIdem`: the traces.
* `FurtherTheory.Faithful.diagHom_mul_relatorIdem`: the matrices of conjugates.
-/

open FlatConnection QuantumRep.SUn Matrix
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

open Wiener

section Block

variable {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] (X : Matrix μ μ ℂ)
  (P : Matrix (μ × ν) (μ × ν) ℂ) (i j : μ × ν)

/-- A product with a block matrix with equal blocks on the left. -/
theorem diagHom_mul_apply : (diagHom μ ν X * P) i j =
    (X * P.submatrix (fun a => (a, i.2)) fun a => (a, j.2)) i.1 j.1 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine (Finset.sum_eq_single i.2 (fun b _ hb => ?_) (by simp)).trans ?_
  · simp [diagHom, hb.symm]
  · simp [diagHom]

/-- A product with a block matrix with equal blocks on the right. -/
theorem mul_diagHom_apply : (P * diagHom μ ν X) i j =
    ((P.submatrix (fun a => (a, i.2)) fun a => (a, j.2)) * X) i.1 j.1 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine (Finset.sum_eq_single j.2 (fun b _ hb => ?_) (by simp)).trans ?_
  · simp [diagHom, hb]
  · simp [diagHom]

end Block

variable {g n : ℕ} {d : ZMod n} {m : ℕ}

/-- The trace of a matrix with equal blocks on the image of an idempotent. -/
theorem trace_diagHom_mul (x : Fin g × Fin 2 → Fin n → Fin n → ℂ)
    (Y : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    (diagHom _ (Fin (2 * m)) Y * relatorIdem d m x).trace =
      ∑ k ∈ Finset.range (2 * m), (Y * toeplitz (2 * m) (relatorPoly d m x) k k).trace := by
  refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun k =>
    (Y * toeplitz (2 * m) (relatorPoly d m x) k k).trace) _)
  rw [Matrix.trace, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => diagHom_mul_apply _ _ _ _

section Idempotent

variable {ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)}
  (hm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    IsUnit (relatorFamily d m ((entries ρ, s), t)))

include hm

/-- The partial sums are invertible. -/
theorem isUnit_poly_relatorPoly (θ : ℝ) :
    IsUnit (poly (2 * m) (relatorPoly d m (entries ρ)) θ) := by
  refine isUnit_poly (fun θ hθ => ?_) θ
  have h : IsUnit (laurent m (fun t => relatorLoop d (entries ρ, t)) θ) := by
    simpa [relatorFamily] using hm 1 (by simp) θ hθ
  have h0 : char (-m) θ ≠ 0 := fun h => by simpa [h] using norm_char (-m) θ
  exact (isUnit_smul_iff (Units.mk0 _ h0) _).1 h

/-- The matrices of the representations are idempotent. -/
theorem relatorIdem_mul_self :
    relatorIdem d m (entries ρ) * relatorIdem d m (entries ρ) = relatorIdem d m (entries ρ) := by
  ext i j
  have h := congrFun (congrFun (sum_toeplitz_mul (q := relatorPoly d m (entries ρ))
    (isPolynomial_trunc m _) (isUnit_poly_relatorPoly hm) i.2 (k := j.2)) i.1) j.1
  rw [Matrix.sum_apply, ← Fin.sum_univ_eq_sum_range
    (fun k => (toeplitz (2 * m) (relatorPoly d m (entries ρ)) i.2 k *
      toeplitz (2 * m) (relatorPoly d m (entries ρ)) k j.2) i.1 j.1)] at h
  refine Eq.trans ?_ h
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun k _ => Eq.symm (Matrix.mul_apply (M := toeplitz (2 * m)
    (relatorPoly d m (entries ρ)) i.2 k))

/-- The trace of a matrix that commutes with the representation on the image. -/
theorem trace_diagHom_mul_relatorIdem {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : ∀ x, Commute X (ρ.1 (some x)).1) :
    (diagHom _ (Fin (2 * m)) (diagHom _ (Fin 2) X) * relatorIdem d m (entries ρ)).trace =
      (2 * m - d.val / n) * X.trace := by
  exact (trace_diagHom_mul _ _).trans (sum_trace_mul_toeplitz_relatorLoop ρ hX hm)

end Idempotent

/-- The matrices of conjugate representations are conjugate. -/
theorem diagHom_mul_relatorIdem (k : specialUnitaryGroup (Fin n) ℂ)
    (x : Fin g × Fin 2 → Fin n → Fin n → ℂ) :
    diagHom _ (Fin (2 * m)) (diagHom _ (Fin 2) k.1) * relatorIdem d m x =
      relatorIdem d m (conjEntries k.1 x) * diagHom _ (Fin (2 * m)) (diagHom _ (Fin 2) k.1) := by
  have hu : star (blockUnitary k).1 * (blockUnitary k).1 = 1 := (blockUnitary k).2.1
  have ht : ∀ i j : ℤ, (blockUnitary k).1 * toeplitz (2 * m) (relatorPoly d m x) i j =
      toeplitz (2 * m) (relatorPoly d m (conjEntries k.1 x)) i j * (blockUnitary k).1 :=
    fun i j => by
      rw [funext (relatorPoly_conjEntries k d m x), toeplitz_map (q := relatorPoly d m x) _
        (isPolynomial_trunc m _), conjAut_apply, mul_assoc, hu, mul_one]
  ext i j
  rw [diagHom_mul_apply, mul_diagHom_apply]
  exact congrFun (congrFun (ht i.2 j.2) i.1) j.1

end FurtherTheory.Faithful
