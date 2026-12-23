import Canon.Lemmas.Hecke.MeridianTrace
import Canon.Lemmas.Hecke.TraceWeights
import Canon.Lemmas.Young.DiagonalCount
import Canon.Lemmas.Young.Reading
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# The eigenvalues of the meridian element

In the seminormal representation the meridian element is diagonal; its eigenvalue at a tableau of
shape `μ` is `t ^ m (t + (t - 1) z Σ t ^ c)`, the sum over the contents `c` of the cells of `μ`.
When `t` is transcendental these eigenvalues tell the diagrams apart.

## Main results

* `HeckeAlgebraB.ContentRep.seminormalRep_meridian`: the eigenvalues.
* `HeckeAlgebraB.ContentRep.shapeSum_injective`: they separate the diagrams.
* `HeckeAlgebraB.ContentRep.trGen_matUnit_mul_meridian_pow`: the traces of a diagonal matrix unit
  against the powers of the meridian element.
-/

namespace HeckeAlgebraB

namespace ContentRep

open YoungDiagram Induced Polynomial

variable {R : Type*} [CommRing R] {t : Rˣ}

/-- The sum of the powers of `t` with the contents of the cells of a diagram as exponents. -/
def shapeSum (t : Rˣ) (μ : YoungDiagram) : R :=
  ∑ c ∈ μ.cells, zp t ((c.2 : ℤ) - c.1)

/-- The sum over the cells of the shape of a tableau is the sum over its entries. -/
theorem shapeSum_shape (t : Rˣ) {n : ℕ} (U : Std n) :
    shapeSum t U.shape = ∑ j : Fin n, zp t (U.content j) :=
  Finset.sum_image (fun _ _ _ _ h => U.isStdSeq.1 h)

/-- The eigenvalue of the meridian element on `m + 1` strands at the shape `μ`. -/
def meridianEigen (t : Rˣ) (z : R) (m : ℕ) (μ : YoungDiagram) : R :=
  (t : R) ^ m * ((t : R) + ((t : R) - 1) * z * shapeSum t μ)

/-- The shape sum of a tableau is that of its truncation plus the power of its last content. -/
theorem shapeSum_succ (t : Rˣ) {n : ℕ} (U : Std (n + 1)) :
    shapeSum t U.shape = shapeSum t U.trunc.shape + zp t (U.content (Fin.last n)) := by
  rw [shapeSum_shape, shapeSum_shape, Fin.sum_univ_castSucc]
  rfl

/-- **The meridian element is diagonal in the seminormal representation.** -/
theorem seminormalRep_meridian (ht : Admissible t) (z : R) : ∀ m : ℕ,
    seminormalRep ht (m + 1) (meridian (a := (t : R) - 1) (b := t) z m) =
      Matrix.diagonal fun U : Std (m + 1) => meridianEigen t z m U.shape
  | 0 => by
    have h1 : ∀ U : Std 1, shapeSum t U.shape = 1 := fun U => by
      rw [shapeSum_shape, Fin.sum_univ_one, show U.content 0 = 0 from U.content_zero, zp_zero]
    rw [meridian_zero, map_smul, map_one, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    refine congrArg Matrix.diagonal (funext fun U => ?_)
    simp only [meridianEigen, h1, Pi.smul_apply, smul_eq_mul]
    ring
  | m + 1 => by
    classical
    ext U V
    have hinc : seminormalRep ht (m + 1 + 1)
        (up (m) (meridian (a := (t : R) - 1) (b := t) z m)) U V =
        if U = V then meridianEigen t z m U.trunc.shape else 0 := by
      rw [up, seminormalRep_incl, seminormalRep_meridian ht z m, Matrix.diagonal_apply]
      by_cases h : U = V
      · subst h
        simp
      · rw [if_neg h]
        split_ifs with hl htr
        · exact absurd (Std.ext_trunc_last htr hl) h
        · rfl
        · rfl
    have hjm := seminormalRep_jm (m := m + 1 + 1) ht (Fin.last (m + 1))
    rw [Fin.val_last] at hjm
    rw [meridian_succ, map_add, map_smul, map_smul, jmMul_eq, map_smul, map_add, map_one,
      map_smul, hjm]
    simp only [Matrix.add_apply, Matrix.smul_apply, hinc, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    by_cases h : U = V
    · simp only [if_pos h, meridianEigen, shapeSum_succ t U]
      linear_combination (((t : R) - 1) * z * (t : R) ^ (m + 1)) *
        sub_one_mul_qnum t (U.content (Fin.last (m + 1)))
    · simp only [if_neg h, mul_zero, add_zero]

/-- **The shape sums separate the diagrams** when `t` is transcendental over the integers. -/
theorem shapeSum_injective (htr : Function.Injective (eval₂ (Int.castRingHom R) (t : R))) :
    Function.Injective (shapeSum t) := by
  intro μ ν h
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ c ∈ μ.cells ∪ ν.cells, c.1 ≤ N :=
    ⟨(μ.cells ∪ ν.cells).sup Prod.fst, fun c hc => Finset.le_sup (f := Prod.fst) hc⟩
  have key : ∀ κ : YoungDiagram, (∀ c ∈ κ.cells, c.1 ≤ N) →
      shapeSum t κ * (t : R) ^ N =
        eval₂ (Int.castRingHom R) (t : R) (∑ c ∈ κ.cells, (X : ℤ[X]) ^ (c.2 + (N - c.1))) := by
    intro κ hκ
    rw [eval₂_finsetSum, shapeSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [eval₂_X_pow, ← zp_natCast, ← zp_natCast, ← zp_add]
    congr 1
    have := hκ c hc
    rw [Nat.cast_add, Nat.cast_sub this]
    ring
  have hpoly : ∑ c ∈ μ.cells, (X : ℤ[X]) ^ (c.2 + (N - c.1)) =
      ∑ c ∈ ν.cells, (X : ℤ[X]) ^ (c.2 + (N - c.1)) := by
    apply htr
    rw [← key μ fun c hc => hN c (Finset.mem_union_left _ hc),
      ← key ν fun c hc => hN c (Finset.mem_union_right _ hc), h]
  have hcount : ∀ κ : YoungDiagram, (∀ c ∈ κ.cells, c.1 ≤ N) → ∀ d : ℤ,
      ((κ.diagCells d).card : ℤ) = if 0 ≤ d + N then
        (∑ c ∈ κ.cells, (X : ℤ[X]) ^ (c.2 + (N - c.1))).coeff (d + N).toNat else 0 := by
    intro κ hκ d
    split_ifs with hd
    · simp only [finsetSum_coeff, coeff_X_pow, Finset.sum_boole, diagCells]
      rw [Nat.cast_inj]
      refine congrArg Finset.card (Finset.filter_congr fun c hc => ?_)
      have := hκ c hc
      omega
    · rw [diagCells, Finset.filter_eq_empty_iff.2, Finset.card_empty, Nat.cast_zero]
      intro c hc hcd
      have := hκ c hc
      omega
  refine eq_of_forall_card_diag_eq fun d => ?_
  have h1 := hcount μ (fun c hc => hN c (Finset.mem_union_left _ hc)) d
  rw [hpoly, ← hcount ν (fun c hc => hN c (Finset.mem_union_right _ hc)) d] at h1
  exact_mod_cast h1

/-- The trace of a diagonal matrix unit times a power of the meridian element. -/
theorem trGen_matUnit_mul_meridian_pow (ht : Admissible t) (z : R) (m k : ℕ) (U : Std (m + 1)) :
    trGen z m (matUnit ht U U * meridian (a := (t : R) - 1) (b := t) z m ^ k) =
      meridianEigen t z m U.shape ^ k * trGen z m (matUnit ht U U) := by
  classical
  have e : matUnit ht U U * meridian (a := (t : R) - 1) (b := t) z m ^ k =
      meridianEigen t z m U.shape ^ k • matUnit ht U U := by
    apply seminormalRep_injective ht (m + 1)
    rw [map_mul, map_pow, seminormalRep_meridian ht z, map_smul, seminormalRep_matUnit ht rfl,
      Matrix.diagonal_pow]
    ext A B
    rw [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.single_apply, Pi.pow_apply, smul_eq_mul]
    split_ifs with h
    · rw [← h.2, one_mul, mul_one]
    · rw [zero_mul, mul_zero]
  rw [e, map_smul, smul_eq_mul]

end ContentRep

end HeckeAlgebraB
