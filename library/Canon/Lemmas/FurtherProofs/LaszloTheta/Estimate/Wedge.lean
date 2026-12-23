/-
Exterior products of vectors by their minors.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.CauchyBinet
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Exterior products in coordinates

The exterior product of `k` vectors of `ℂ ^ M` is the vector of the minors of their matrix.  It
vanishes exactly if the vectors are dependent, its norm depends on their inner products alone, and
it is the product of the first vector with the exterior product of the others.

## Main definitions

* `LaszloTheta.wedge`: the exterior product of vectors.
* `LaszloTheta.wedgeMul`: the exterior product of a vector and a multivector.

## Main results

* `LaszloTheta.inner_wedge`: the inner product of two exterior products.
* `LaszloTheta.wedgeMul_wedge_eq_zero_iff`: the span of independent vectors is read off from their
  exterior product.
-/

noncomputable section

open Matrix Module
open scoped InnerProductSpace

namespace LaszloTheta

variable {k M : ℕ}

/-- The exterior product of vectors, with the minors of their matrix as coordinates. -/
def wedge (v : Fin k → Fin M → ℂ) : EuclideanSpace ℂ (Fin k ↪o Fin M) :=
  WithLp.toLp 2 fun s => (of fun a b => v a (s b)).det

/-- The exterior product of a vector and a multivector, by the expansion of minors along a row. -/
def wedgeMul : (Fin M → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin k ↪o Fin M) →ₗ[ℂ]
    EuclideanSpace ℂ (Fin (k + 1) ↪o Fin M) :=
  LinearMap.mk₂ ℂ (fun x ω => WithLp.toLp 2 fun s =>
      ∑ b : Fin (k + 1), (-1) ^ (b : ℕ) * x (s b) * ω ((Fin.succAboveOrderEmb b).trans s))
    (fun x y ω => by ext s; simp [mul_add, add_mul, Finset.sum_add_distrib])
    (fun a x ω => by
      ext s
      simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring)
    (fun x ω ω' => by ext s; simp [mul_add, Finset.sum_add_distrib])
    (fun a x ω => by
      ext s
      simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring)

/-- The exterior product is that of the first vector and of the exterior product of the others. -/
theorem wedge_succ (v : Fin (k + 1) → Fin M → ℂ) :
    wedge v = wedgeMul (v 0) (wedge fun a => v a.succ) := by
  ext s
  exact det_succ_row_zero _

/-- The inner product of two exterior products is a determinant of Gram. -/
theorem inner_wedge (u v : Fin k → Fin M → ℂ) :
    ⟪wedge u, wedge v⟫_ℂ = (of fun a b => star (u a) ⬝ᵥ v b).det := by
  have h := GarsideBaxter.det_submatrix_mul_eq_sum_orderEmbedding
    (of fun a i => star (u a i)) (of fun i b => v b i) (id : Fin k → Fin k) id
  rw [submatrix_id_id] at h
  refine Eq.trans ?_ (h.symm.trans (congrArg det ?_))
  · rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [RCLike.inner_apply, mul_comm]
    congr 1
    · exact (starRingEnd ℂ).map_det _
    · exact (det_transpose _).symm
  · ext a b
    simp [mul_apply, dotProduct]

/-- The exterior product is not zero exactly if the vectors are independent. -/
theorem wedge_ne_zero_iff {v : Fin k → Fin M → ℂ} : wedge v ≠ 0 ↔ LinearIndependent ℂ v := by
  rw [← inner_self_ne_zero (𝕜 := ℂ), inner_wedge, ← LinearMap.linearIndependent_iff
    (WithLp.linearEquiv 2 ℂ (Fin M → ℂ)).symm.toLinearMap (LinearEquiv.ker _),
    ← det_gram_ne_zero_iff_linearIndependent (𝕜 := ℂ)]
  refine not_congr (Eq.congr_left (congrArg det ?_))
  ext a b
  simp [gram_apply, PiLp.inner_apply, dotProduct, mul_comm]

/-- The vectors whose exterior product with independent vectors vanishes are those in their span. -/
theorem wedgeMul_wedge_eq_zero_iff {v : Fin k → Fin M → ℂ} (hv : LinearIndependent ℂ v)
    {x : Fin M → ℂ} : wedgeMul x (wedge v) = 0 ↔ x ∈ Submodule.span ℂ (Set.range v) := by
  have h : wedge (vecCons x v) = wedgeMul x (wedge v) := wedge_succ _
  rw [← h, ← not_iff_not, ← ne_eq, wedge_ne_zero_iff]
  exact linearIndependent_finCons.trans (and_iff_right hv)

/-- For a vector in the span of independent vectors, the exterior product with all but the first of
them is proportional to their exterior product. -/
theorem exists_wedgeMul_eq_smul {v : Fin (k + 1) → Fin M → ℂ} (hv : LinearIndependent ℂ v)
    {x : Fin M → ℂ} (hx : wedgeMul x (wedge v) = 0) :
    ∃ a : ℂ, wedgeMul x (wedge fun b => v b.succ) = a • wedge v := by
  have hv' : LinearIndependent ℂ fun b : Fin k => v b.succ :=
    hv.comp Fin.succ (Fin.succ_injective k)
  have hr : Set.range v = insert (v 0) (Set.range fun b : Fin k => v b.succ) := by
    rw [← Fin.range_cons]
    exact congrArg Set.range (Fin.cons_self_tail v).symm
  obtain ⟨a, w, hw, rfl⟩ := Submodule.mem_span_insert.1
    (hr ▸ (wedgeMul_wedge_eq_zero_iff hv).1 hx)
  exact ⟨a, by rw [map_add, LinearMap.add_apply, (wedgeMul_wedge_eq_zero_iff hv').2 hw, add_zero,
    map_smul, LinearMap.smul_apply, wedge_succ v]⟩

end LaszloTheta
