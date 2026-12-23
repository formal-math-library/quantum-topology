/-
Products and derivatives in the inner product of endomorphisms.
-/
import Canon.Lemmas.GaugeAnalysis.WebElliptic.PartialDerivative
import Canon.Lemmas.GaugeAnalysis.WebFrameAlgebra

/-!
# The inner product of endomorphisms

## Main results

* `GaugeAnalysis.innerEnd_mul_left`: the adjoint moves a left factor across the inner product.
* `GaugeAnalysis.innerEnd_mul_right`: the adjoint moves a right factor across the inner product.
* `GaugeAnalysis.innerEnd_commutator`: the commutator with a skew endomorphism is skew for the inner
  product.
* `GaugeAnalysis.hasFDerivAt_innerEnd`: the inner product as a continuous bilinear map.
* `GaugeAnalysis.pderiv_innerEnd`: the partial derivative of the inner product, by the covariant
  derivatives along a skew connection.
-/

open Filter Set InstantonWeb Matrix
open scoped Manifold ContDiff Topology Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

/-- The adjoint moves a left factor across the inner product. -/
theorem innerEnd_mul_left (h a b : End3) : innerEnd (h * a) b = innerEnd a (star h * b) := by
  simp only [innerEnd, ContinuousLinearMap.star_eq_adjoint]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (ContinuousLinearMap.adjoint_inner_right h _ _).symm

/-- The adjoint moves a right factor across the inner product. -/
theorem innerEnd_mul_right (h a b : End3) : innerEnd (a * h) b = innerEnd a (b * star h) := by
  rw [innerEnd_eq_trace, innerEnd_eq_trace, star_mul, mul_assoc,
    ContinuousLinearMap.toLinearMap_mul, LinearMap.trace_mul_comm,
    ← ContinuousLinearMap.toLinearMap_mul, mul_assoc]

/-- The commutator with a skew endomorphism is skew for the inner product. -/
theorem innerEnd_commutator {h : End3} (hh : star h = -h) (a b : End3) :
    innerEnd (h * a - a * h) b = -innerEnd a (h * b - b * h) := by
  have hsub : ∀ u v : End3, innerEnd (u - v) b = innerEnd u b - innerEnd v b :=
    fun u v => map_sub (innerEndLeft b) u v
  have hsub' : ∀ u v : End3, innerEnd a (u - v) = innerEnd a u - innerEnd a v := fun u v => by
    rw [innerEnd_comm, innerEnd_comm a u, innerEnd_comm a v]
    exact map_sub (innerEndLeft a) u v
  have hneg : ∀ u : End3, innerEnd a (-u) = -innerEnd a u := fun u => by
    rw [innerEnd_comm, innerEnd_comm a u]
    exact map_neg (innerEndLeft a) u
  rw [hsub, hsub', innerEnd_mul_left, innerEnd_mul_right, hh, neg_mul_end3, mul_neg_end3, hneg,
    hneg]
  ring

/-- The inner product as a continuous bilinear map. -/
theorem hasFDerivAt_innerEnd {n : ℕ} {f h : Coord n → End3} {x : Coord n}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (v : Coord n) :
    fderiv ℝ (fun y => innerEnd (f y) (h y)) x v =
      innerEnd (fderiv ℝ f x v) (h x) + innerEnd (f x) (fderiv ℝ h x v) := by
  have hk : ∀ k : Fin 3, DifferentiableAt ℝ
      (fun y => inner ℝ (f y (EuclideanSpace.single k 1)) (h y (EuclideanSpace.single k 1))) x :=
    fun k => (hf.clm_apply (differentiableAt_const _)).inner ℝ
      (hh.clm_apply (differentiableAt_const _))
  have hk' : ∀ k : Fin 3, fderiv ℝ
      (fun y => inner ℝ (f y (EuclideanSpace.single k 1)) (h y (EuclideanSpace.single k 1))) x v =
      inner ℝ (fderiv ℝ f x v (EuclideanSpace.single k 1)) (h x (EuclideanSpace.single k 1)) +
        inner ℝ (f x (EuclideanSpace.single k 1)) (fderiv ℝ h x v (EuclideanSpace.single k 1)) := by
    intro k
    rw [fderiv_inner_apply ℝ (hf.clm_apply (differentiableAt_const _))
      (hh.clm_apply (differentiableAt_const _)), fderiv_clm_apply hf (differentiableAt_const _),
      fderiv_clm_apply hh (differentiableAt_const _)]
    simp [fderiv_fun_const, add_comm]
  simp only [innerEnd, div_eq_mul_inv]
  rw [fderiv_mul_const (DifferentiableAt.fun_sum fun k _ => hk k),
    fderiv_fun_sum fun k _ => hk k]
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
    Finset.sum_apply, hk', Finset.sum_add_distrib, smul_eq_mul]
  ring

/-- The partial derivative of the inner product, by the covariant derivatives along a skew
connection. -/
theorem pderiv_innerEnd {n : ℕ} {B : Coord n → Fin n → End3} {μ : Fin n} {f h : Coord n → End3}
    {x : Coord n} (hB : star (B x μ) = -B x μ) (hf : DifferentiableAt ℝ f x)
    (hh : DifferentiableAt ℝ h x) :
    pderiv μ (fun y => innerEnd (f y) (h y)) x =
      innerEnd (covAt B μ f x) (h x) + innerEnd (f x) (covAt B μ h x) := by
  have hr : ∀ u v : End3, innerEnd (f x) (u + v) = innerEnd (f x) u + innerEnd (f x) v :=
    fun u v => by
      rw [innerEnd_comm, innerEnd_add_left, innerEnd_comm u, innerEnd_comm v]
  rw [pderiv, hasFDerivAt_innerEnd hf hh, covAt, covAt, innerEnd_add_left,
    innerEnd_commutator hB, hr]
  simp only [pderiv]
  ring

end GaugeAnalysis

end
