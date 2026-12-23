/-
Riemannian metrics given by scalar products.
-/
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfMetric

/-!
# Riemannian metrics given by scalar products

A Riemannian metric on an oriented manifold is given by scalar products on the tangent spaces.

## Main definition

* `FurtherProofs.InstantonKnot.PositiveCover.ofScalar`: the metric.
-/

open scoped Manifold ContDiff Matrix
open Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace Manifold

variable {n : ℕ} {A : M → Matrix (Fin n) (Fin n) ℝ} {s : Set M}

/-- The determinant of a smooth field of matrices is smooth. -/
theorem contMDiffOn_det (hA : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => A x i j) s) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => (A x).det) s := by
  simp only [Matrix.det_apply']
  exact contMDiffOn_finsetSum fun σ _ => contMDiffOn_const.mul
    (contMDiffOn_finsetProd fun k _ => hA _ _)

/-- The inverse of a smooth field of invertible matrices is smooth. -/
theorem contMDiffOn_matrix_inv (hA : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => A x i j) s)
    (hd : ∀ x ∈ s, (A x).det ≠ 0) (i j : Fin n) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => (A x)⁻¹ i j) s := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine ContMDiffOn.mul (fun x hx => ?_) (contMDiffOn_det fun k l => ?_)
  · exact ContDiffAt.comp_contMDiffWithinAt (f := fun x => (A x).det) (contDiffAt_inv ℝ (hd x hx))
      (contMDiffOn_det hA x hx)
  · by_cases h : k = j
    · subst h
      simp only [Matrix.updateRow_self]
      exact contMDiffOn_const
    · simp only [Matrix.updateRow_ne h]
      exact hA k l

end Manifold

namespace FurtherProofs.InstantonKnot.PositiveCover

variable [IsManifold I ∞ M] {n : ℕ}

variable {C : PositiveCover I M n} (B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)

/-- The scalar products of the vectors of a frame. -/
def scalars (C : PositiveCover I M n) (k : C.Index) (x : M) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => B x (C.frame k i x) (C.frame k j x)

theorem scalars_eq {k l : C.Index} {x : M} (hl : x ∈ C.source l) :
    C.scalars B k x = C.change k l x * C.scalars B l x * (C.change k l x)ᵀ := by
  ext i j
  rw [scalars, Matrix.of_apply, frame_eq_sum hl i, frame_eq_sum hl j]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul, scalars,
    Matrix.of_apply]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The Riemannian metric with the scalar products `B`. -/
def ofScalar (hsymm : ∀ x X Y, B x X Y = B x Y X) (hpos : ∀ x X, X ≠ 0 → 0 < B x X X)
    (hB : ∀ k i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => C.scalars B k x i j) (C.source k)) :
    C.Metric :=
  have hdef (k : C.Index) (x : M) (hx : x ∈ C.source k) : (C.scalars B k x).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.ext fun i j => hsymm x _ _) fun c hc => ?_
    have h1 : ∑ i, c i • C.frame k i x ≠ 0 := fun h => hc (funext
      (Fintype.linearIndependent_iff.1 ((C.isLocalFrameOn k).linearIndependent hx) c h))
    refine (hpos x _ h1).trans_eq ?_
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, scalars, Matrix.of_apply]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hsymm]; ring
  { gram := fun k x => (C.scalars B k x)⁻¹
    posDef := fun k x hx => (hdef k x hx).inv
    contMDiffOn_gram := fun k => Manifold.contMDiffOn_matrix_inv (hB k) fun x hx =>
      (hdef k x hx).det_pos.ne'
    gram_eq := fun k l x hk hl => by
      have h1 := (det_change_pos (C := C) hl hk).ne'.isUnit
      have h2 : IsUnit (C.change l k x)ᵀ.det := by rwa [Matrix.det_transpose]
      rw [scalars_eq B (k := l) hk, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h2, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ h1, Matrix.mul_one] }

end FurtherProofs.InstantonKnot.PositiveCover
