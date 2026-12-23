/-
The quadratic relations of the trinion of SL₃ and their invariance under the three groups.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The quadratic relations of the trinion of `SL₃`

A triple consists of three `3 × 3` matrices, a tensor in `(A³)^{⊗3}` and a tensor in the cube of
the dual.  `Relations` lists the quadrics of the minimal orbit of `e₆` in these coordinates, for
the third leg; they are kept by three matrices of determinant one.

## Main definitions

* `SlThree.Triple`, `SlThree.Triple.act`: triples and the action of three matrices on them.
* `SlThree.Triple.Relations`: the quadrics.

## Main results

* `SlThree.Triple.Relations.act`: the quadrics are invariant.
* `SlThree.Triple.Relations.det_slice`: the determinant of a slice of the tensor.
-/

open Matrix

namespace GarsideBaxter.MooreTachikawa.SlThree

variable {A : Type*} [CommRing A]

section Scalars

variable [Algebra ℂ A] {S : Subalgebra ℂ A}

/-- A factor two cancels. -/
theorem two_mul_cancel {a b : A} (h : 2 * a = 2 * b) : a = b := by
  have h2 : IsUnit (2 : A) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.2 (two_ne_zero (α := ℂ))).map (algebraMap ℂ A)
  exact h2.mul_left_cancel h

/-- Division by two. -/
theorem mem_of_two_mul {y : A} (hy : 2 * y ∈ S) : y ∈ S := by
  rw [show y = (2⁻¹ : ℂ) • (2 * y) by
    rw [two_mul, ← two_smul ℂ y, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]]
  exact S.smul_mem hy _

/-- Division by three. -/
theorem mem_of_three_mul {y : A} (hy : 3 * y ∈ S) : y ∈ S := by
  rw [show y = (3⁻¹ : ℂ) • (3 * y) by
    rw [show 3 * y = (3 : ℂ) • y by rw [Algebra.smul_def, map_ofNat], smul_smul,
      inv_mul_cancel₀ three_ne_zero, one_smul]]
  exact S.smul_mem hy _

/-- Division by an element with inverse in the subalgebra. -/
theorem mem_of_mul_mem {r t y : A} (hr : r * t = 1) (hrS : r ∈ S) (hy : t * y ∈ S) : y ∈ S := by
  rw [show y = r * (t * y) by rw [← mul_assoc, hr, one_mul]]
  exact S.mul_mem hrS hy

/-- The adjugate of a matrix with entries in the subalgebra. -/
theorem adjugate_mem {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n A}
    (h : ∀ i j, X i j ∈ S) (i j : n) : X.adjugate i j ∈ S := by
  rw [show X = (Matrix.of fun a b ↦ (⟨X a b, h a b⟩ : S)).map S.val from rfl,
    ← AlgHom.mapMatrix_apply, ← AlgHom.map_adjugate]
  exact SetLike.coe_mem _

end Scalars

/-- The slice of a tensor at a vector on the third leg. -/
def slice (Q : Fin 3 → Fin 3 → Fin 3 → A) (α : Fin 3 → A) : Matrix (Fin 3) (Fin 3) A :=
  .of fun i j ↦ Q i j ⬝ᵥ α

/-- Three matrices, a tensor and a cotensor on three legs. -/
@[ext]
structure Triple (A : Type*) where
  /-- The moment of each leg. -/
  moment : Fin 3 → Matrix (Fin 3) (Fin 3) A
  /-- The tensor. -/
  tensor : Fin 3 → Fin 3 → Fin 3 → A
  /-- The cotensor. -/
  cotensor : Fin 3 → Fin 3 → Fin 3 → A

namespace Triple

/-- The action of three matrices, inverses being taken as adjugates. -/
def act (g : Fin 3 → Matrix (Fin 3) (Fin 3) A) (x : Triple A) : Triple A where
  moment r := g r * x.moment r * (g r).adjugate
  tensor i j k := (g 0 * slice x.tensor (g 2 k) * (g 1)ᵀ) i j
  cotensor i j k := ((g 0).adjugateᵀ * slice x.cotensor ((g 2).adjugateᵀ k) * (g 1).adjugate) i j

/-- The moments of the image of a triple. -/
theorem act_moment (g : Fin 3 → Matrix (Fin 3) (Fin 3) A) (x : Triple A) (r : Fin 3) :
    (x.act g).moment r = g r * x.moment r * (g r).adjugate :=
  rfl

/-- The slices of the tensor of the image of a triple. -/
theorem slice_act_tensor (g : Fin 3 → Matrix (Fin 3) (Fin 3) A) (x : Triple A) (α : Fin 3 → A) :
    slice (x.act g).tensor α = g 0 * slice x.tensor ((g 2)ᵀ *ᵥ α) * (g 1)ᵀ := by
  ext i j
  simp only [act, slice, Matrix.of_apply, mul_apply, mulVec, dotProduct, transpose_apply,
    Fin.sum_univ_three]
  ring

/-- The slices of the cotensor of the image of a triple. -/
theorem slice_act_cotensor (g : Fin 3 → Matrix (Fin 3) (Fin 3) A) (x : Triple A) (v : Fin 3 → A) :
    slice (x.act g).cotensor v =
      (g 0).adjugateᵀ * slice x.cotensor ((g 2).adjugate *ᵥ v) * (g 1).adjugate := by
  ext i j
  simp only [act, slice, Matrix.of_apply, mul_apply, mulVec, dotProduct, transpose_apply,
    Fin.sum_univ_three]
  ring

/-- The quadrics of the trinion, with the third leg in the place of the slices. -/
structure Relations (x : Triple A) : Prop where
  /-- The moments are traceless. -/
  trace_moment : ∀ r, (x.moment r).trace = 0
  /-- The moments have one trace of the square. -/
  trace_sq_moment : ∀ r, (x.moment r * x.moment r).trace = (x.moment 0 * x.moment 0).trace
  /-- The moments have one determinant. -/
  det_moment : ∀ r, (x.moment r).det = (x.moment 0).det
  /-- The first moment acts on the slices as the third does. -/
  moment_mul_slice : ∀ α, x.moment 0 * slice x.tensor α = slice x.tensor ((x.moment 2)ᵀ *ᵥ α)
  /-- The second moment acts on the slices as the third does. -/
  slice_mul_moment : ∀ α, slice x.tensor α * (x.moment 1)ᵀ = slice x.tensor ((x.moment 2)ᵀ *ᵥ α)
  /-- The first moment acts on the slices of the cotensor as the third does. -/
  moment_mul_coslice : ∀ v, (x.moment 0)ᵀ * slice x.cotensor v =
    slice x.cotensor (x.moment 2 *ᵥ v)
  /-- The second moment acts on the slices of the cotensor as the third does. -/
  coslice_mul_moment : ∀ v, slice x.cotensor v * x.moment 1 = slice x.cotensor (x.moment 2 *ᵥ v)
  /-- The minors of a slice are a slice of the cotensor. -/
  adjugate_slice : ∀ α, (slice x.tensor α).adjugateᵀ =
    slice x.cotensor (α ⨯₃ ((x.moment 2)ᵀ *ᵥ α))
  /-- The minors of a slice of the cotensor are a slice of the tensor. -/
  adjugate_coslice : ∀ v, (slice x.cotensor v).adjugateᵀ = slice x.tensor (v ⨯₃ (x.moment 2 *ᵥ v))
  /-- The product of a slice with one of the cotensor, in the first moment. -/
  slice_mul_coslice : ∀ α v, (2 : A) • (slice x.tensor α * (slice x.cotensor v)ᵀ) =
    ((α ⬝ᵥ v) * (x.moment 0 * x.moment 0).trace) • (1 : Matrix (Fin 3) (Fin 3) A) -
      (2 : A) • ((α ⬝ᵥ v) • (x.moment 0 * x.moment 0) + (α ⬝ᵥ x.moment 2 *ᵥ v) • x.moment 0 +
        (α ⬝ᵥ x.moment 2 *ᵥ x.moment 2 *ᵥ v) • (1 : Matrix (Fin 3) (Fin 3) A))

/-- The cross product of the images of two vectors. -/
theorem crossProduct_mulVec (g : Matrix (Fin 3) (Fin 3) A) (u w : Fin 3 → A) :
    (g *ᵥ u) ⨯₃ (g *ᵥ w) = g.adjugateᵀ *ᵥ (u ⨯₃ w) := by
  ext i
  fin_cases i <;>
    simp [cross_apply, mulVec, dotProduct, Fin.sum_univ_three, adjugate_fin_three] <;> ring

section

variable {g : Fin 3 → Matrix (Fin 3) (Fin 3) A} (hg : ∀ r, (g r).det = 1)
include hg

/-- The adjugate of a matrix of determinant one is a left inverse. -/
theorem adjugate_mul_act (r : Fin 3) : (g r).adjugate * g r = 1 := by
  rw [adjugate_mul, hg, one_smul]

/-- The adjugate of a matrix of determinant one is a right inverse. -/
theorem mul_adjugate_act (r : Fin 3) : g r * (g r).adjugate = 1 := by
  rw [mul_adjugate, hg, one_smul]

/-- A matrix of determinant one is the adjugate of its adjugate. -/
theorem adjugate_adjugate_act (r : Fin 3) : (g r).adjugate.adjugate = g r := by
  rw [adjugate_adjugate _ (by simp), hg, one_pow, one_smul]

/-- The vector at which a slice is taken, after a moment. -/
theorem transpose_mulVec_moment_act (x : Triple A) (r : Fin 3) (α : Fin 3 → A) :
    (g r)ᵀ *ᵥ ((x.act g).moment r)ᵀ *ᵥ α = (x.moment r)ᵀ *ᵥ (g r)ᵀ *ᵥ α := by
  rw [mulVec_mulVec, mulVec_mulVec, ← transpose_mul, ← transpose_mul, act_moment, Matrix.mul_assoc,
    Matrix.mul_assoc, adjugate_mul_act hg, Matrix.mul_one]

/-- The covector at which a slice is taken, after a moment. -/
theorem adjugate_mulVec_moment_act (x : Triple A) (r : Fin 3) (v : Fin 3 → A) :
    (g r).adjugate *ᵥ (x.act g).moment r *ᵥ v = x.moment r *ᵥ (g r).adjugate *ᵥ v := by
  rw [mulVec_mulVec, mulVec_mulVec, act_moment, Matrix.mul_assoc, ← Matrix.mul_assoc,
    adjugate_mul_act hg, Matrix.one_mul]

/-- The adjugate cancels a factor on the left. -/
theorem adjugate_mul_cancel (r : Fin 3) (X : Matrix (Fin 3) (Fin 3) A) :
    (g r).adjugate * (g r * X) = X := by
  rw [← Matrix.mul_assoc, adjugate_mul_act hg, Matrix.one_mul]

/-- The transpose cancels the transposed adjugate. -/
theorem transpose_mul_adjugate_cancel (r : Fin 3) (X : Matrix (Fin 3) (Fin 3) A) :
    (g r)ᵀ * ((g r).adjugateᵀ * X) = X := by
  rw [← Matrix.mul_assoc, ← transpose_mul, adjugate_mul_act hg, transpose_one, Matrix.one_mul]

/-- Conjugation keeps the trace. -/
theorem trace_conj_act (r : Fin 3) (X : Matrix (Fin 3) (Fin 3) A) :
    (g r * X * (g r).adjugate).trace = X.trace := by
  rw [Matrix.trace_mul_comm, adjugate_mul_cancel hg]

/-- The squares of the moments of the image of a triple. -/
theorem sq_moment_act (x : Triple A) (r : Fin 3) :
    (x.act g).moment r * (x.act g).moment r =
      g r * (x.moment r * x.moment r) * (g r).adjugate := by
  simp only [act_moment, Matrix.mul_assoc, adjugate_mul_cancel hg]

/-- Transpose and adjugate keep the pairing. -/
theorem dotProduct_adjugate (r : Fin 3) (α w : Fin 3 → A) :
    (g r)ᵀ *ᵥ α ⬝ᵥ (g r).adjugate *ᵥ w = α ⬝ᵥ w := by
  rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, mul_adjugate_act hg, one_mulVec]

/-- The quadrics are invariant under three matrices of determinant one. -/
theorem Relations.act {x : Triple A} (hx : x.Relations) : (x.act g).Relations where
  trace_moment r := by rw [act_moment, trace_conj_act hg, hx.trace_moment]
  trace_sq_moment r := by
    rw [sq_moment_act hg, sq_moment_act hg, trace_conj_act hg, trace_conj_act hg,
      hx.trace_sq_moment]
  det_moment r := by
    simp only [act_moment, det_mul, det_adjugate, hg, one_pow, one_mul, mul_one, hx.det_moment]
  moment_mul_slice α := by
    rw [slice_act_tensor, slice_act_tensor, transpose_mulVec_moment_act hg, ← hx.moment_mul_slice]
    simp only [act_moment, Matrix.mul_assoc, adjugate_mul_cancel hg]
  slice_mul_moment α := by
    rw [slice_act_tensor, slice_act_tensor, transpose_mulVec_moment_act hg, ← hx.slice_mul_moment]
    simp only [act_moment, transpose_mul, Matrix.mul_assoc, transpose_mul_adjugate_cancel hg]
  moment_mul_coslice v := by
    rw [slice_act_cotensor, slice_act_cotensor, adjugate_mulVec_moment_act hg,
      ← hx.moment_mul_coslice]
    simp only [act_moment, transpose_mul, Matrix.mul_assoc, transpose_mul_adjugate_cancel hg]
  coslice_mul_moment v := by
    rw [slice_act_cotensor, slice_act_cotensor, adjugate_mulVec_moment_act hg,
      ← hx.coslice_mul_moment]
    simp only [act_moment, Matrix.mul_assoc, adjugate_mul_cancel hg]
  adjugate_slice α := by
    rw [slice_act_tensor, adjugate_mul_distrib, adjugate_mul_distrib, transpose_mul, transpose_mul,
      hx.adjugate_slice, slice_act_cotensor, ← adjugate_transpose, transpose_transpose,
      ← transpose_mulVec_moment_act hg, crossProduct_mulVec, ← adjugate_transpose,
      transpose_transpose, Matrix.mul_assoc]
  adjugate_coslice v := by
    rw [slice_act_cotensor, adjugate_mul_distrib, adjugate_mul_distrib, transpose_mul,
      transpose_mul, hx.adjugate_coslice, slice_act_tensor, ← adjugate_transpose,
      adjugate_adjugate_act hg, adjugate_adjugate_act hg, transpose_transpose,
      ← adjugate_mulVec_moment_act hg, crossProduct_mulVec, adjugate_adjugate_act hg,
      Matrix.mul_assoc]
  slice_mul_coslice α v := by
    have h := congrArg (fun X ↦ g 0 * X * (g 0).adjugate)
      (hx.slice_mul_coslice ((g 2)ᵀ *ᵥ α) ((g 2).adjugate *ᵥ v))
    simp only [dotProduct_adjugate hg, ← adjugate_mulVec_moment_act hg] at h
    simp only [slice_act_tensor, slice_act_cotensor, sq_moment_act hg, trace_conj_act hg,
      transpose_mul, transpose_transpose] at h ⊢
    rw [act_moment g x 0]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_one, mul_adjugate_act hg, Matrix.mul_assoc,
      transpose_mul_adjugate_cancel hg] at h ⊢
    exact h

end

/-- The determinant of a slice of the tensor. -/
theorem Relations.det_slice [Algebra ℂ A] {x : Triple A} (hx : x.Relations) (α : Fin 3 → A) :
    (slice x.tensor α).det = -(((x.moment 2)ᵀ *ᵥ (x.moment 2)ᵀ *ᵥ α) ⬝ᵥ
      (α ⨯₃ ((x.moment 2)ᵀ *ᵥ α))) := by
  refine two_mul_cancel ?_
  set w := α ⨯₃ ((x.moment 2)ᵀ *ᵥ α)
  have h := hx.slice_mul_coslice α w
  rw [← hx.adjugate_slice, transpose_transpose, mul_adjugate] at h
  have hv : ∀ a b : Fin 3 → A, (x.moment 2)ᵀ *ᵥ a ⬝ᵥ b = a ⬝ᵥ x.moment 2 *ᵥ b := fun a b ↦ by
    rw [mulVec_transpose, ← dotProduct_mulVec]
  have h0 : α ⬝ᵥ w = 0 := dot_self_cross _ _
  have h1 : α ⬝ᵥ x.moment 2 *ᵥ w = 0 := by rw [← hv]; exact dot_cross_self _ _
  rw [h0, h1, ← hv, ← hv] at h
  simpa using congrFun (congrFun h 0) 0

end Triple

end GarsideBaxter.MooreTachikawa.SlThree
