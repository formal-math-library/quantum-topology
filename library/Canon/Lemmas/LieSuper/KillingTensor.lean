import Canon.Lemmas.LieSuper.SimpleTensor
import Canon.Lemmas.Jacobi.StateSumInsert
import Canon.Jacobi.WheelDiagram
import Mathlib.LinearAlgebra.Trace

/-!
# The Killing form and the state sums of the bubble and of the triangle

For a metrized Lie superalgebra with zero odd part and an orthonormal basis, the matrices of the
maps `ad x` are antisymmetric. The state sum of the structure constants on the wheel with two
spokes is the Killing form `Tr(ad x ∘ ad y)`, and their state sum on the triangle is minus the
trace of the product of three maps `ad`, which is half the Killing form of a bracket with a
vector. So, when the Killing form is `c` times the form, the triangle multiplies the structure
constants by `c / 2`.

## Main results

* `LieSuperalgebraB.sum_structure_bubble`: the state sum on the wheel with two spokes is the
  Killing form.
* `LieSuperalgebraB.stateSum_structure_triangle`: the state sums on the triangle are `c / 2` times
  the structure constants when the Killing form is `c` times the form.
-/

namespace LieSuperalgebraB

namespace HomogeneousBasis

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L] {ι : Type*}
  {g : LieSuperalgebraB R L}

/-- When all vectors of a homogeneous basis are even, the odd part is zero. -/
theorem part_one_eq_bot_of_forall_degree (b : g.HomogeneousBasis ι) (hp : ∀ i, b.degree i = 0) :
    g.part 1 = ⊥ := by
  have htop : g.part 0 = ⊤ := by
    rw [eq_top_iff, ← b.basis.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h := b.mem_part i
    rwa [hp i] at h
  have h := g.isCompl.inf_eq_bot
  rwa [htop, top_inf_eq] at h

end HomogeneousBasis

section Killing

open Jacobi Jacobi.Diagram

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- The coordinates of a vector in an orthonormal basis are its products with the vectors of the
basis. -/
theorem repr_eq_of_orthonormal (w : Module.Basis ι K L)
    (hw : ∀ i j, B (w i) (w j) = if i = j then 1 else 0) (x : L) (k : ι) :
    w.repr x k = B x (w k) := by
  have e : B x (w k) = B (∑ i, w.repr x i • w i) (w k) := by rw [w.sum_repr]
  rw [e, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, hw, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The matrix of `ad x` in an orthonormal basis. -/
theorem toMatrix_bracket_apply (w : Module.Basis ι K L)
    (hw : ∀ i j, B (w i) (w j) = if i = j then 1 else 0) (x : L) (i j : ι) :
    LinearMap.toMatrix w w (g.bracket x) i j = B (g.bracket x (w j)) (w i) := by
  rw [LinearMap.toMatrix_apply, repr_eq_of_orthonormal w hw]

/-- When the odd part is zero, the matrix of `ad x` in an orthonormal basis is antisymmetric. -/
theorem transpose_toMatrix_bracket (h : g.IsMetrized B) (hodd : g.part 1 = ⊥)
    (w : Module.Basis ι K L) (hw : ∀ i j, B (w i) (w j) = if i = j then 1 else 0) (x : L) :
    (LinearMap.toMatrix w w (g.bracket x)).transpose = -LinearMap.toMatrix w w (g.bracket x) := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, toMatrix_bracket_apply w hw,
    toMatrix_bracket_apply w hw, h.invariant x (w i) (w j), h.invariant x (w j) (w i),
    bracket_skew_of_part_one_eq_bot hodd (w i) (w j), map_neg]

/-- When the odd part is zero, `ad [x, y]` is the commutator of `ad x` and `ad y`. -/
theorem bracket_bracket_of_part_one_eq_bot (hodd : g.part 1 = ⊥) (x y : L) :
    g.bracket (g.bracket x y) = g.bracket x ∘ₗ g.bracket y - g.bracket y ∘ₗ g.bracket x := by
  ext z
  have h := g.jacobi 0 0 0 x y z (mem_part_zero_of_part_one_eq_bot hodd x)
    (mem_part_zero_of_part_one_eq_bot hodd y) (mem_part_zero_of_part_one_eq_bot hodd z)
  simp only [ZMod.val_zero, mul_zero, pow_zero, one_smul] at h
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    bracket_skew_of_part_one_eq_bot hodd (g.bracket x y) z,
    bracket_skew_of_part_one_eq_bot hodd x z, map_neg]
  linear_combination (norm := module) -h

/-- When the odd part is zero, twice the trace of `ad x ∘ ad y ∘ ad z` is the trace of
`ad [x, y] ∘ ad z`: the matrices of `ad` in an orthonormal basis are antisymmetric. -/
theorem two_mul_trace_bracket_comp (h : g.IsMetrized B) (hodd : g.part 1 = ⊥)
    (w : Module.Basis ι K L) (hw : ∀ i j, B (w i) (w j) = if i = j then 1 else 0) (x y z : L) :
    2 * LinearMap.trace K L (g.bracket x ∘ₗ g.bracket y ∘ₗ g.bracket z) =
      LinearMap.trace K L (g.bracket (g.bracket x y) ∘ₗ g.bracket z) := by
  have hX := transpose_toMatrix_bracket h hodd w hw x
  have hY := transpose_toMatrix_bracket h hodd w hw y
  have hZ := transpose_toMatrix_bracket h hodd w hw z
  set X := LinearMap.toMatrix w w (g.bracket x) with hXd
  set Y := LinearMap.toMatrix w w (g.bracket y) with hYd
  set Z := LinearMap.toMatrix w w (g.bracket z) with hZd
  have e1 : LinearMap.trace K L (g.bracket x ∘ₗ g.bracket y ∘ₗ g.bracket z) =
      Matrix.trace (X * Y * Z) := by
    rw [LinearMap.trace_eq_matrix_trace K w, LinearMap.toMatrix_comp w w w,
      LinearMap.toMatrix_comp w w w, Matrix.mul_assoc]
  have e2 : LinearMap.trace K L (g.bracket (g.bracket x y) ∘ₗ g.bracket z) =
      Matrix.trace ((X * Y - Y * X) * Z) := by
    rw [bracket_bracket_of_part_one_eq_bot hodd, LinearMap.trace_eq_matrix_trace K w,
      LinearMap.toMatrix_comp w w w, map_sub, LinearMap.toMatrix_comp w w w,
      LinearMap.toMatrix_comp w w w]
  have e3 : Matrix.trace (Y * X * Z) = -Matrix.trace (X * Y * Z) := by
    rw [← Matrix.trace_transpose (Y * X * Z), Matrix.transpose_mul, Matrix.transpose_mul, hX, hY,
      hZ]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.trace_neg]
    rw [Matrix.trace_mul_comm]
  rw [e1, e2, Matrix.sub_mul, Matrix.trace_sub, e3]
  ring

/-- The sum of the products of three structure constants around a triangle, in an orthonormal
basis: minus the trace of the product of the three maps `ad`. -/
theorem sum_structure_triangle (w : Module.Basis ι K L)
    (hw : ∀ i j, B (w i) (w j) = if i = j then 1 else 0) (a b c : ι) :
    ∑ x, ∑ y, ∑ z, -B (g.bracket (w a) (w x)) (w z) * -B (g.bracket (w b) (w y)) (w x) *
        -B (g.bracket (w c) (w z)) (w y) =
      -LinearMap.trace K L (g.bracket (w a) ∘ₗ g.bracket (w b) ∘ₗ g.bracket (w c)) := by
  rw [LinearMap.trace_eq_matrix_trace K w, LinearMap.toMatrix_comp w w w,
    LinearMap.toMatrix_comp w w w, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, toMatrix_bracket_apply w hw]
  have e : ∀ F : ι → ι → ι → K, ∑ x, ∑ y, ∑ z, F x y z = ∑ z, ∑ x, ∑ y, F x y z := by
    intro F
    calc ∑ x, ∑ y, ∑ z, F x y z = ∑ x, ∑ z, ∑ y, F x y z :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ z, ∑ x, ∑ y, F x y z := Finset.sum_comm
  rw [e, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The state sum of a tensor on the triangle: the colours of the three edges are summed
over. -/
theorem stateSum_triangle {R : Type*} [CommRing R] (F : ι → ι → ι → R) (d : Fin 3 → ι) :
    triangle.stateSum F d = ∑ x, ∑ y, ∑ z, F (d 0) x z * F (d 1) y x * F (d 2) z y := by
  rw [stateSum_eq_sum_internal _ triangle _ triangleInner (by decide) (by decide) (by decide)]
  simp only [sum_fin_succ_fun, sum_fin_zero_fun]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  have h1 : (-1 : Fin 3) = 2 := rfl
  have h2 : (Fin.cons x (Fin.cons y (Fin.cons z Fin.elim0)) : Fin 3 → ι) 2 = z := rfl
  simp [vertexProd, Fin.prod_univ_three, triangleInner, h1, h2]

/-- For a metrized Lie superalgebra with zero odd part whose Killing form `Tr(ad x ∘ ad y)` is
`c` times the form, the state sums of the structure constants `-B([w i, w j], w k)` of an
orthonormal basis on the triangle are `c / 2` times the structure constants. -/
theorem stateSum_structure_triangle (h : g.IsMetrized B) (hodd : g.part 1 = ⊥)
    (w : Module.Basis ι K L) (hw : ∀ i j, B (w i) (w j) = if i = j then 1 else 0) (h2 : (2 : K) ≠ 0)
    {c : K} (hc : ∀ x y : L, LinearMap.trace K L (g.bracket x ∘ₗ g.bracket y) = c * B x y)
    (d : Fin 3 → ι) :
    triangle.stateSum (fun i j k => -B (g.bracket (w i) (w j)) (w k)) d =
      c / 2 * -B (g.bracket (w (d 0)) (w (d 1))) (w (d 2)) := by
  rw [stateSum_triangle, sum_structure_triangle w hw]
  have e := two_mul_trace_bracket_comp h hodd w hw (w (d 0)) (w (d 1)) (w (d 2))
  rw [hc] at e
  have e' : LinearMap.trace K L (g.bracket (w (d 0)) ∘ₗ g.bracket (w (d 1)) ∘ₗ g.bracket (w (d 2))) =
      c / 2 * B (g.bracket (w (d 0)) (w (d 1))) (w (d 2)) := by
    field_simp
    linear_combination e
  rw [e']
  ring

/-- The edges of the wheel with two spokes, as a colouring of its half-edges: the two edges of
the rim are numbered by the vertex that they leave in its slot `1`, and every leg is its own
edge. -/
def bubbleInner : HalfEdge (Fin 2) (Fin 2) → Fin 2 ⊕ Fin 2
  | Sum.inl (v, 0) => Sum.inr v
  | Sum.inl (v, 1) => Sum.inl v
  | Sum.inl (v, 2) => Sum.inl (v + 1)
  | Sum.inr l => Sum.inr l

/-- The state sum of a tensor on the wheel with two spokes: the colours of the two edges of the
rim are summed over. -/
theorem stateSum_wheelGraph_two {R : Type*} [CommRing R] (F : ι → ι → ι → R) (d : Fin 2 → ι) :
    (wheelGraph 2).stateSum F d = ∑ x, ∑ y, F (d 0) x y * F (d 1) y x := by
  rw [stateSum_eq_sum_internal _ (wheelGraph 2) _ bubbleInner (by decide) (by decide) (by decide)]
  simp only [sum_fin_succ_fun, sum_fin_zero_fun]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp [vertexProd, Fin.prod_univ_two, bubbleInner]

/-- The sum of the products of two structure constants around the wheel with two spokes, in an
orthonormal basis: the trace of the product of the two maps `ad`, the value of the Killing
form. -/
theorem sum_structure_bubble (w : Module.Basis ι K L)
    (hw : ∀ i j, B (w i) (w j) = if i = j then 1 else 0) (a b : ι) :
    ∑ x, ∑ y, -B (g.bracket (w a) (w x)) (w y) * -B (g.bracket (w b) (w y)) (w x) =
      LinearMap.trace K L (g.bracket (w a) ∘ₗ g.bracket (w b)) := by
  rw [LinearMap.trace_eq_matrix_trace K w, LinearMap.toMatrix_comp w w w, Matrix.trace,
    Finset.sum_comm]
  simp only [Matrix.diag_apply, Matrix.mul_apply, toMatrix_bracket_apply w hw]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  ring

end Killing

end LieSuperalgebraB
