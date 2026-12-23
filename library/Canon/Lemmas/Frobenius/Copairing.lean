/-
Contractions of tensors against a bilinear form, snake relations, inverse copairings and
Frobenius triples.
-/
import Canon.Frobenius.Triple
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Snake relations, inverse copairings and Frobenius triples

Let `b` be a bilinear form on a `k`-module `M`. A tensor `u = ∑ pₗ ⊗ qₗ` of `M ⊗[k] M` has a right
contraction `a ↦ ∑ b(qₗ, a) • pₗ` and a left contraction `a ↦ ∑ b(a, pₗ) • qₗ`; the snake relations
`Frobenius.SnakeRelations b e` say that both contractions of `e` are the identity.

## Main results

* `Frobenius.SnakeRelations.unique`: at most one tensor satisfies the snake relations with a
  given bilinear form.
* `Frobenius.SnakeRelations.finite`, `.projective`, `.bijective`, `.nondegenerate`: a module with
  a form and a tensor that satisfy the snake relations is finitely generated projective, and
  `x ↦ b(x, ·)` is a bijection onto the dual; in particular the form is non-degenerate.
* `Frobenius.exists_snakeRelations`: the converse.
* `Frobenius.isFrobeniusTriple_iff_snakeRelations`: `(A, ε, e)` is a Frobenius triple exactly
  when `b(x, y) = ε (x * y)` and `e` satisfy the snake relations.
* `Frobenius.isInverseCopairing_iff`: `e` is the copairing inverse to a form `b` on an algebra
  `A` exactly when `b(x, y) = ε (x * y)` for `ε = b(·, 1)` and `(A, ε, e)` is a Frobenius triple.
* `Frobenius.isInverseCopairing_of_assoc_of_snakeRelations`,
  `Frobenius.isInverseCopairing_of_isCentralElement_of_snakeRelations`: given the snake
  relations, either of `b(x * y, z) = b(x, y * z)` and the centrality of `e` implies the other.
* `Frobenius.IsFrobeniusTriple.symmetric_iff_isBicentralElement`: the functional of a Frobenius
  triple is trace-like exactly when its copairing is bicentral.
-/

open scoped TensorProduct

namespace Frobenius

section Module

variable {k M : Type*} [CommRing k] [AddCommMonoid M] [Module k M]

/-- The right contraction of a tensor `u = ∑ pₗ ⊗ qₗ` against a bilinear form `b`: the linear
map `a ↦ ∑ b(qₗ, a) • pₗ`. -/
noncomputable def rightContraction (b : M →ₗ[k] M →ₗ[k] k) (u : M ⊗[k] M) : M →ₗ[k] M :=
  (TensorProduct.rid k M).toLinearMap ∘ₗ LinearMap.applyₗ u ∘ₗ LinearMap.lTensorHom M ∘ₗ b.flip

/-- The left contraction of a tensor `u = ∑ pₗ ⊗ qₗ` against a bilinear form `b`: the linear
map `a ↦ ∑ b(a, pₗ) • qₗ`. -/
noncomputable def leftContraction (b : M →ₗ[k] M →ₗ[k] k) (u : M ⊗[k] M) : M →ₗ[k] M :=
  (TensorProduct.lid k M).toLinearMap ∘ₗ LinearMap.applyₗ u ∘ₗ LinearMap.rTensorHom M ∘ₗ b

/-- The right contraction of `u` at `a` is `(id ⊗ b(·, a)) u`, read in `M ⊗ k = M`. -/
@[simp]
theorem rightContraction_apply (b : M →ₗ[k] M →ₗ[k] k) (u : M ⊗[k] M) (a : M) :
    rightContraction b u a = TensorProduct.rid k M ((b.flip a).lTensor M u) := rfl

/-- The left contraction of `u` at `a` is `(b(a, ·) ⊗ id) u`, read in `k ⊗ M = M`. -/
@[simp]
theorem leftContraction_apply (b : M →ₗ[k] M →ₗ[k] k) (u : M ⊗[k] M) (a : M) :
    leftContraction b u a = TensorProduct.lid k M ((b a).rTensor M u) := rfl

/-- The right contraction is additive in the tensor. -/
theorem rightContraction_add (b : M →ₗ[k] M →ₗ[k] k) (u v : M ⊗[k] M) :
    rightContraction b (u + v) = rightContraction b u + rightContraction b v := by
  ext a; simp

/-- The left contraction is additive in the tensor. -/
theorem leftContraction_add (b : M →ₗ[k] M →ₗ[k] k) (u v : M ⊗[k] M) :
    leftContraction b (u + v) = leftContraction b u + leftContraction b v := by
  ext a; simp

/-- The right contraction of the zero tensor is zero. -/
theorem rightContraction_zero (b : M →ₗ[k] M →ₗ[k] k) :
    rightContraction b (0 : M ⊗[k] M) = 0 := by
  ext a; simp

/-- The left contraction of the zero tensor is zero. -/
theorem leftContraction_zero (b : M →ₗ[k] M →ₗ[k] k) :
    leftContraction b (0 : M ⊗[k] M) = 0 := by
  ext a; simp

/-- Exchange of contractions: for tensors `u = ∑ pₗ ⊗ qₗ` and `e = ∑ xᵢ ⊗ yᵢ`, both sides are
`∑ b(qₗ, xᵢ) • pₗ ⊗ yᵢ`. -/
theorem rTensor_rightContraction_eq_lTensor_leftContraction (b : M →ₗ[k] M →ₗ[k] k)
    (u e : M ⊗[k] M) :
    (rightContraction b u).rTensor M e = (leftContraction b e).lTensor M u := by
  induction u using TensorProduct.induction_on with
  | zero => simp [rightContraction_zero]
  | tmul p q =>
    induction e using TensorProduct.induction_on with
    | zero => simp [leftContraction_zero]
    | tmul x y => simp [TensorProduct.smul_tmul]
    | add e₁ e₂ h₁ h₂ => simp [leftContraction_add, LinearMap.lTensor_add, h₁, h₂]
  | add u₁ u₂ h₁ h₂ => simp [rightContraction_add, LinearMap.rTensor_add, h₁, h₂]

/-- The snake relations say that both contractions of `e` are the identity map. -/
theorem snakeRelations_iff (b : M →ₗ[k] M →ₗ[k] k) (e : M ⊗[k] M) :
    SnakeRelations b e ↔
      rightContraction b e = LinearMap.id ∧ leftContraction b e = LinearMap.id := by
  simp [SnakeRelations, LinearMap.ext_iff]

/-- If the left contraction of `e` is the identity, every tensor `u` is recovered from its right
contraction `f` as `(f ⊗ id) e`. -/
theorem rTensor_rightContraction_of_leftContraction_eq_id {b : M →ₗ[k] M →ₗ[k] k}
    {e : M ⊗[k] M} (he : leftContraction b e = LinearMap.id) (u : M ⊗[k] M) :
    (rightContraction b u).rTensor M e = u := by
  rw [rTensor_rightContraction_eq_lTensor_leftContraction, he, LinearMap.lTensor_id,
    LinearMap.id_apply]

/-- If the left contraction of some `e` is the identity, two tensors with the same right
contraction are equal. -/
theorem eq_of_rightContraction_eq {b : M →ₗ[k] M →ₗ[k] k} {e : M ⊗[k] M}
    (he : leftContraction b e = LinearMap.id) {u v : M ⊗[k] M}
    (h : rightContraction b u = rightContraction b v) : u = v := by
  rw [← rTensor_rightContraction_of_leftContraction_eq_id he u,
    ← rTensor_rightContraction_of_leftContraction_eq_id he v, h]

/-- At most one tensor satisfies the snake relations with a given bilinear form. -/
theorem SnakeRelations.unique {b : M →ₗ[k] M →ₗ[k] k} {e e' : M ⊗[k] M}
    (he : SnakeRelations b e) (he' : SnakeRelations b e') : e = e' := by
  rw [snakeRelations_iff] at he he'
  exact eq_of_rightContraction_eq he.2 (he.1.trans he'.1.symm)

/-- The right contraction of `u = ∑ pₗ ⊗ qₗ` is the endomorphism attached by `dualTensorHom` to
`∑ b(qₗ, ·) ⊗ pₗ`. -/
theorem dualTensorHom_rTensor_comm (b : M →ₗ[k] M →ₗ[k] k) (u : M ⊗[k] M) :
    dualTensorHom k M M (b.rTensor M (TensorProduct.comm k M M u)) = rightContraction b u := by
  induction u using TensorProduct.induction_on with
  | zero => simp [rightContraction_zero]
  | tmul p q => ext a; simp
  | add u₁ u₂ h₁ h₂ => simp [rightContraction_add, h₁, h₂]

/-- For a functional `f` and `u = ∑ pₗ ⊗ qₗ`, the form `b` applied to `∑ f(pₗ) • qₗ` and `z` is
`f` applied to the right contraction of `u` at `z`. -/
theorem apply_lid_rTensor (b : M →ₗ[k] M →ₗ[k] k) (f : M →ₗ[k] k) (u : M ⊗[k] M) (z : M) :
    b (TensorProduct.lid k M (f.rTensor M u)) z = f (rightContraction b u z) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [mul_comm]
  | add u₁ u₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, rightContraction_add]

/-- A module carrying a bilinear form and a tensor that satisfy the snake relations is finitely
generated. -/
theorem SnakeRelations.finite {b : M →ₗ[k] M →ₗ[k] k} {e : M ⊗[k] M}
    (he : SnakeRelations b e) : Module.Finite k M := by
  rw [snakeRelations_iff] at he
  exact Module.Finite.of_one_mem_range_dualTensorHom
    ⟨_, (dualTensorHom_rTensor_comm b e).trans he.1⟩

/-- A module carrying a bilinear form and a tensor that satisfy the snake relations is
projective. -/
theorem SnakeRelations.projective {b : M →ₗ[k] M →ₗ[k] k} {e : M ⊗[k] M}
    (he : SnakeRelations b e) : Module.Projective k M := by
  rw [snakeRelations_iff] at he
  exact Module.Projective.of_one_mem_range_dualTensorHom
    ⟨_, (dualTensorHom_rTensor_comm b e).trans he.1⟩

/-- If a bilinear form `b` satisfies the snake relations with `e = ∑ xᵢ ⊗ yᵢ`, then `x ↦ b(x, ·)`
is a bijection of `M` onto its dual, with inverse `f ↦ ∑ f(xᵢ) • yᵢ`. -/
theorem SnakeRelations.bijective {b : M →ₗ[k] M →ₗ[k] k} {e : M ⊗[k] M}
    (he : SnakeRelations b e) : Function.Bijective b := by
  refine ⟨fun a a' h => ?_, fun f => ⟨TensorProduct.lid k M (f.rTensor M e), ?_⟩⟩
  · rw [← he.2 a, ← he.2 a', h]
  · ext z
    rw [apply_lid_rTensor, ((snakeRelations_iff b e).1 he).1, LinearMap.id_apply]

/-- A bilinear form that satisfies the snake relations with some tensor is non-degenerate:
`b(x, y) = 0` for all `y` forces `x = 0`, and `b(x, y) = 0` for all `x` forces `y = 0`. -/
theorem SnakeRelations.nondegenerate {b : M →ₗ[k] M →ₗ[k] k} {e : M ⊗[k] M}
    (he : SnakeRelations b e) : b.Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have h0 : b x = 0 := LinearMap.ext hx
    rw [← he.2 x, h0]
    simp
  · have h0 : b.flip y = 0 := LinearMap.ext fun x => by simpa using hy x
    rw [← he.1 y, h0]
    simp

/-- If `x ↦ b(x, ·)` is injective, the first snake relation implies the second. -/
theorem snakeRelations_of_rightContraction_eq_id {b : M →ₗ[k] M →ₗ[k] k} {e : M ⊗[k] M}
    (hb : Function.Injective b) (he : rightContraction b e = LinearMap.id) :
    SnakeRelations b e := by
  rw [snakeRelations_iff]
  refine ⟨he, LinearMap.ext fun a => hb ?_⟩
  ext z
  rw [leftContraction_apply, apply_lid_rTensor, he, LinearMap.id_apply, LinearMap.id_apply]

/-- On a finitely generated projective module, a bilinear form for which `x ↦ b(x, ·)` is a
bijection onto the dual satisfies the snake relations with some tensor. -/
theorem exists_snakeRelations [Module.Finite k M] [Module.Projective k M]
    {b : M →ₗ[k] M →ₗ[k] k} (hb : Function.Bijective b) :
    ∃ e : M ⊗[k] M, SnakeRelations b e := by
  obtain ⟨t, ht⟩ := (dualTensorHom_bijective (R := k) (M := M) (N := M)).2 LinearMap.id
  obtain ⟨s, hs⟩ := LinearMap.rTensor_surjective M hb.2 t
  refine ⟨(TensorProduct.comm k M M).symm s, snakeRelations_of_rightContraction_eq_id hb.1 ?_⟩
  rw [← dualTensorHom_rTensor_comm, LinearEquiv.apply_symm_apply, hs, ht]

end Module

section Algebra

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- The right contraction against `b(x, y) = ε (x * y)` turns `(a ⊗ 1) * u` into left
multiplication by `a`. -/
theorem rightContraction_tmul_one_mul (ε : A →ₗ[k] k) (a : A) (u : A ⊗[k] A) (z : A) :
    rightContraction ((LinearMap.mul k A).compr₂ ε) ((a ⊗ₜ[k] (1 : A)) * u) z =
      a * rightContraction ((LinearMap.mul k A).compr₂ ε) u z := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add u₁ u₂ h₁ h₂ => simp only [mul_add, rightContraction_add, LinearMap.add_apply, h₁, h₂]

/-- The right contraction against `b(x, y) = ε (x * y)` of `u * (1 ⊗ a)` at `z` is that of `u`
at `a * z`. -/
theorem rightContraction_mul_one_tmul (ε : A →ₗ[k] k) (a : A) (u : A ⊗[k] A) (z : A) :
    rightContraction ((LinearMap.mul k A).compr₂ ε) (u * ((1 : A) ⊗ₜ[k] a)) z =
      rightContraction ((LinearMap.mul k A).compr₂ ε) u (a * z) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mul_assoc]
  | add u₁ u₂ h₁ h₂ => simp only [add_mul, rightContraction_add, LinearMap.add_apply, h₁, h₂]

/-- The right contraction against `b(x, y) = ε (x * y)` turns `u * (a ⊗ 1)` into right
multiplication by `a`. -/
theorem rightContraction_mul_tmul_one (ε : A →ₗ[k] k) (a : A) (u : A ⊗[k] A) (z : A) :
    rightContraction ((LinearMap.mul k A).compr₂ ε) (u * (a ⊗ₜ[k] (1 : A))) z =
      rightContraction ((LinearMap.mul k A).compr₂ ε) u z * a := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add u₁ u₂ h₁ h₂ => simp only [add_mul, rightContraction_add, LinearMap.add_apply, h₁, h₂]

/-- For a trace-like `ε`, the right contraction against `b(x, y) = ε (x * y)` of `(1 ⊗ a) * u`
at `z` is that of `u` at `z * a`. -/
theorem rightContraction_one_tmul_mul (ε : A →ₗ[k] k) (hε : ∀ x y : A, ε (x * y) = ε (y * x))
    (a : A) (u : A ⊗[k] A) (z : A) :
    rightContraction ((LinearMap.mul k A).compr₂ ε) (((1 : A) ⊗ₜ[k] a) * u) z =
      rightContraction ((LinearMap.mul k A).compr₂ ε) u (z * a) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mul_assoc, hε a]
  | add u₁ u₂ h₁ h₂ => simp only [mul_add, rightContraction_add, LinearMap.add_apply, h₁, h₂]

/-- The left contraction against `b(x, y) = ε (x * y)` of `(a ⊗ 1) * u` at `z` is that of `u` at
`z * a`. -/
theorem leftContraction_tmul_one_mul (ε : A →ₗ[k] k) (a : A) (u : A ⊗[k] A) (z : A) :
    leftContraction ((LinearMap.mul k A).compr₂ ε) ((a ⊗ₜ[k] (1 : A)) * u) z =
      leftContraction ((LinearMap.mul k A).compr₂ ε) u (z * a) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mul_assoc]
  | add u₁ u₂ h₁ h₂ => simp only [mul_add, leftContraction_add, LinearMap.add_apply, h₁, h₂]

/-- The left contraction against `b(x, y) = ε (x * y)` turns `u * (1 ⊗ a)` into right
multiplication by `a`. -/
theorem leftContraction_mul_one_tmul (ε : A →ₗ[k] k) (a : A) (u : A ⊗[k] A) (z : A) :
    leftContraction ((LinearMap.mul k A).compr₂ ε) (u * ((1 : A) ⊗ₜ[k] a)) z =
      leftContraction ((LinearMap.mul k A).compr₂ ε) u z * a := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add u₁ u₂ h₁ h₂ => simp only [add_mul, leftContraction_add, LinearMap.add_apply, h₁, h₂]

/-- The right contraction of `u = ∑ xᵢ ⊗ yᵢ` against `b(x, y) = ε (x * y)` at `1` is
`∑ ε(yᵢ) • xᵢ`. -/
theorem rightContraction_one (ε : A →ₗ[k] k) (u : A ⊗[k] A) :
    rightContraction ((LinearMap.mul k A).compr₂ ε) u 1 =
      TensorProduct.rid k A (ε.lTensor A u) := by
  have : ((LinearMap.mul k A).compr₂ ε).flip 1 = ε := by ext y; simp
  rw [rightContraction_apply, this]

/-- The left contraction of `u = ∑ xᵢ ⊗ yᵢ` against `b(x, y) = ε (x * y)` at `1` is
`∑ ε(xᵢ) • yᵢ`. -/
theorem leftContraction_one (ε : A →ₗ[k] k) (u : A ⊗[k] A) :
    leftContraction ((LinearMap.mul k A).compr₂ ε) u 1 =
      TensorProduct.lid k A (ε.rTensor A u) := by
  have : ((LinearMap.mul k A).compr₂ ε) 1 = ε := by ext y; simp
  rw [leftContraction_apply, this]

/-- For `u = ∑ xᵢ ⊗ yᵢ`, the functional `ε` applied to the right contraction of `(1 ⊗ a) * u`
at `z` is `ε (a * (∑ ε(xᵢ) • yᵢ) * z)`. -/
theorem apply_rightContraction_one_tmul_mul (ε : A →ₗ[k] k) (a : A) (u : A ⊗[k] A) (z : A) :
    ε (rightContraction ((LinearMap.mul k A).compr₂ ε) (((1 : A) ⊗ₜ[k] a) * u) z) =
      ε (a * TensorProduct.lid k A (ε.rTensor A u) * z) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mul_assoc, mul_comm]
  | add u₁ u₂ h₁ h₂ =>
    simp only [mul_add, add_mul, rightContraction_add, LinearMap.add_apply, map_add, h₁, h₂]

/-- The copairing of a Frobenius triple `(A, ε, e)` satisfies the snake relations for the form
`b(x, y) = ε (x * y)`. -/
theorem IsFrobeniusTriple.snakeRelations {ε : A →ₗ[k] k} {e : A ⊗[k] A}
    (h : IsFrobeniusTriple ε e) : SnakeRelations ((LinearMap.mul k A).compr₂ ε) e := by
  constructor
  · intro a
    have := rightContraction_mul_one_tmul ε a e 1
    rw [← h.central a, rightContraction_tmul_one_mul, rightContraction_one, h.counit_lTensor,
      mul_one] at this
    exact this.symm
  · intro a
    have := leftContraction_tmul_one_mul ε a e 1
    rw [h.central a, leftContraction_mul_one_tmul, leftContraction_one, h.counit_rTensor,
      one_mul] at this
    exact this.symm

/-- A tensor `e` that satisfies the snake relations with the form `b(x, y) = ε (x * y)` makes
`(A, ε, e)` a Frobenius triple: it is automatically `A`-central. -/
theorem isFrobeniusTriple_of_snakeRelations {ε : A →ₗ[k] k} {e : A ⊗[k] A}
    (h : SnakeRelations ((LinearMap.mul k A).compr₂ ε) e) : IsFrobeniusTriple ε e := by
  have h' := (snakeRelations_iff _ _).1 h
  refine ⟨fun w => eq_of_rightContraction_eq h'.2 (LinearMap.ext fun z => ?_), ?_, ?_⟩
  · rw [rightContraction_tmul_one_mul, rightContraction_mul_one_tmul, h'.1, LinearMap.id_apply,
      LinearMap.id_apply]
  · rw [← leftContraction_one, h'.2, LinearMap.id_apply]
  · rw [← rightContraction_one, h'.1, LinearMap.id_apply]

/-- `(A, ε, e)` is a Frobenius triple exactly when the form `b(x, y) = ε (x * y)` and `e` satisfy
the snake relations. -/
theorem isFrobeniusTriple_iff_snakeRelations {ε : A →ₗ[k] k} {e : A ⊗[k] A} :
    IsFrobeniusTriple ε e ↔ SnakeRelations ((LinearMap.mul k A).compr₂ ε) e :=
  ⟨IsFrobeniusTriple.snakeRelations, isFrobeniusTriple_of_snakeRelations⟩

/-- For a functional `g` and `u = ∑ pₗ ⊗ qₗ`, contracting the first leg of `(y ⊗ 1) * u` with `g`
gives `∑ g(y * pₗ) • qₗ`. -/
theorem lid_rTensor_tmul_one_mul (g : A →ₗ[k] k) (y : A) (u : A ⊗[k] A) :
    TensorProduct.lid k A (g.rTensor A ((y ⊗ₜ[k] (1 : A)) * u)) =
      TensorProduct.lid k A ((g ∘ₗ LinearMap.mulLeft k y).rTensor A u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp
  | add u₁ u₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]

/-- For a functional `g` and `u = ∑ pₗ ⊗ qₗ`, contracting the first leg of `u * (1 ⊗ y)` with `g`
gives `(∑ g(pₗ) • qₗ) * y`. -/
theorem lid_rTensor_mul_one_tmul (g : A →ₗ[k] k) (y : A) (u : A ⊗[k] A) :
    TensorProduct.lid k A (g.rTensor A (u * ((1 : A) ⊗ₜ[k] y))) =
      TensorProduct.lid k A (g.rTensor A u) * y := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp
  | add u₁ u₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]

/-- A bilinear form `b` on `A` with `b(x * y, z) = b(x, y * z)` is the form
`(x, y) ↦ ε (x * y)` of the functional `ε = b(·, 1)`. -/
theorem eq_mul_compr₂_flip_one {b : A →ₗ[k] A →ₗ[k] k}
    (hb : ∀ x y z : A, b (x * y) z = b x (y * z)) :
    b = (LinearMap.mul k A).compr₂ (b.flip 1) := by
  ext x y
  simp [hb]

/-- If an `A`-central element `e` satisfies the snake relations with a form `b`, then
`b(x * y, z) = b(x, y * z)`. -/
theorem SnakeRelations.assoc_of_isCentralElement {b : A →ₗ[k] A →ₗ[k] k} {e : A ⊗[k] A}
    (he : SnakeRelations b e) (hc : IsCentralElement e) (x y z : A) :
    b (x * y) z = b x (y * z) := by
  have h1 : TensorProduct.lid k A ((b x ∘ₗ LinearMap.mulLeft k y).rTensor A e) = x * y := by
    rw [← lid_rTensor_tmul_one_mul, hc y, lid_rTensor_mul_one_tmul, he.2 x]
  have h2 := apply_lid_rTensor b (b x ∘ₗ LinearMap.mulLeft k y) e z
  rw [h1, ((snakeRelations_iff b e).1 he).1] at h2
  simpa using h2

/-- The copairing of a Frobenius triple `(A, ε, e)` is the copairing inverse to the form
`b(x, y) = ε (x * y)`. -/
theorem IsFrobeniusTriple.isInverseCopairing {ε : A →ₗ[k] k} {e : A ⊗[k] A}
    (h : IsFrobeniusTriple ε e) : IsInverseCopairing ((LinearMap.mul k A).compr₂ ε) e where
  nondegenerate := h.snakeRelations.nondegenerate
  assoc x y z := by simp [mul_assoc]
  central := h.central
  snake := h.snakeRelations

/-- The element `e` is the copairing inverse to the form `b(x, y) = ε (x * y)` exactly when
`(A, ε, e)` is a Frobenius triple. -/
theorem isInverseCopairing_iff_isFrobeniusTriple {ε : A →ₗ[k] k} {e : A ⊗[k] A} :
    IsInverseCopairing ((LinearMap.mul k A).compr₂ ε) e ↔ IsFrobeniusTriple ε e :=
  ⟨fun h => isFrobeniusTriple_of_snakeRelations h.snake, IsFrobeniusTriple.isInverseCopairing⟩

/-- A form `b` with an inverse copairing is the form `(x, y) ↦ ε (x * y)` of the functional
`ε = b(·, 1)`. -/
theorem IsInverseCopairing.eq_mul_compr₂ {b : A →ₗ[k] A →ₗ[k] k} {e : A ⊗[k] A}
    (h : IsInverseCopairing b e) : b = (LinearMap.mul k A).compr₂ (b.flip 1) :=
  eq_mul_compr₂_flip_one h.assoc

/-- If `e` is the copairing inverse to `b`, then `(A, ε, e)` is a Frobenius triple for the
functional `ε = b(·, 1)`. -/
theorem IsInverseCopairing.isFrobeniusTriple {b : A →ₗ[k] A →ₗ[k] k} {e : A ⊗[k] A}
    (h : IsInverseCopairing b e) : IsFrobeniusTriple (b.flip 1) e := by
  have hs := h.snake
  rw [h.eq_mul_compr₂] at hs
  exact isFrobeniusTriple_of_snakeRelations hs

/-- The element `e` is the copairing inverse to the form `b` exactly when `b(x, y) = ε (x * y)`
for the functional `ε = b(·, 1)` and `(A, ε, e)` is a Frobenius triple. -/
theorem isInverseCopairing_iff {b : A →ₗ[k] A →ₗ[k] k} {e : A ⊗[k] A} :
    IsInverseCopairing b e ↔
      b = (LinearMap.mul k A).compr₂ (b.flip 1) ∧ IsFrobeniusTriple (b.flip 1) e := by
  refine ⟨fun h => ⟨h.eq_mul_compr₂, h.isFrobeniusTriple⟩, fun ⟨hb, h⟩ => ?_⟩
  rw [hb]
  exact h.isInverseCopairing

/-- Given the snake relations, the law `b(x * y, z) = b(x, y * z)` implies that `e` is the
copairing inverse to `b`: non-degeneracy and centrality follow. -/
theorem isInverseCopairing_of_assoc_of_snakeRelations {b : A →ₗ[k] A →ₗ[k] k} {e : A ⊗[k] A}
    (hb : ∀ x y z : A, b (x * y) z = b x (y * z)) (he : SnakeRelations b e) :
    IsInverseCopairing b e := by
  have hs := he
  rw [eq_mul_compr₂_flip_one hb] at hs
  exact ⟨he.nondegenerate, hb, (isFrobeniusTriple_of_snakeRelations hs).central, he⟩

/-- Given the snake relations, the centrality of `e` implies that `e` is the copairing inverse to
`b`: non-degeneracy and the law `b(x * y, z) = b(x, y * z)` follow. -/
theorem isInverseCopairing_of_isCentralElement_of_snakeRelations {b : A →ₗ[k] A →ₗ[k] k}
    {e : A ⊗[k] A} (hc : IsCentralElement e) (he : SnakeRelations b e) :
    IsInverseCopairing b e :=
  ⟨he.nondegenerate, he.assoc_of_isCentralElement hc, hc, he⟩

/-- A bilinear form on an algebra has at most one inverse copairing. -/
theorem IsInverseCopairing.unique {b : A →ₗ[k] A →ₗ[k] k} {e e' : A ⊗[k] A}
    (h : IsInverseCopairing b e) (h' : IsInverseCopairing b e') : e = e' :=
  h.snake.unique h'.snake

/-- The copairing of a Frobenius triple is determined by its functional. -/
theorem IsFrobeniusTriple.unique {ε : A →ₗ[k] k} {e e' : A ⊗[k] A}
    (h : IsFrobeniusTriple ε e) (h' : IsFrobeniusTriple ε e') : e = e' :=
  h.snakeRelations.unique h'.snakeRelations

/-- In a Frobenius triple `(A, ε, e)`, the functional `ε` is trace-like exactly when the
copairing `e` is bicentral. -/
theorem IsFrobeniusTriple.symmetric_iff_isBicentralElement {ε : A →ₗ[k] k} {e : A ⊗[k] A}
    (h : IsFrobeniusTriple ε e) :
    (∀ x y : A, ε (x * y) = ε (y * x)) ↔ IsBicentralElement e := by
  have h' := (snakeRelations_iff _ _).1 h.snakeRelations
  constructor
  · intro hε w z
    refine eq_of_rightContraction_eq h'.2 (LinearMap.ext fun t => ?_)
    rw [rightContraction_mul_tmul_one, rightContraction_tmul_one_mul,
      rightContraction_mul_one_tmul, rightContraction_one_tmul_mul ε hε, h'.1,
      LinearMap.id_apply, LinearMap.id_apply, mul_assoc]
  · intro hb x y
    have h1 := hb 1 y
    rw [← Algebra.TensorProduct.one_def, one_mul, mul_one] at h1
    have h2 := apply_rightContraction_one_tmul_mul ε y e x
    rw [← h1, rightContraction_mul_tmul_one, h'.1, LinearMap.id_apply, h.counit_rTensor,
      mul_one] at h2
    exact h2

end Algebra

end Frobenius
