/-
Lemmas on the supertrace of an endomorphism of a super vector space.
-/
import Canon.LieSuper.Supertrace
import Canon.Lemmas.LieSuper.ParityOperator
import Canon.LieSuper.SuperMatrix
import Canon.Lemmas.LieSuper.SuperMatrix
import Canon.Lemmas.LieSuper.SmallExamples
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Lemmas on the supertrace

## Main results

* `LieSuper.supertrace_apply`: the supertrace of `f` is the trace of `P ∘ f`.
* `LieSuper.supertrace_eq_trace_of_even`: on a purely even space the supertrace is the
  trace.
* `LieSuper.supertrace_eq_matrix_supertrace`: in a basis of homogeneous vectors the
  supertrace is the supertrace of the matrix.
* `LieSuper.supertrace_mul_comm`: `str (f h) = (-1)^(|f| |h|) str (h f)` for homogeneous
  endomorphisms.
* `LieSuperalgebraB.Witness.rotation_supertrace_bracket_mul_bracket`: the trace form of the
  adjoint representation of the rotation algebra.
* `LieSuperalgebraB.Witness.rotation_supertrace_bracket_pow_four`: on the rotation algebra the
  trace of `(ad x)⁴` is `2 (x · x)²`.
* `LieSuperalgebraB.Witness.twistedSuperLine_supertrace_bracket_mul_bracket`: the supertrace
  form of the adjoint representation of the twisted super line, `str (ad x ad y) = -x₁ y₁`.
-/

namespace LieSuper

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  (part : ZMod 2 → Submodule R L) (hc : IsCompl (part 0) (part 1))

/-- The supertrace of `f` is the trace of the parity operator composed with `f`. -/
theorem supertrace_apply (f : Module.End R L) :
    supertrace part hc f = LinearMap.trace R L (parityOperator part hc * f) :=
  rfl

/-- On a purely even space the parity operator is the identity. -/
theorem parityOperator_eq_one_of_even (h : ∀ x : L, x ∈ part 0) : parityOperator part hc = 1 :=
  LinearMap.ext fun x => parityOperator_apply_of_mem_zero part hc (h x)

/-- On a purely even space the supertrace is the trace. -/
theorem supertrace_eq_trace_of_even (h : ∀ x : L, x ∈ part 0) (f : Module.End R L) :
    supertrace part hc f = LinearMap.trace R L f := by
  rw [supertrace_apply, parityOperator_eq_one_of_even part hc h, one_mul]

/-- On a purely odd space the supertrace is minus the trace. -/
theorem supertrace_eq_neg_trace_of_odd (h : ∀ x : L, x ∈ part 1) (f : Module.End R L) :
    supertrace part hc f = -LinearMap.trace R L f := by
  have hP : parityOperator part hc = -1 :=
    LinearMap.ext fun x => parityOperator_apply_of_mem_one part hc (h x)
  rw [supertrace_apply, hP, neg_one_mul, map_neg]

/-- In a basis of homogeneous vectors, with `b a` of degree `ε a`, the supertrace of an
endomorphism is the supertrace of its matrix: the sum of the diagonal entries at even basis
vectors minus the sum of the diagonal entries at odd basis vectors. -/
theorem supertrace_eq_matrix_supertrace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R L) (ε : ι → ZMod 2) (hb : ∀ a, b a ∈ part (ε a))
    (f : Module.End R L) :
    supertrace part hc f = Matrix.supertrace ε (LinearMap.toMatrix b b f) := by
  have hP : LinearMap.toMatrix b b (parityOperator part hc) =
      Matrix.diagonal fun a => (-1 : R) ^ (ε a).val := by
    ext a c
    rw [LinearMap.toMatrix_apply, parityOperator_apply_of_mem part hc (hb c), map_smul,
      Finsupp.smul_apply, Module.Basis.repr_self, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hac : a = c
    · subst hac
      simp
    · rw [if_neg hac, Finsupp.single_eq_of_ne hac, mul_zero]
  rw [supertrace_apply, LinearMap.trace_eq_matrix_trace R b, LinearMap.toMatrix_mul, hP,
    Matrix.supertrace_apply, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul]

include hc in
/-- Two linear maps that agree on the even and on the odd elements are equal. -/
theorem linearMap_ext_of_parts {M : Type*} [AddCommGroup M] [Module R M] {f h : L →ₗ[R] M}
    (hfh : ∀ (a : ZMod 2) (x : L), x ∈ part a → f x = h x) : f = h := by
  ext x
  rw [← Submodule.projection_add_projection_eq_self hc x, map_add, map_add,
    hfh 0 _ (Submodule.projection_apply_mem _ x), hfh 1 _ (Submodule.projection_apply_mem _ x)]

/-- The parity operator commutes with an endomorphism of degree `i` up to the sign `(-1)^i`. -/
theorem parityOperator_mul_of_degree {i : ZMod 2} {f : Module.End R L}
    (hf : ∀ (a : ZMod 2) (x : L), x ∈ part a → f x ∈ part (a + i)) :
    parityOperator part hc * f = (-1 : R) ^ i.val • (f * parityOperator part hc) := by
  refine linearMap_ext_of_parts part hc fun a x hx => ?_
  have hsign : ∀ a i : ZMod 2, (-1 : R) ^ (a + i).val = (-1) ^ i.val * (-1) ^ a.val := by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    intro a i
    rcases ZMod.two_eq_zero_or_one a with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;> simp [ZMod.val_one, h11]
  rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply,
    parityOperator_apply_of_mem part hc (hf a x hx), parityOperator_apply_of_mem part hc hx,
    map_smul, smul_smul, hsign]

/-- The supertrace of a product with an endomorphism `f` of degree `i` in the other order:
`str (f h) = (-1)^i str (h f)`. -/
theorem supertrace_mul_comm_of_degree {i : ZMod 2} {f : Module.End R L}
    (hf : ∀ (a : ZMod 2) (x : L), x ∈ part a → f x ∈ part (a + i)) (h : Module.End R L) :
    supertrace part hc (f * h) = (-1 : R) ^ i.val * supertrace part hc (h * f) := by
  rw [supertrace_apply, supertrace_apply, ← mul_assoc, parityOperator_mul_of_degree part hc hf,
    smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc, LinearMap.trace_mul_comm, mul_assoc]

/-- The supertrace vanishes on supercommutators: for endomorphisms `f` of degree `i` and `h` of
degree `j`, `str (f h) = (-1)^(i j) str (h f)`. -/
theorem supertrace_mul_comm {i j : ZMod 2} {f h : Module.End R L}
    (hf : ∀ (a : ZMod 2) (x : L), x ∈ part a → f x ∈ part (a + i))
    (hh : ∀ (a : ZMod 2) (x : L), x ∈ part a → h x ∈ part (a + j)) :
    supertrace part hc (f * h) = (-1 : R) ^ (i.val * j.val) * supertrace part hc (h * f) := by
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl
  · rw [supertrace_mul_comm_of_degree part hc hf, ZMod.val_zero, zero_mul]
  · rcases ZMod.two_eq_zero_or_one j with rfl | rfl
    · rw [supertrace_mul_comm_of_degree part hc hh f, ZMod.val_zero, mul_zero, pow_zero,
        one_mul, one_mul]
    · rw [supertrace_mul_comm_of_degree part hc hf, ZMod.val_one, mul_one]

section Field

variable {k : Type*} {V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (part : ZMod 2 → Submodule k V) (hc : IsCompl (part 0) (part 1))

/-- The supertrace of an endomorphism of a finite-dimensional super vector space is the trace of
its block from the even part to the even part minus the trace of its block from the odd part to
the odd part. -/
theorem supertrace_eq_trace_sub_trace (f : Module.End k V) :
    supertrace part hc f =
      LinearMap.trace k (part 0)
          ((part 0).projectionOnto (part 1) hc ∘ₗ f ∘ₗ (part 0).subtype) -
        LinearMap.trace k (part 1)
          ((part 1).projectionOnto (part 0) hc.symm ∘ₗ f ∘ₗ (part 1).subtype) := by
  rw [supertrace_apply, parityOperator, sub_mul, map_sub]
  congr 1
  · exact LinearMap.trace_comp_comm' ((part 0).projectionOnto (part 1) hc ∘ₗ f)
      (part 0).subtype
  · exact LinearMap.trace_comp_comm' ((part 1).projectionOnto (part 0) hc.symm ∘ₗ f)
      (part 1).subtype

/-- The supertrace of the identity is the superdimension `dim V₀ - dim V₁`. -/
theorem supertrace_one :
    supertrace part hc 1 = (Module.finrank k (part 0) : k) - Module.finrank k (part 1) := by
  rw [supertrace_eq_trace_sub_trace]
  have h0 : (part 0).projectionOnto (part 1) hc ∘ₗ (1 : Module.End k V) ∘ₗ
      (part 0).subtype = LinearMap.id := Submodule.projectionOnto_comp_subtype _
  have h1 : (part 1).projectionOnto (part 0) hc.symm ∘ₗ (1 : Module.End k V) ∘ₗ
      (part 1).subtype = LinearMap.id := Submodule.projectionOnto_comp_subtype _
  rw [h0, h1, LinearMap.trace_id, LinearMap.trace_id]

end Field

end LieSuper

namespace LieSuperalgebraB

namespace Witness

/-- On the rotation algebra the trace form of the adjoint representation is minus twice the dot
product: `str (ad x ad y) = -2 x · y`. -/
theorem rotation_supertrace_bracket_mul_bracket (x y : Fin 3 → ℚ) :
    rotation.supertrace (rotation.bracket x * rotation.bracket y) = -2 * (x ⬝ᵥ y) := by
  rw [LieSuper.supertrace_eq_trace_of_even rotation.part rotation.isCompl mem_evenPart_zero,
    LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ (Fin 3)), Matrix.trace_fin_three]
  simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, Module.End.mul_apply,
    rotation_bracket, cross_apply]
  simp [dotProduct, Fin.sum_univ_three]
  ring

/-- On the rotation algebra the cube of `ad x` is `-(x · x) ad x`. -/
theorem rotation_bracket_pow_three (x : Fin 3 → ℚ) :
    rotation.bracket x ^ 3 = -(x ⬝ᵥ x) • rotation.bracket x := by
  refine LinearMap.ext fun v => ?_
  rw [pow_succ, pow_two]
  simp only [Module.End.mul_apply, LinearMap.smul_apply, rotation_bracket, cross_apply]
  ext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_three] <;> ring

/-- On the rotation algebra the trace of the fourth power of `ad x` is `2 (x · x)²`. -/
theorem rotation_supertrace_bracket_pow_four (x : Fin 3 → ℚ) :
    rotation.supertrace (rotation.bracket x ^ 4) = 2 * (x ⬝ᵥ x) ^ 2 := by
  rw [pow_succ, rotation_bracket_pow_three, smul_mul_assoc, map_smul,
    rotation_supertrace_bracket_mul_bracket, smul_eq_mul]
  ring

/-- On the twisted super line the supertrace form of the adjoint representation is minus the
product of the even coordinates: `str (ad x ad y) = -x₁ y₁`. -/
theorem twistedSuperLine_supertrace_bracket_mul_bracket (x y : ℚ × ℚ) :
    twistedSuperLine.supertrace (twistedSuperLine.bracket x * twistedSuperLine.bracket y) =
      -(x.1 * y.1) := by
  rw [LieSuper.supertrace_eq_matrix_supertrace twistedSuperLine.part twistedSuperLine.isCompl
    (Module.Basis.finTwoProd ℚ) ![0, 1]
    (by
      intro a
      fin_cases a
      · exact mem_twistedSuperLine_part_zero.2 (by simp)
      · exact mem_twistedSuperLine_part_one.2 (by simp)),
    Matrix.supertrace_apply, Fin.sum_univ_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd, twistedSuperLine_bracket,
    ZMod.val_one]

/-- On the twisted super line the trace form of the adjoint representation, with the trace in
place of the supertrace, is the product of the even coordinates: `tr (ad x ad y) = x₁ y₁`. -/
theorem twistedSuperLine_trace_bracket_mul_bracket (x y : ℚ × ℚ) :
    LinearMap.trace ℚ (ℚ × ℚ) (twistedSuperLine.bracket x * twistedSuperLine.bracket y) =
      x.1 * y.1 := by
  rw [LinearMap.trace_eq_matrix_trace ℚ (Module.Basis.finTwoProd ℚ), Matrix.trace_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd, twistedSuperLine_bracket]

end Witness

end LieSuperalgebraB
