import Canon.Khovanov.Frobenius
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# The merge and split maps are forced

A bilinear map on Khovanov's algebra `A = R[ε]` that restricts to a multiple of the identity on
both units and kills `ε ⊗ ε`, as degree reasons dictate, is that multiple of the multiplication. A
map `A → A ⊗ A` that becomes a multiple of the identity after the trace on either factor and whose
image has no `1 ⊗ 1` part is that multiple of the comultiplication. These identify the maps that
adjunctions induce between the kernels of two and of one circle.

## Main results

* `KhovanovB.eq_smul_mul'_of_unit_laws`
* `KhovanovB.eq_smul_comul_of_counit_laws`
-/

open scoped TensorProduct DualNumber

open TensorProduct

namespace KhovanovB

variable {R : Type*} [CommRing R]

/-- An element of `A ⊗ A` is determined by its four coordinates. -/
theorem tensor_eq_sum_coords (t : R[ε] ⊗[R] R[ε]) :
    t = (TensorProduct.lid R R (TensorProduct.map (TrivSqZeroExt.fstHom R R R).toLinearMap
          (TrivSqZeroExt.fstHom R R R).toLinearMap t)) • ((1 : R[ε]) ⊗ₜ[R] (1 : R[ε])) +
      (TensorProduct.lid R R (TensorProduct.map (TrivSqZeroExt.fstHom R R R).toLinearMap
          (counit R) t)) • ((1 : R[ε]) ⊗ₜ[R] ε) +
      (TensorProduct.lid R R (TensorProduct.map (counit R)
          (TrivSqZeroExt.fstHom R R R).toLinearMap t)) • (ε ⊗ₜ[R] (1 : R[ε])) +
      (TensorProduct.lid R R (TensorProduct.map (counit R) (counit R) t)) • (ε ⊗ₜ[R] ε) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, add_smul]
    conv_lhs => rw [ha, hb]
    abel
  | tmul p q =>
    have hp : p = p.fst • (1 : R[ε]) + p.snd • ε := by ext <;> simp
    have hq : q = q.fst • (1 : R[ε]) + q.snd • ε := by ext <;> simp
    conv_lhs => rw [hp, hq]
    simp [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul', smul_smul,
      counit, mul_comm]
    abel

/-- The linear maps from `A` are determined by the values at `1` and at `ε`. -/
theorem linearMap_ext_one_eps {M : Type*} [AddCommMonoid M] [Module R M] {f g : R[ε] →ₗ[R] M}
    (h₁ : f 1 = g 1) (hε : f ε = g ε) : f = g := by
  refine LinearMap.ext fun p => ?_
  have hp : p = p.fst • (1 : R[ε]) + p.snd • ε := by ext <;> simp
  rw [hp, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h₁, hε]

/-- **The merge map is forced.** -/
theorem eq_smul_mul'_of_unit_laws (f : R[ε] ⊗[R] R[ε] →ₗ[R] R[ε]) (a b : R)
    (hl : ∀ v, f (1 ⊗ₜ[R] v) = a • v) (hr : ∀ v, f (v ⊗ₜ[R] 1) = b • v)
    (hεε : f (ε ⊗ₜ[R] ε) = 0) : a = b ∧ f = a • LinearMap.mul' R R[ε] := by
  have hab : a = b := by
    have h := congrArg TrivSqZeroExt.fst ((hl 1).symm.trans (hr 1))
    simpa using h
  refine ⟨hab, TensorProduct.ext (linearMap_ext_one_eps ?_ ?_)⟩
  · exact LinearMap.ext fun v => by simpa using hl v
  · refine linearMap_ext_one_eps ?_ ?_
    · simpa [hab] using hr ε
    · simpa using hεε

/-- **The split map is forced.** -/
theorem eq_smul_comul_of_counit_laws (f : R[ε] →ₗ[R] R[ε] ⊗[R] R[ε]) (a b : R)
    (hl : ∀ v, TensorProduct.lid R R[ε] ((counit R).rTensor R[ε] (f v)) = a • v)
    (hr : ∀ v, TensorProduct.rid R R[ε] ((counit R).lTensor R[ε] (f v)) = b • v)
    (h11 : ∀ v, TensorProduct.lid R R (TensorProduct.map (TrivSqZeroExt.fstHom R R R).toLinearMap
      (TrivSqZeroExt.fstHom R R R).toLinearMap (f v)) = 0) :
    a = b ∧ f = a • comul R := by
  have e₁ : ∀ t, (TensorProduct.lid R R[ε] ((counit R).rTensor R[ε] t)).fst =
      TensorProduct.lid R R (TensorProduct.map (counit R)
        (TrivSqZeroExt.fstHom R R R).toLinearMap t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul x y => simp
  have e₂ : ∀ t, (TensorProduct.lid R R[ε] ((counit R).rTensor R[ε] t)).snd =
      TensorProduct.lid R R (TensorProduct.map (counit R) (counit R) t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul x y => simp [counit]
  have e₃ : ∀ t, (TensorProduct.rid R R[ε] ((counit R).lTensor R[ε] t)).fst =
      TensorProduct.lid R R (TensorProduct.map (TrivSqZeroExt.fstHom R R R).toLinearMap
        (counit R) t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul x y => simp [mul_comm]
  have e₄ : ∀ t, (TensorProduct.rid R R[ε] ((counit R).lTensor R[ε] t)).snd =
      TensorProduct.lid R R (TensorProduct.map (counit R) (counit R) t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul x y => simp [counit, mul_comm]
  have hab : a = b := by
    have h := (e₂ (f ε)).symm.trans ((congrArg TrivSqZeroExt.snd (hl ε)))
    have h' := (e₄ (f ε)).symm.trans ((congrArg TrivSqZeroExt.snd (hr ε)))
    simpa using h.symm.trans h'
  refine ⟨hab, linearMap_ext_one_eps ?_ ?_⟩
  · rw [tensor_eq_sum_coords (f 1), h11, ← e₁, ← e₂, ← e₃, hl, hr, ← hab]
    simp [comul]
  · rw [tensor_eq_sum_coords (f ε), h11, ← e₁, ← e₂, ← e₃, hl, hr, ← hab]
    simp [comul]

end KhovanovB
