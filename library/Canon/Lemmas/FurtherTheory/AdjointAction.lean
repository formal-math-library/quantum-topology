/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.LinearAlgebra.Contraction
import Canon.Lemmas.QuantumGroup.HadicGl3Vector
import Canon.QuantumGroup.HadicWeightRepDual
import Canon.QuantumGroup.HadicWeightRepTensor

/-!
# The adjoint action on the endomorphisms of a weight representation

The h-adic quantum group acts on the endomorphisms of a weight representation `W`, which are
`W ⊗ W*`, and the product of endomorphisms is a morphism.

## Main definitions

* `QuantumGroup.HadicWeightRep.adjointOp W g`: the operator of the generator `g`.

## Main statements

* `QuantumGroup.HadicWeightRep.iSup_range_adjointOp`: the endomorphisms are an image of a weight
  representation.
* `QuantumGroup.HadicWeightRep.adjointOp_mul`: products of maps that commute with the generators.
-/

open PowerSeries TensorProduct

noncomputable section

namespace QuantumGroup.HadicWeightRep

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  (W : HadicWeightRep Λ B α)

/-- The **adjoint action** of the generators of the h-adic quantum group on the endomorphisms `a`
of a weight representation: `x` in `𝔥` sends `a` to `x a - a x`, `E i` sends `a` to
`(E i a - a E i) K i⁻¹` and `F i` sends `a` to `F i a - K i⁻¹ a K i F i`. -/
def adjointOp : 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ (Module.End ℂ⟦X⟧ W.M)
  | .inl x => LinearMap.mulLeft ℂ⟦X⟧ (W.H x) - LinearMap.mulRight ℂ⟦X⟧ (W.H x)
  | .inr (.inl i) => LinearMap.mulRight ℂ⟦X⟧ (W.K (-α i)) ∘ₗ
      (LinearMap.mulLeft ℂ⟦X⟧ (W.E i) - LinearMap.mulRight ℂ⟦X⟧ (W.E i))
  | .inr (.inr i) => LinearMap.mulLeft ℂ⟦X⟧ (W.F i) -
      LinearMap.mulLeft ℂ⟦X⟧ (W.K (-α i)) ∘ₗ LinearMap.mulRight ℂ⟦X⟧ (W.K (α i) * W.F i)

theorem adjointOp_H (x : 𝔥) (a : Module.End ℂ⟦X⟧ W.M) :
    adjointOp W (.inl x) a = W.H x * a - a * W.H x :=
  rfl

theorem adjointOp_E (i : ι) (a : Module.End ℂ⟦X⟧ W.M) :
    adjointOp W (.inr (.inl i)) a = (W.E i * a - a * W.E i) * W.K (-α i) :=
  rfl

theorem adjointOp_F (i : ι) (a : Module.End ℂ⟦X⟧ W.M) :
    adjointOp W (.inr (.inr i)) a = W.F i * a - W.K (-α i) * (a * (W.K (α i) * W.F i)) :=
  rfl

theorem K_neg_mul_K (μ : Module.Dual ℂ 𝔥) : W.K (-μ) * W.K μ = 1 := by
  rw [← K_add, neg_add_cancel, K_zero]

theorem K_mul_K_neg (μ : Module.Dual ℂ 𝔥) : W.K μ * W.K (-μ) = 1 := by
  rw [← K_add, add_neg_cancel, K_zero]

/-- The generators send the identity to zero. -/
theorem adjointOp_one (g : 𝔥 ⊕ ι ⊕ ι) : adjointOp W g 1 = 0 := by
  obtain x | i | i := g
  · rw [adjointOp_H, mul_one, one_mul, sub_self]
  · rw [adjointOp_E, mul_one, one_mul, sub_self, zero_mul]
  · rw [adjointOp_F, mul_one, one_mul, ← mul_assoc, K_neg_mul_K, one_mul, sub_self]

variable {W} in
/-- A map to the endomorphisms that commutes with `𝔥` carries `K μ` to the conjugation by `K μ`. -/
theorem adjointOp_K {U : HadicWeightRep Λ B α} {f : U.M →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ W.M}
    (hf : ∀ x, f ∘ₗ U.H x = adjointOp W (.inl x) ∘ₗ f) (μ : Module.Dual ℂ 𝔥) (u : U.M) :
    f (U.K μ u) = W.K μ * f u * W.K (-μ) := by
  suffices h : f ∘ₗ U.K μ =
      LinearMap.mulLeft ℂ⟦X⟧ (W.K μ) ∘ₗ LinearMap.mulRight ℂ⟦X⟧ (W.K (-μ)) ∘ₗ f from
    (LinearMap.congr_fun h u).trans (mul_assoc _ _ _).symm
  refine ext_of_iSup_weightSpace U.iSup_weightSpace fun l u hu => ?_
  refine ext_of_iSup_weightSpace W.iSup_weightSpace fun m v hv => ?_
  have hfu : f u v ∈ weightSpace W.H (l + m) := by
    rw [mem_weightSpace]
    intro x
    have h := LinearMap.congr_fun (LinearMap.congr_fun (hf x) u) v
    rw [LinearMap.comp_apply, mem_weightSpace.1 hu x, map_smul, LinearMap.comp_apply,
      adjointOp_H] at h
    replace h : C (l x) • f u v = W.H x (f u v) - f u (W.H x v) := h
    rw [mem_weightSpace.1 hv x, map_smul, eq_sub_iff_add_eq] at h
    rw [← h, LinearMap.add_apply, map_add, add_smul]
  change f (U.K μ u) v = W.K μ (f u (W.K (-μ) v))
  rw [U.K_apply μ l u hu, W.K_apply (-μ) m v hv, map_smul, map_smul, map_smul,
    W.K_apply μ _ _ hfu, LinearMap.smul_apply, smul_smul, ← Units.val_mul, ← hadicPow_add,
    pairing_add_left, pairing_neg_right]
  congr 3
  ring

/-- The endomorphism `w ↦ φ w • v` of the tensor `v ⊗ φ`. -/
def rankOne : W.M ⊗[ℂ⟦X⟧] Module.Dual ℂ⟦X⟧ W.M →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ W.M :=
  dualTensorHom ℂ⟦X⟧ W.M W.M ∘ₗ (TensorProduct.comm ℂ⟦X⟧ W.M (Module.Dual ℂ⟦X⟧ W.M)).toLinearMap

theorem rankOne_tmul (v w : W.M) (φ : Module.Dual ℂ⟦X⟧ W.M) : rankOne W (v ⊗ₜ φ) w = φ w • v :=
  rfl

theorem range_rankOne : LinearMap.range (rankOne W) = ⊤ := by
  rw [LinearMap.range_eq_top, rankOne]
  exact (dualTensorHomEquiv ℂ⟦X⟧ W.M W.M).surjective.comp (LinearEquiv.surjective _)

/-- The map from `W ⊗ W*` to the endomorphisms commutes with the generators. -/
theorem rankOne_comp (g : 𝔥 ⊕ ι ⊕ ι) :
    rankOne W ∘ₗ Sum.elim (W.tensorObj W.dual).H
      (Sum.elim (W.tensorObj W.dual).E (W.tensorObj W.dual).F) g = adjointOp W g ∘ₗ rankOne W := by
  refine TensorProduct.ext' fun v (φ : Module.Dual ℂ⟦X⟧ W.M) => LinearMap.ext fun w => ?_
  obtain x | i | i := g
  · change φ w • W.H x v + -φ (W.H x w) • v = W.H x (φ w • v) - φ (W.H x w) • v
    rw [map_smul, neg_smul, sub_eq_add_neg]
  · change φ (W.K (-α i) w) • W.E i v + -φ (W.E i (W.K (-α i) w)) • v =
      W.E i (φ (W.K (-α i) w) • v) - φ (W.E i (W.K (-α i) w)) • v
    rw [map_smul, neg_smul, sub_eq_add_neg]
  · change φ w • W.F i v + -φ (W.K (α i) (W.F i w)) • W.K (-α i) v =
      W.F i (φ w • v) - W.K (-α i) (φ (W.K (α i) (W.F i w)) • v)
    rw [map_smul, map_smul, neg_smul, sub_eq_add_neg]

/-- The endomorphisms are spanned by the images of maps that commute with the generators. -/
theorem iSup_range_adjointOp :
    ⨆ (U : HadicWeightRep Λ B α) (f : U.M →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ W.M)
      (_ : ∀ g, f ∘ₗ Sum.elim U.H (Sum.elim U.E U.F) g = adjointOp W g ∘ₗ f),
      LinearMap.range f = ⊤ :=
  eq_top_iff.2 ((range_rankOne W).ge.trans (le_iSup_of_le (W.tensorObj W.dual)
    (le_iSup₂_of_le (rankOne W) (rankOne_comp W) le_rfl)))

/-- The operator of `E i` has weight `α i`. -/
theorem adjointOp_lie_H_E (x : 𝔥) (i : ι) (a : Module.End ℂ⟦X⟧ W.M) :
    adjointOp W (.inl x) (adjointOp W (.inr (.inl i)) a) -
      adjointOp W (.inr (.inl i)) (adjointOp W (.inl x) a) =
      C (α i x) • adjointOp W (.inr (.inl i)) a := by
  obtain ⟨t, rfl⟩ := LinearMap.range_eq_top.1 (range_rankOne W) a
  have h := fun g t => (LinearMap.congr_fun (rankOne_comp W g) t).symm
  have hH : ∀ t, adjointOp W (.inl x) (rankOne W t) = rankOne W ((W.tensorObj W.dual).H x t) :=
    h (.inl x)
  have hE : ∀ t, adjointOp W (.inr (.inl i)) (rankOne W t) =
      rankOne W ((W.tensorObj W.dual).E i t) := h (.inr (.inl i))
  refine (congrArg₂ (· - ·) ((congrArg _ (hE t)).trans (hH _))
    ((congrArg _ (hH t)).trans (hE _))).trans ((map_sub (rankOne W) _ _).symm.trans ?_)
  exact (congrArg (rankOne W) (LinearMap.congr_fun ((W.tensorObj W.dual).lie_H_E x i) t)).trans
    ((map_smul (rankOne W) _ _).trans (congrArg _ (hE t).symm))

variable {W} in
/-- **The product is a morphism**: if `f` and `f'` commute with the generators, then so does
`u ⊗ u' ↦ f u * f' u'`. -/
theorem adjointOp_mul (U U' : HadicWeightRep Λ B α) (f : U.M →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ W.M)
    (f' : U'.M →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ W.M)
    (hf : ∀ g, f ∘ₗ Sum.elim U.H (Sum.elim U.E U.F) g = adjointOp W g ∘ₗ f)
    (hf' : ∀ g, f' ∘ₗ Sum.elim U'.H (Sum.elim U'.E U'.F) g = adjointOp W g ∘ₗ f')
    (g : 𝔥 ⊕ ι ⊕ ι) :
    (LinearMap.mul' ℂ⟦X⟧ (Module.End ℂ⟦X⟧ W.M) ∘ₗ TensorProduct.map f f') ∘ₗ
        Sum.elim (U.tensorObj U').H (Sum.elim (U.tensorObj U').E (U.tensorObj U').F) g =
      adjointOp W g ∘ₗ (LinearMap.mul' ℂ⟦X⟧ (Module.End ℂ⟦X⟧ W.M) ∘ₗ TensorProduct.map f f') := by
  have hK := adjointOp_K fun x => hf (.inl x)
  have hK' := adjointOp_K fun x => hf' (.inl x)
  refine TensorProduct.ext' fun u u' => ?_
  have h := LinearMap.congr_fun (hf g) u
  have h' := LinearMap.congr_fun (hf' g) u'
  obtain x | i | i := g
  · change f (U.H x u) = _ at h
    change f' (U'.H x u') = _ at h'
    change f (U.H x u) * f' u' + f u * f' (U'.H x u') = adjointOp W (.inl x) (f u * f' u')
    rw [h, h', LinearMap.comp_apply, LinearMap.comp_apply, adjointOp_H, adjointOp_H, adjointOp_H]
    noncomm_ring
  · change f (U.E i u) = _ at h
    change f' (U'.E i u') = _ at h'
    change f (U.E i u) * f' (U'.K (α i) u') + f u * f' (U'.E i u') =
      adjointOp W (.inr (.inl i)) (f u * f' u')
    rw [h, h', hK', LinearMap.comp_apply, LinearMap.comp_apply, adjointOp_E, adjointOp_E,
      adjointOp_E, mul_assoc (W.K (α i)), ← mul_assoc, mul_assoc _ (W.K (-α i)), K_neg_mul_K,
      mul_one]
    noncomm_ring
  · change f (U.F i u) = _ at h
    change f' (U'.F i u') = _ at h'
    change f (U.F i u) * f' u' + f (U.K (-α i) u) * f' (U'.F i u') =
      adjointOp W (.inr (.inr i)) (f u * f' u')
    rw [h, h', hK, neg_neg, LinearMap.comp_apply, LinearMap.comp_apply, adjointOp_F, adjointOp_F,
      adjointOp_F, mul_sub, ← mul_assoc (W.K (-α i) * f u * W.K (α i)) (W.K (-α i)),
      mul_assoc (W.K (-α i) * f u) (W.K (α i)) (W.K (-α i)), K_mul_K_neg, mul_one]
    noncomm_ring

/-! ### The vector representation of `GL₃` -/

/-- In the vector representation of `GL₃`, the operator of `E_0` sends the matrix unit `e_(12)` to
`e_(02)`. -/
theorem adjointOp_gl3Vector_E_E (v : Fin 3 → ℂ⟦X⟧) :
    adjointOp gl3Vector (.inr (.inl 0)) (gl3E 1) v = ![v 2, 0, 0] := by
  change gl3E 0 (gl3E 1 (gl3K (-gl3Root 0) v)) - gl3E 1 (gl3E 0 (gl3K (-gl3Root 0) v)) = _
  funext a
  fin_cases a <;> simp [gl3E_apply, gl3K_apply, gl3Root_single, hadicPow_zero]

/-- In the vector representation of `GL₃`, the operator of `E_0` sends the matrix unit `e_(10)` to
`diag (q⁻¹, -q, 0)`. -/
theorem adjointOp_gl3Vector_E_F (v : Fin 3 → ℂ⟦X⟧) :
    adjointOp gl3Vector (.inr (.inl 0)) (gl3F 0) v =
      ![(hadicPow (-1) : ℂ⟦X⟧) * v 0, -((hadicPow 1 : ℂ⟦X⟧) * v 1), 0] := by
  change gl3E 0 (gl3F 0 (gl3K (-gl3Root 0) v)) - gl3F 0 (gl3E 0 (gl3K (-gl3Root 0) v)) = _
  funext a
  fin_cases a <;> simp [gl3E_apply, gl3F_apply, gl3K_apply, gl3Root_single]

theorem adjointOp_gl3Vector_ne_zero : adjointOp gl3Vector (.inr (.inl 0)) (gl3E 1) ≠ 0 := by
  intro h
  have h := (adjointOp_gl3Vector_E_E (Pi.single 2 1)).symm.trans (LinearMap.congr_fun h _)
  exact one_ne_zero (α := ℂ⟦X⟧) (congrFun h 0)

/-- The operators of `diag (1, 0, 0)` and `E_0` on the endomorphisms of the vector representation do
not commute. -/
theorem not_commute_adjointOp_gl3Vector :
    ¬ Commute (adjointOp gl3Vector (.inl (Pi.single 0 1)))
      (adjointOp gl3Vector (.inr (.inl 0))) := fun hc => by
  have h := (sub_eq_zero.2 (LinearMap.congr_fun hc.eq (gl3E 1))).symm.trans
    (adjointOp_lie_H_E gl3Vector (Pi.single 0 1) 0 (gl3E 1))
  rw [gl3Root_apply, Fin.castSucc_zero, Pi.single_eq_same, Pi.single_eq_of_ne (by decide), sub_zero,
    map_one, one_smul] at h
  exact adjointOp_gl3Vector_ne_zero h.symm

/-- The rule for the opposite product fails for the square of the matrix unit `e_(10)`. -/
theorem adjointOp_gl3Vector_opposite_ne :
    gl3Vector.K (gl3Root 0) * gl3Vector.F 0 * gl3Vector.K (-gl3Root 0) *
        adjointOp gl3Vector (.inr (.inl 0)) (gl3Vector.F 0) +
      adjointOp gl3Vector (.inr (.inl 0)) (gl3Vector.F 0) * gl3Vector.F 0 ≠
      adjointOp gl3Vector (.inr (.inl 0)) (gl3Vector.F 0 * gl3Vector.F 0) := by
  intro h
  rw [show gl3Vector.F 0 * gl3Vector.F 0 = 0 from gl3F_mul_self 0, map_zero] at h
  have h := congrFun (LinearMap.congr_fun h (Pi.single 0 1 : Fin 3 → ℂ⟦X⟧)) 1
  replace h : gl3K (gl3Root 0) (gl3F 0 (gl3K (-gl3Root 0)
      (adjointOp gl3Vector (.inr (.inl 0)) (gl3F 0) (Pi.single 0 1 : Fin 3 → ℂ⟦X⟧)))) 1 +
      (adjointOp gl3Vector (.inr (.inl 0)) (gl3F 0) (gl3F 0 (Pi.single 0 1)) :
        Fin 3 → ℂ⟦X⟧) 1 = 0 := h
  rw [adjointOp_gl3Vector_E_F, adjointOp_gl3Vector_E_F] at h
  simp [gl3K_apply, gl3F_apply, gl3Root_single] at h
  have h : ((hadicPow (-1 + (-1 + -1)) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) = (hadicPow 1 : ℂ⟦X⟧) := by
    rw [hadicPow_add, hadicPow_add, Units.val_mul, Units.val_mul]
    exact add_neg_eq_zero.1 h
  have h := congrArg (coeff 1) h
  change coeff 1 (rescale (-1 + (-1 + -1)) (exp ℂ)) = coeff 1 (rescale 1 (exp ℂ)) at h
  norm_num [coeff_rescale, coeff_exp] at h

end QuantumGroup.HadicWeightRep
