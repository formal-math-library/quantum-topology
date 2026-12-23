import Canon.Algebra.Lie.Bialgebra.QuasiPoisson

/-!
# Classical twists: symmetry of the two tensors and the abelian case

Let `c` be a nondegenerate invariant symmetric element of `L ⊗ L` for a Lie algebra `L` and `t` a
classical twist for it.

* `LieAlgebra.IsClassicalTwist.comm_eq`, `LieAlgebra.IsClassicalTwist.comm_eq_neg`: the tensor `c`
  is symmetric and the twist `t` is antisymmetric.
* `LieAlgebra.IsClassicalTwist.bijective`: the contraction `ξ ↦ (ξ ⊗ id)(c)` is bijective.
* `LieAlgebra.isClassicalTwist_of_lie_eq_zero`: when all brackets of `L` vanish, every
  antisymmetric tensor is a classical twist for every nondegenerate symmetric `c`.
* `LieAlgebra.isClassicalYangBaxter_of_lie_eq_zero`: when all brackets of `L` vanish, every
  tensor solves the classical Yang–Baxter equation.
* `LieAlgebra.classicalYangBaxterMap`, `LieAlgebra.cartanTrivectorMap`: the linear maps on
  `(L ⊗ L) ⊗ (L ⊗ L)` whose values at `r ⊗ r` and `c ⊗ c` are the classical Yang–Baxter
  expression of `r` and the trivector `[c₁₂, c₁₃]`, with their values on pure tensors.
-/

open scoped TensorProduct

namespace LieAlgebra

variable {R : Type*} {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The symmetric tensor of a classical twist is fixed by the exchange of the two legs. -/
theorem IsClassicalTwist.comm_eq {c t : L ⊗[R] L} (h : IsClassicalTwist R c t) :
    TensorProduct.comm R L L c = c :=
  h.1.1

/-- A classical twist changes sign under the exchange of the two legs. -/
theorem IsClassicalTwist.comm_eq_neg {c t : L ⊗[R] L} (h : IsClassicalTwist R c t) :
    TensorProduct.comm R L L t = -t := by
  have ht := h.2.1
  clear h
  induction ht using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨a, b, rfl⟩ := hs
    simp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, neg_add]
  | smul a x _ hx => rw [map_smul, hx, smul_neg]

/-- The symmetric tensor of a classical twist is nondegenerate: contracting its first leg with
a linear form is a bijection from the dual of `L` to `L`. -/
theorem IsClassicalTwist.bijective {c t : L ⊗[R] L} (h : IsClassicalTwist R c t) :
    Function.Bijective fun ξ : Module.Dual R L => TensorProduct.lid R L (ξ.rTensor L c) :=
  h.1.2.2

/-- When all brackets of `L` vanish, every tensor of `L ⊗ L` is invariant. -/
theorem lie_tensor_eq_zero_of_lie_eq_zero (h0 : ∀ x y : L, ⁅x, y⁆ = 0) (x : L) (c : L ⊗[R] L) :
    ⁅x, c⁆ = 0 := by
  induction c using TensorProduct.induction_on with
  | zero => exact lie_zero x
  | tmul a b => rw [TensorProduct.LieModule.lie_tmul_right, h0, h0, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero]
  | add c c' hc hc' => rw [lie_add, hc, hc', add_zero]

/-- When all brackets of `L` vanish, every antisymmetric tensor is a classical twist for every
nondegenerate symmetric tensor: both sides of the twist equation are zero. -/
theorem isClassicalTwist_of_lie_eq_zero (h0 : ∀ x y : L, ⁅x, y⁆ = 0) {c t : L ⊗[R] L}
    (hc : TensorProduct.comm R L L c = c)
    (hb : Function.Bijective fun ξ : Module.Dual R L => TensorProduct.lid R L (ξ.rTensor L c))
    (ht : t ∈ Submodule.span R {s : L ⊗[R] L | ∃ a b : L, s = a ⊗ₜ[R] b - b ⊗ₜ[R] a}) :
    IsClassicalTwist R c t := by
  have hμ : (LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L) = 0 := by
    refine TensorProduct.ext' fun a b => ?_
    rw [LieModuleHom.coe_toLinearMap, LieModule.toModuleHom_apply, h0, LinearMap.zero_apply]
  refine ⟨⟨hc, fun x => lie_tensor_eq_zero_of_lie_eq_zero h0 x c, hb⟩, ht, ?_⟩
  simp only [classicalYangBaxter, cartanTrivector, hμ, LinearMap.rTensor_zero,
    LinearMap.lTensor_zero, LinearMap.zero_comp, LinearMap.comp_zero, add_zero,
    LinearMap.zero_apply, neg_zero]

/-- When all brackets of `L` vanish, every tensor solves the classical Yang–Baxter equation. -/
theorem isClassicalYangBaxter_of_lie_eq_zero (h0 : ∀ x y : L, ⁅x, y⁆ = 0) (r : L ⊗[R] L) :
    IsClassicalYangBaxter R r := by
  have hμ : (LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L) = 0 := by
    refine TensorProduct.ext' fun a b => ?_
    rw [LieModuleHom.coe_toLinearMap, LieModule.toModuleHom_apply, h0, LinearMap.zero_apply]
  simp only [IsClassicalYangBaxter, classicalYangBaxter, hμ, LinearMap.rTensor_zero,
    LinearMap.lTensor_zero, LinearMap.zero_comp, LinearMap.comp_zero, add_zero,
    LinearMap.zero_apply]

variable (R L) in
/-- The linear map `(a ⊗ b) ⊗ (e ⊗ f) ↦ ⁅a, e⁆ ⊗ b ⊗ f + a ⊗ ⁅b, e⁆ ⊗ f + a ⊗ e ⊗ ⁅b, f⁆`, whose
value at `r ⊗ r` is the classical Yang–Baxter expression of `r`. -/
def classicalYangBaxterMap : (L ⊗[R] L) ⊗[R] (L ⊗[R] L) →ₗ[R] L ⊗[R] (L ⊗[R] L) :=
  (LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L).rTensor (L ⊗[R] L) ∘ₗ
      (TensorProduct.tensorTensorTensorComm R L L L L).toLinearMap +
    ((LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L).rTensor L).lTensor L ∘ₗ
      (TensorProduct.assoc R L L L).symm.toLinearMap.lTensor L ∘ₗ
        (TensorProduct.assoc R L L (L ⊗[R] L)).toLinearMap +
    (TensorProduct.assoc R L L L).toLinearMap ∘ₗ
      (LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L).lTensor (L ⊗[R] L) ∘ₗ
        (TensorProduct.tensorTensorTensorComm R L L L L).toLinearMap

/-- The classical Yang–Baxter expression of `r` is the value of `classicalYangBaxterMap` at
`r ⊗ r`. -/
theorem classicalYangBaxter_eq_map (r : L ⊗[R] L) :
    classicalYangBaxter R r = classicalYangBaxterMap R L (r ⊗ₜ[R] r) :=
  rfl

/-- The value of `classicalYangBaxterMap` on a pure tensor. -/
theorem classicalYangBaxterMap_tmul (a b e f : L) :
    classicalYangBaxterMap R L ((a ⊗ₜ[R] b) ⊗ₜ[R] (e ⊗ₜ[R] f)) =
      ⁅a, e⁆ ⊗ₜ[R] (b ⊗ₜ[R] f) + a ⊗ₜ[R] (⁅b, e⁆ ⊗ₜ[R] f) + a ⊗ₜ[R] (e ⊗ₜ[R] ⁅b, f⁆) := by
  simp [classicalYangBaxterMap]

variable (R L) in
/-- The linear map `(a ⊗ b) ⊗ (e ⊗ f) ↦ ⁅a, e⁆ ⊗ b ⊗ f`, whose value at `c ⊗ c` is the trivector
`[c₁₂, c₁₃]`. -/
def cartanTrivectorMap : (L ⊗[R] L) ⊗[R] (L ⊗[R] L) →ₗ[R] L ⊗[R] (L ⊗[R] L) :=
  (LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L).rTensor (L ⊗[R] L) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R L L L L).toLinearMap

/-- The trivector `[c₁₂, c₁₃]` of `c` is the value of `cartanTrivectorMap` at `c ⊗ c`. -/
theorem cartanTrivector_eq_map (c : L ⊗[R] L) :
    cartanTrivector R c = cartanTrivectorMap R L (c ⊗ₜ[R] c) :=
  rfl

/-- The value of `cartanTrivectorMap` on a pure tensor. -/
theorem cartanTrivectorMap_tmul (a b e f : L) :
    cartanTrivectorMap R L ((a ⊗ₜ[R] b) ⊗ₜ[R] (e ⊗ₜ[R] f)) = ⁅a, e⁆ ⊗ₜ[R] (b ⊗ₜ[R] f) := by
  simp [cartanTrivectorMap]

end LieAlgebra
