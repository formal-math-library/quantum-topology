/-
The fundamental theorem of Hopf modules, for a module with an action and a coaction of a Hopf
algebra given as explicit maps.
-/
import Canon.Lemmas.Hopf.Antipode
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The fundamental theorem of Hopf modules

Let `H` be a Hopf algebra over a commutative semiring `k` and `M` a `k`-module with

* an action of `H`, given as an algebra homomorphism `a : H →ₐ[k] Module.End k M`;
* a left coaction `ρ : M →ₗ[k] H ⊗[k] M`, written `ρ m = ∑ m₋₁ ⊗ m₀`, which is coassociative
  and counital;
* the compatibility `ρ (h • m) = Δ h • ρ m`, where `H` acts on `H ⊗ M` through its coproduct.

Then `M` is a (left-left) Hopf module, and the theorem says that it is free over its
coinvariants `{m | ρ m = 1 ⊗ m}`: the map `h ⊗ n ↦ h • n` from `H ⊗ (coinvariants)` to `M` is
bijective (`Hopf.coinvLift_bijective`, `Hopf.coinvEquiv`).

The proof uses that the linear maps `M → N` form a module over the convolution algebra of linear
maps `H → End N`, by `(g ⋆ ψ) m = ∑ g m₋₁ (ψ m₀)` (`Hopf.coactConv`).
-/

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace Hopf

variable {k H M N N' : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
  [AddCommMonoid M] [Module k M] [AddCommMonoid N] [Module k N] [AddCommMonoid N'] [Module k N']

/-- For a coaction `ρ m = ∑ m₋₁ ⊗ m₀` of `H` on `M`, a linear map `g : H → End N` and a linear map
`ψ : M → N`, the linear map `m ↦ ∑ g m₋₁ (ψ m₀)`. -/
def coactConv (ρ : M →ₗ[k] H ⊗[k] M) (g : H →ₗ[k] Module.End k N) (ψ : M →ₗ[k] N) : M →ₗ[k] N :=
  TensorProduct.lift g ∘ₗ ψ.lTensor H ∘ₗ ρ

/-- The value of `coactConv` in terms of the coaction. -/
theorem coactConv_apply (ρ : M →ₗ[k] H ⊗[k] M) (g : H →ₗ[k] Module.End k N) (ψ : M →ₗ[k] N)
    (m : M) : coactConv ρ g ψ m = TensorProduct.lift g (ψ.lTensor H (ρ m)) := rfl

/-- `coactConv` turns the convolution product into composition, when the coaction is
coassociative. -/
theorem coactConv_mul (ρ : M →ₗ[k] H ⊗[k] M)
    (hcoassoc : ∀ m, TensorProduct.assoc k H H M (comul.rTensor M (ρ m)) = ρ.lTensor H (ρ m))
    (g g' : H →ₗ[k] Module.End k N) (ψ : M →ₗ[k] N) :
    coactConv ρ (toConv g * toConv g').ofConv ψ = coactConv ρ g (coactConv ρ g' ψ) := by
  have key : ∀ u : H ⊗[k] M, TensorProduct.lift (toConv g * toConv g').ofConv (ψ.lTensor H u) =
      TensorProduct.lift g ((TensorProduct.lift g' ∘ₗ ψ.lTensor H).lTensor H
        (TensorProduct.assoc k H H M (comul.rTensor M u))) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul h m =>
      rw [LinearMap.lTensor_tmul, TensorProduct.lift.tmul, (ℛ k h).convMul_apply,
        LinearMap.rTensor_tmul, ← (ℛ k h).eq]
      simp [TensorProduct.sum_tmul, map_sum, LinearMap.sum_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  ext m
  rw [coactConv_apply, key, hcoassoc, coactConv_apply]
  congr 1
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  rfl

/-- `coactConv` at the convolution unit is the identity, when the coaction is counital. -/
theorem coactConv_one (ρ : M →ₗ[k] H ⊗[k] M)
    (hcounit : ∀ m, TensorProduct.lid k M (counit.rTensor M (ρ m)) = m) (ψ : M →ₗ[k] N) :
    coactConv ρ (1 : WithConv (H →ₗ[k] Module.End k N)).ofConv ψ = ψ := by
  have key : ∀ u : H ⊗[k] M,
      TensorProduct.lift (1 : WithConv (H →ₗ[k] Module.End k N)).ofConv (ψ.lTensor H u) =
        ψ (TensorProduct.lid k M (counit.rTensor M u)) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul h m => simp [LinearMap.convOne_def]
    | add x y hx hy => simp only [map_add, hx, hy]
  ext m
  rw [coactConv_apply, key, hcounit]

/-- A linear map that intertwines `g` and `g'` can be moved inside `coactConv`. -/
theorem comp_coactConv (ρ : M →ₗ[k] H ⊗[k] M) (T : N →ₗ[k] N') (g : H →ₗ[k] Module.End k N)
    (g' : H →ₗ[k] Module.End k N') (hT : ∀ h, T ∘ₗ g h = g' h ∘ₗ T) (ψ : M →ₗ[k] N) :
    T ∘ₗ coactConv ρ g ψ = coactConv ρ g' (T ∘ₗ ψ) := by
  have key : ∀ u : H ⊗[k] M, T (TensorProduct.lift g (ψ.lTensor H u)) =
      TensorProduct.lift g' ((T ∘ₗ ψ).lTensor H u) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul h m => simpa using LinearMap.congr_fun (hT h) (ψ m)
    | add x y hx hy => simp only [map_add, hx, hy]
  ext m
  simp only [LinearMap.comp_apply, coactConv_apply, key]

/-! ### The action on `H ⊗ M` and the coinvariants -/

/-- The action of `H` on the left factor of `H ⊗ M`, by left multiplication. -/
def leftAct (k H M : Type*) [CommSemiring k] [Semiring H] [Algebra k H] [AddCommMonoid M]
    [Module k M] : H →ₐ[k] Module.End k (H ⊗[k] M) :=
  (Module.End.rTensorAlgHom k H M).comp (Algebra.lmul k H)

/-- The action of `H` on the right factor of `H ⊗ M`, through an action `a` of `H` on `M`. -/
def rightAct (a : H →ₐ[k] Module.End k M) : H →ₐ[k] Module.End k (H ⊗[k] M) :=
  (Module.End.lTensorAlgHom k M H).comp a

omit [HopfAlgebra k H] in
/-- `leftAct` multiplies the left factor. -/
@[simp]
theorem leftAct_tmul [Algebra k H] (h c : H) (m : M) :
    leftAct k H M h (c ⊗ₜ[k] m) = (h * c) ⊗ₜ[k] m := rfl

/-- `rightAct` acts on the right factor. -/
@[simp]
theorem rightAct_tmul (a : H →ₐ[k] Module.End k M) (h c : H) (m : M) :
    rightAct a h (c ⊗ₜ[k] m) = c ⊗ₜ[k] a h m := rfl

/-- The two actions on `H ⊗ M` commute. -/
theorem commute_leftAct_rightAct (a : H →ₐ[k] Module.End k M) (x y : H) :
    Commute (leftAct k H M x) (rightAct a y) := by
  refine LinearMap.ext fun u => ?_
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul c m => simp [Module.End.mul_apply]
  | add u v hu hv => simp only [map_add, hu, hv]

/-- The action of `H` on `H ⊗ M` through the coproduct: `h • (c ⊗ m) = ∑ h₁ c ⊗ h₂ • m`, for an
action `a` of `H` on `M`. -/
def tensorAct (a : H →ₐ[k] Module.End k M) : H →ₐ[k] Module.End k (H ⊗[k] M) :=
  (Algebra.TensorProduct.lift (leftAct k H M) (rightAct a) (commute_leftAct_rightAct a)).comp
    (Bialgebra.comulAlgHom k H)

/-- `tensorAct` is the convolution product of the two one-sided actions. -/
theorem toConv_tensorAct (a : H →ₐ[k] Module.End k M) :
    toConv (tensorAct a).toLinearMap =
      toConv (leftAct k H M).toLinearMap * toConv (rightAct a).toLinearMap := by
  ext h : 2
  rw [(ℛ k h).convMul_apply]
  simp [tensorAct, ← (ℛ k h).eq]

/-- The value of `tensorAct` on a pure tensor, for a chosen expression `Δ h = ∑ lᵢ ⊗ rᵢ`. -/
theorem tensorAct_tmul (a : H →ₐ[k] Module.End k M) {ι : Type*} {h : H} (s : Finset ι)
    (l r : ι → H) (hh : comul h = ∑ i ∈ s, l i ⊗ₜ[k] r i) (c : H) (m : M) :
    tensorAct a h (c ⊗ₜ[k] m) = ∑ i ∈ s, (l i * c) ⊗ₜ[k] a (r i) m := by
  simp [tensorAct, hh, LinearMap.sum_apply, Module.End.mul_apply]

/-- The value of `tensorAct` on a pure tensor, for the expression of `Δ h` chosen by Mathlib. -/
theorem tensorAct_tmul' (a : H →ₐ[k] Module.End k M) (h c : H) (m : M) :
    tensorAct a h (c ⊗ₜ[k] m) =
      ∑ i ∈ (ℛ k h).index, ((ℛ k h).left i * c) ⊗ₜ[k] a ((ℛ k h).right i) m :=
  tensorAct_tmul a _ _ _ (ℛ k h).eq.symm c m

/-- `tensorAct` composed with the antipode is the convolution product of the two one-sided
actions composed with the antipode, in the opposite order. -/
theorem toConv_tensorAct_comp_antipode (a : H →ₐ[k] Module.End k M) :
    toConv ((tensorAct a).toLinearMap ∘ₗ antipode k) =
      toConv ((rightAct a).toLinearMap ∘ₗ antipode k) *
        toConv ((leftAct k H M).toLinearMap ∘ₗ antipode k) := by
  refine (left_inv_eq_right_inv ?_ (toConv_mul_comp_antipode (tensorAct a))).symm
  rw [toConv_tensorAct, mul_assoc,
    ← mul_assoc (toConv ((leftAct k H M).toLinearMap ∘ₗ antipode k)),
    toConv_comp_antipode_mul, one_mul, toConv_comp_antipode_mul]

/-- The coinvariants of a coaction `ρ` of `H` on `M`: the `m` with `ρ m = 1 ⊗ m`. -/
def coinvariants (ρ : M →ₗ[k] H ⊗[k] M) : Submodule k M :=
  LinearMap.eqLocus ρ (TensorProduct.mk k H M 1)

/-- Membership in the coinvariants. -/
theorem mem_coinvariants {ρ : M →ₗ[k] H ⊗[k] M} {m : M} :
    m ∈ coinvariants ρ ↔ ρ m = 1 ⊗ₜ[k] m := Iff.rfl

/-- The projection `m ↦ ∑ S m₋₁ • m₀` of a Hopf module onto its coinvariants, as an endomorphism
of `M`. -/
def coinvProj (a : H →ₐ[k] Module.End k M) (ρ : M →ₗ[k] H ⊗[k] M) : M →ₗ[k] M :=
  coactConv ρ (a.toLinearMap ∘ₗ antipode k) LinearMap.id

section Fundamental

variable (a : H →ₐ[k] Module.End k M) (ρ : M →ₗ[k] H ⊗[k] M)

/-- In a Hopf module, `∑ m₋₁ • P m₀ = m` for the projection `P` onto the coinvariants. -/
theorem coactConv_coinvProj
    (hcoassoc : ∀ m, TensorProduct.assoc k H H M (comul.rTensor M (ρ m)) = ρ.lTensor H (ρ m))
    (hcounit : ∀ m, TensorProduct.lid k M (counit.rTensor M (ρ m)) = m) :
    coactConv ρ a.toLinearMap (coinvProj a ρ) = LinearMap.id := by
  rw [coinvProj, ← coactConv_mul ρ hcoassoc, toConv_mul_comp_antipode, coactConv_one ρ hcounit]

/-- In a Hopf module, the coaction of `P m` is `1 ⊗ P m`. -/
theorem coact_coinvProj
    (hcoassoc : ∀ m, TensorProduct.assoc k H H M (comul.rTensor M (ρ m)) = ρ.lTensor H (ρ m))
    (hcounit : ∀ m, TensorProduct.lid k M (counit.rTensor M (ρ m)) = m)
    (hcompat : ∀ h m, ρ (a h m) = tensorAct a h (ρ m)) :
    ρ ∘ₗ coinvProj a ρ = TensorProduct.mk k H M 1 ∘ₗ coinvProj a ρ := by
  have h1 : ρ ∘ₗ coinvProj a ρ =
      coactConv ρ ((tensorAct a).toLinearMap ∘ₗ antipode k) (ρ ∘ₗ LinearMap.id) :=
    comp_coactConv ρ ρ _ _ (fun h => LinearMap.ext fun m => hcompat _ m) _
  have h2 : coactConv ρ (leftAct k H M).toLinearMap (TensorProduct.mk k H M 1) = ρ := by
    have key : ∀ u : H ⊗[k] M, TensorProduct.lift (leftAct k H M).toLinearMap
        ((TensorProduct.mk k H M 1).lTensor H u) = u := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul h m => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    ext m
    rw [coactConv_apply, key]
  have h3 : TensorProduct.mk k H M 1 ∘ₗ coinvProj a ρ =
      coactConv ρ ((rightAct a).toLinearMap ∘ₗ antipode k)
        (TensorProduct.mk k H M 1 ∘ₗ LinearMap.id) :=
    comp_coactConv ρ _ _ _ (fun h => LinearMap.ext fun m => by simp) _
  have h4 : (tensorAct a).toLinearMap ∘ₗ antipode k =
      (toConv ((rightAct a).toLinearMap ∘ₗ antipode k) *
        toConv ((leftAct k H M).toLinearMap ∘ₗ antipode k)).ofConv := by
    rw [← toConv_tensorAct_comp_antipode, ofConv_toConv]
  have h5 : coactConv ρ ((leftAct k H M).toLinearMap ∘ₗ antipode k) ρ =
      TensorProduct.mk k H M 1 := by
    nth_rewrite 2 [← h2]
    rw [← coactConv_mul ρ hcoassoc, toConv_comp_antipode_mul, coactConv_one ρ hcounit]
  rw [h1, h3, LinearMap.comp_id, LinearMap.comp_id, h4, coactConv_mul ρ hcoassoc, h5]

/-- The projection onto the coinvariants fixes the coinvariants. -/
theorem coinvProj_of_mem {m : M} (hm : m ∈ coinvariants ρ) : coinvProj a ρ m = m := by
  rw [coinvProj, coactConv_apply, mem_coinvariants.mp hm]
  simp

/-- The projection onto the coinvariants turns the action into the counit:
`P (h • m) = ε h • P m`. -/
theorem coinvProj_act (hcompat : ∀ h m, ρ (a h m) = tensorAct a h (ρ m)) (h : H) (m : M) :
    coinvProj a ρ (a h m) = counit (R := k) h • coinvProj a ρ m := by
  have key : ∀ u : H ⊗[k] M,
      TensorProduct.lift (a.toLinearMap ∘ₗ antipode k) (tensorAct a h u) =
        counit (R := k) h • TensorProduct.lift (a.toLinearMap ∘ₗ antipode k) u := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul c n =>
      rw [tensorAct_tmul' a h]
      simp only [map_sum, TensorProduct.lift.tmul, LinearMap.coe_comp, Function.comp_apply,
        AlgHom.toLinearMap_apply, antipode_mul_antidistrib, map_mul, Module.End.mul_apply]
      have h1 : ∀ x, a (antipode k c) (a (antipode k ((ℛ k h).left x)) (a ((ℛ k h).right x) n)) =
          a (antipode k c) (a (antipode k ((ℛ k h).left x) * (ℛ k h).right x) n) := by
        intro x
        rw [map_mul, Module.End.mul_apply]
      simp_rw [h1, ← map_sum, ← LinearMap.sum_apply, ← map_sum]
      rw [sum_antipode_mul_eq_algebraMap_counit (ℛ k h)]
      simp
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  rw [coinvProj, coactConv_apply, coactConv_apply, hcompat]
  simpa using key (ρ m)

/-- The projection of a Hopf module onto its coinvariants, with values in the coinvariants. -/
def coinvProj'
    (hcoassoc : ∀ m, TensorProduct.assoc k H H M (comul.rTensor M (ρ m)) = ρ.lTensor H (ρ m))
    (hcounit : ∀ m, TensorProduct.lid k M (counit.rTensor M (ρ m)) = m)
    (hcompat : ∀ h m, ρ (a h m) = tensorAct a h (ρ m)) : M →ₗ[k] coinvariants ρ :=
  (coinvProj a ρ).codRestrict (coinvariants ρ) fun m =>
    LinearMap.congr_fun (coact_coinvProj a ρ hcoassoc hcounit hcompat) m

/-- The map `h ⊗ n ↦ h • n` from `H ⊗ (coinvariants)` to a Hopf module `M`. -/
def coinvLift : H ⊗[k] coinvariants ρ →ₗ[k] M :=
  TensorProduct.lift a.toLinearMap ∘ₗ (coinvariants ρ).subtype.lTensor H

/-- The value of `coinvLift` on a pure tensor. -/
@[simp]
theorem coinvLift_tmul (h : H) (n : coinvariants ρ) : coinvLift a ρ (h ⊗ₜ[k] n) = a h n := rfl

/-- **Fundamental theorem of Hopf modules.** For a Hopf module `M` over a Hopf algebra `H`, the
map `h ⊗ n ↦ h • n` is a linear equivalence from `H ⊗ (coinvariants)` to `M`; its inverse is
`m ↦ ∑ m₋₁ ⊗ P m₀`. -/
noncomputable def coinvEquiv
    (hcoassoc : ∀ m, TensorProduct.assoc k H H M (comul.rTensor M (ρ m)) = ρ.lTensor H (ρ m))
    (hcounit : ∀ m, TensorProduct.lid k M (counit.rTensor M (ρ m)) = m)
    (hcompat : ∀ h m, ρ (a h m) = tensorAct a h (ρ m)) : (H ⊗[k] coinvariants ρ) ≃ₗ[k] M :=
  LinearEquiv.ofLinearMap (coinvLift a ρ)
    ((coinvProj' a ρ hcoassoc hcounit hcompat).lTensor H ∘ₗ ρ)
    (by
      have h1 : (coinvariants ρ).subtype ∘ₗ coinvProj' a ρ hcoassoc hcounit hcompat =
          coinvProj a ρ := by
        ext m
        rfl
      rw [coinvLift, LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ (LinearMap.lTensor H _),
        ← LinearMap.lTensor_comp, h1]
      exact coactConv_coinvProj a ρ hcoassoc hcounit)
    (by
      refine TensorProduct.ext' fun h n => ?_
      have hn : ρ (a h n) = tensorAct a h (1 ⊗ₜ[k] (n : M)) := by
        rw [hcompat, mem_coinvariants.mp n.2]
      have h2 : ∀ x : H, coinvProj' a ρ hcoassoc hcounit hcompat (a x n) =
          counit (R := k) x • n := by
        intro x
        apply Subtype.ext
        change coinvProj a ρ (a x n) = counit (R := k) x • (n : M)
        rw [coinvProj_act a ρ hcompat, coinvProj_of_mem a ρ n.2]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, coinvLift_tmul, hn,
        tensorAct_tmul' a h]
      simp only [map_sum, LinearMap.lTensor_tmul, mul_one, h2, LinearMap.id_apply]
      have h3 := congrArg (TensorProduct.rid k H) (sum_tmul_counit_eq (ℛ k h))
      simp only [map_sum, TensorProduct.rid_tmul] at h3
      simp_rw [TensorProduct.tmul_smul]
      rw [one_smul] at h3
      calc ∑ x ∈ (ℛ k h).index, counit (R := k) ((ℛ k h).right x) • ((ℛ k h).left x ⊗ₜ[k] n)
          = (∑ x ∈ (ℛ k h).index, counit (R := k) ((ℛ k h).right x) • (ℛ k h).left x) ⊗ₜ[k] n := by
            rw [TensorProduct.sum_tmul]
            exact Finset.sum_congr rfl fun x _ => (TensorProduct.smul_tmul' _ _ _).symm
        _ = h ⊗ₜ[k] n := by rw [h3])

/-- **Fundamental theorem of Hopf modules**: the map `h ⊗ n ↦ h • n` from `H ⊗ (coinvariants)`
to a Hopf module `M` is bijective. -/
theorem coinvLift_bijective
    (hcoassoc : ∀ m, TensorProduct.assoc k H H M (comul.rTensor M (ρ m)) = ρ.lTensor H (ρ m))
    (hcounit : ∀ m, TensorProduct.lid k M (counit.rTensor M (ρ m)) = m)
    (hcompat : ∀ h m, ρ (a h m) = tensorAct a h (ρ m)) : Function.Bijective (coinvLift a ρ) :=
  (coinvEquiv a ρ hcoassoc hcounit hcompat).bijective

end Fundamental

end Hopf
