/-
Hopf algebra structures on subalgebras over a domain inside a Hopf algebra over its fraction
field.
-/
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Coalgebra.Equiv
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Restricting a Hopf algebra structure to a subalgebra over a smaller ring

Let `A` be a commutative ring with fraction field `K`, let `H` be a Hopf algebra over `K` and let
`S` be an `A`-subalgebra of `H` that is flat as an `A`-module (automatic when `A` is a Dedekind
domain, for instance a principal ideal domain). If the comultiplication of `H` maps `S` into the
image of `S ⊗[A] S`, the counit maps `S` into `A` and the antipode maps `S` into `S`, then `S` is
a Hopf algebra over `A` (`Subalgebra.hopfAlgebraOfFractionRing`). Flatness is what makes the map
`S ⊗[A] S → H ⊗[K] H` injective, so that the restricted comultiplication is well defined.

When `S = Algebra.adjoin A G`, the three conditions only need to be checked on the generating
set `G` (`Subalgebra.comul_mem_range_tensorVal_of_adjoin`, `Subalgebra.counit_mem_range_of_adjoin`,
`Subalgebra.antipode_mem_of_adjoin`).

# Hopf algebra structures carried along algebra isomorphisms

Let `A` be a Hopf algebra over a commutative semiring `R` and `e : A ≃ₐ[R] B` an isomorphism of
`R`-algebras.  Then `B` is a Hopf algebra with comultiplication `(e ⊗ e) ∘ Δ ∘ e⁻¹`, counit
`ε ∘ e⁻¹` and antipode `e ∘ S ∘ e⁻¹` (`HopfAlgebra.ofAlgEquiv`), and `e` intertwines the structure
maps (`HopfAlgebra.comul_ofAlgEquiv`, `HopfAlgebra.counit_ofAlgEquiv`,
`HopfAlgebra.antipode_ofAlgEquiv`).

# Base change of a subalgebra and of its localisation

Let `R'` be the localisation of a commutative ring `R` at a submonoid `S`, and let `U'` be an
algebra over `R'` that is the localisation at `S` of an `R`-algebra `U`.  For every commutative
`R'`-algebra `B` the two base changes agree: `B ⊗[R] U ≃ₐ[B] B ⊗[R'] U'`
(`IsLocalizedModule.tensorAlgEquiv`).  The hypotheses hold for subalgebras `A₀ ⊆ A₁` of a
commutative ring and `U ⊆ U'` of an algebra as soon as denominators can be cleared
(`Subalgebra.isLocalization_inclusionOfMem`, `Subalgebra.isLocalizedModule_inclusionOfMemAlgHom`).

A Hopf algebra structure carried over from a base change `S ⊗[R] A` of a Hopf algebra has the
expected values on the images of pure tensors (`HopfAlgebra.comul_ofAlgEquiv_tmul`,
`HopfAlgebra.counit_ofAlgEquiv_tmul`, `HopfAlgebra.antipode_ofAlgEquiv_tmul`).
-/

open TensorProduct Coalgebra

namespace Subalgebra

section Maps

variable {A K H : Type*} [CommRing A] [Field K] [Algebra A K]
  [Ring H] [Algebra K H] [Algebra A H] [IsScalarTower A K H]
  (S : Subalgebra A H)

/-- The canonical algebra map `S ⊗[A] S → H ⊗[K] H` induced by the inclusion of an `A`-subalgebra
`S` into a `K`-algebra `H`. -/
noncomputable def tensorVal : S ⊗[A] S →ₐ[A] H ⊗[K] H :=
  (Algebra.TensorProduct.mapOfCompatibleSMul K A A H H).comp (Algebra.TensorProduct.map S.val S.val)

/-- On pure tensors `Subalgebra.tensorVal` is `x ⊗ y ↦ x ⊗ y`. -/
@[simp]
theorem tensorVal_tmul (x y : S) : S.tensorVal (K := K) (x ⊗ₜ[A] y) = (x : H) ⊗ₜ[K] (y : H) := rfl

/-- A pure tensor of two members of `S` lies in the range of `Subalgebra.tensorVal`. -/
theorem tmul_mem_range_tensorVal {a b : H} (ha : a ∈ S) (hb : b ∈ S) :
    a ⊗ₜ[K] b ∈ (S.tensorVal (K := K)).range :=
  ⟨(⟨a, ha⟩ : S) ⊗ₜ[A] (⟨b, hb⟩ : S), rfl⟩

/-- The canonical linear map `S ⊗[A] (S ⊗[A] S) → H ⊗[K] (H ⊗[K] H)`. -/
noncomputable def tensorVal₃ : S ⊗[A] (S ⊗[A] S) →ₗ[A] H ⊗[K] (H ⊗[K] H) :=
  (TensorProduct.mapOfCompatibleSMul K A A H (H ⊗[K] H)).comp
    (TensorProduct.map S.val.toLinearMap (S.tensorVal (K := K)).toLinearMap)

/-- On pure tensors `Subalgebra.tensorVal₃` is `x ⊗ t ↦ x ⊗ tensorVal t`. -/
@[simp]
theorem tensorVal₃_tmul (x : S) (t : S ⊗[A] S) :
    S.tensorVal₃ (K := K) (x ⊗ₜ[A] t) = (x : H) ⊗ₜ[K] S.tensorVal (K := K) t := rfl

/-- `Subalgebra.tensorVal₃` intertwines the two associators. -/
theorem tensorVal₃_assoc_tmul (u : S ⊗[A] S) (y : S) :
    S.tensorVal₃ (K := K) (TensorProduct.assoc A S S S (u ⊗ₜ[A] y)) =
      TensorProduct.assoc K H H H (S.tensorVal (K := K) u ⊗ₜ[K] (y : H)) := by
  induction u using TensorProduct.induction_on with
  | zero => rw [zero_tmul, LinearEquiv.map_zero, LinearMap.map_zero, map_zero, zero_tmul,
      LinearEquiv.map_zero]
  | tmul a b => rfl
  | add a b ha hb =>
    rw [add_tmul, LinearEquiv.map_add, LinearMap.map_add, ha, hb, map_add, add_tmul,
      LinearEquiv.map_add]

end Maps

section Injective

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- A vector space over the fraction field `K` of `A` is a flat `A`-module. -/
theorem flat_of_module_fractionRing (M : Type*) [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower A K M] : Module.Flat A M :=
  haveI : Module.Flat A K := IsLocalization.flat K (nonZeroDivisors A)
  Module.Flat.trans A K M

/-- A vector space over the fraction field `K` of `A` is a torsion-free `A`-module. -/
theorem isTorsionFree_of_module_fractionRing (M : Type*) [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower A K M] : Module.IsTorsionFree A M where
  isSMulRegular r hr := by
    have : Nontrivial A := (algebraMap A K).domain_nontrivial
    have hr0 : algebraMap A K r ≠ 0 := fun h0 =>
      hr.ne_zero (IsFractionRing.injective A K (h0.trans (map_zero _).symm))
    intro m₁ m₂ h
    have h' : algebraMap A K r • m₁ = algebraMap A K r • m₂ := by
      simpa only [algebraMap_smul] using h
    exact smul_right_injective M hr0 h'

/-- For vector spaces `M`, `N` over the fraction field `K` of `A`, the canonical map
`M ⊗[A] N → M ⊗[K] N` is injective (it is in fact bijective). -/
theorem mapOfCompatibleSMul_injective_of_fractionRing (M N : Type*) [AddCommGroup M] [Module K M]
    [Module A M] [IsScalarTower A K M] [AddCommGroup N] [Module K N] [Module A N]
    [IsScalarTower A K N] :
    Function.Injective (TensorProduct.mapOfCompatibleSMul K A A M N) :=
  haveI := IsLocalization.tensorProduct_compatibleSMul (nonZeroDivisors A) K M N
  (TensorProduct.equivOfCompatibleSMul K A A M N).injective

variable {H : Type*} [Ring H] [Algebra K H] [Algebra A H] [IsScalarTower A K H]
  (S : Subalgebra A H)

/-- Over a Dedekind domain `A`, every `A`-subalgebra of an algebra over the fraction field `K` is
a flat `A`-module. -/
theorem flat_of_isDedekindDomain (K : Type*) {A H : Type*} [CommRing A] [Field K] [Algebra A K]
    [IsFractionRing A K] [IsDedekindDomain A] [Ring H] [Algebra K H] [Algebra A H]
    [IsScalarTower A K H] (S : Subalgebra A H) : Module.Flat A S :=
  haveI : Module.IsTorsionFree A H := isTorsionFree_of_module_fractionRing (K := K) H
  inferInstance

variable [Module.Flat A S]

/-- If `S` is flat over `A`, the canonical map `S ⊗[A] S → H ⊗[K] H` is injective. -/
theorem tensorVal_injective : Function.Injective (S.tensorVal (K := K)) := by
  have : Module.Flat A H := flat_of_module_fractionRing (K := K) H
  have h1 : Function.Injective (LinearMap.lTensor S S.val.toLinearMap) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have h2 : Function.Injective (LinearMap.rTensor H S.val.toLinearMap) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
  have h3 := mapOfCompatibleSMul_injective_of_fractionRing (A := A) (K := K) H H
  have : (S.tensorVal (K := K) : S ⊗[A] S → H ⊗[K] H) =
      (TensorProduct.mapOfCompatibleSMul K A A H H) ∘ (LinearMap.rTensor H S.val.toLinearMap) ∘
        (LinearMap.lTensor S S.val.toLinearMap) := by
    ext t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => rfl
    | add x y hx hy => simp only [map_add, hx, hy, Function.comp_apply]
  rw [this]
  exact h3.comp (h2.comp h1)

/-- If `S` is flat over `A`, the canonical map `S ⊗[A] (S ⊗[A] S) → H ⊗[K] (H ⊗[K] H)` is
injective. -/
theorem tensorVal₃_injective : Function.Injective (S.tensorVal₃ (K := K)) := by
  have : Module.Flat A (H ⊗[K] H) := flat_of_module_fractionRing (K := K) (H ⊗[K] H)
  have h1 : Function.Injective (LinearMap.lTensor S (S.tensorVal (K := K)).toLinearMap) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ S.tensorVal_injective
  have h2 : Function.Injective (LinearMap.rTensor (H ⊗[K] H) S.val.toLinearMap) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
  have h3 := mapOfCompatibleSMul_injective_of_fractionRing (A := A) (K := K) H (H ⊗[K] H)
  have : (S.tensorVal₃ (K := K) : S ⊗[A] (S ⊗[A] S) → H ⊗[K] (H ⊗[K] H)) =
      (TensorProduct.mapOfCompatibleSMul K A A H (H ⊗[K] H)) ∘
        (LinearMap.rTensor (H ⊗[K] H) S.val.toLinearMap) ∘
        (LinearMap.lTensor S (S.tensorVal (K := K)).toLinearMap) := by
    ext t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => rfl
    | add x y hx hy => simp only [map_add, hx, hy, Function.comp_apply]
  rw [this]
  exact h3.comp (h2.comp h1)

end Injective

section Structure

variable {A K H : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Ring H] [HopfAlgebra K H] [Algebra A H] [IsScalarTower A K H]
  (S : Subalgebra A H) [Module.Flat A S]
  (hΔ : ∀ x : S, comul (R := K) (x : H) ∈ (S.tensorVal (K := K)).range)
  (hε : ∀ x : S, counit (R := K) (x : H) ∈ (algebraMap A K).range)
  (hS : ∀ x : S, HopfAlgebra.antipode K (x : H) ∈ S)

/-- The comultiplication of `H` restricted to a flat `A`-subalgebra `S` whose image under the
comultiplication lies in the image of `S ⊗[A] S`. -/
noncomputable def comulOfFractionRing : S →ₐ[A] S ⊗[A] S :=
  ((AlgEquiv.ofInjective (S.tensorVal (K := K)) S.tensorVal_injective).symm : _ →ₐ[A] _).comp
    ((((Bialgebra.comulAlgHom K H).restrictScalars A).comp S.val).codRestrict
      (S.tensorVal (K := K)).range hΔ)

/-- The restricted comultiplication is compatible with that of `H`. -/
theorem tensorVal_comulOfFractionRing (x : S) :
    S.tensorVal (K := K) (S.comulOfFractionRing hΔ x) = comul (R := K) (x : H) := by
  have := (AlgEquiv.ofInjective (S.tensorVal (K := K)) S.tensorVal_injective).apply_symm_apply
    ((((Bialgebra.comulAlgHom K H).restrictScalars A).comp S.val).codRestrict
      (S.tensorVal (K := K)).range hΔ x)
  exact congrArg Subtype.val this

omit [Module.Flat A S] in
/-- The counit of `H` restricted to an `A`-subalgebra `S` on which it takes values in `A`. -/
noncomputable def counitOfFractionRing : S →ₐ[A] A :=
  ((AlgEquiv.ofInjective (Algebra.ofId A K) (IsFractionRing.injective A K)).symm : _ →ₐ[A] _).comp
    ((((Bialgebra.counitAlgHom K H).restrictScalars A).comp S.val).codRestrict
      (Algebra.ofId A K).range (fun x => by obtain ⟨a, ha⟩ := hε x; exact ⟨a, ha⟩))

omit [Module.Flat A S] in
/-- The restricted counit is compatible with that of `H`. -/
theorem algebraMap_counitOfFractionRing (x : S) :
    algebraMap A K (S.counitOfFractionRing hε x) = counit (R := K) (x : H) := by
  have := (AlgEquiv.ofInjective (Algebra.ofId A K) (IsFractionRing.injective A K)).apply_symm_apply
    ((((Bialgebra.counitAlgHom K H).restrictScalars A).comp S.val).codRestrict
      (Algebra.ofId A K).range (fun x => by obtain ⟨a, ha⟩ := hε x; exact ⟨a, ha⟩) x)
  exact congrArg Subtype.val this

omit [IsFractionRing A K] [Module.Flat A S] in
/-- The antipode of `H` restricted to an `A`-subalgebra `S` that it preserves. -/
noncomputable def antipodeOfFractionRing : S →ₗ[A] S :=
  (((HopfAlgebra.antipode K (A := H)).restrictScalars A).comp S.val.toLinearMap).codRestrict
    (Subalgebra.toSubmodule S) hS

omit [IsFractionRing A K] [Module.Flat A S] in
/-- The restricted antipode is compatible with that of `H`. -/
theorem coe_antipodeOfFractionRing (x : S) :
    (S.antipodeOfFractionRing (K := K) hS x : H) = HopfAlgebra.antipode K (x : H) := rfl

/-- Compatibility of `Subalgebra.tensorVal₃` with `id ⊗ Δ`. -/
theorem tensorVal₃_lTensor_comul (t : S ⊗[A] S) :
    S.tensorVal₃ (K := K) ((S.comulOfFractionRing hΔ).toLinearMap.lTensor S t) =
      (comul (R := K) (A := H)).lTensor H (S.tensorVal (K := K) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, tensorVal₃_tmul,
      tensorVal_comulOfFractionRing, tensorVal_tmul]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Compatibility of `Subalgebra.tensorVal₃` with `Δ ⊗ id` followed by the associator. -/
theorem tensorVal₃_assoc_rTensor_comul (t : S ⊗[A] S) :
    S.tensorVal₃ (K := K) (TensorProduct.assoc A S S S
      ((S.comulOfFractionRing hΔ).toLinearMap.rTensor S t)) =
      TensorProduct.assoc K H H H
        ((comul (R := K) (A := H)).rTensor H (S.tensorVal (K := K) t)) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [LinearMap.map_zero, LinearEquiv.map_zero, LinearMap.map_zero, map_zero,
      LinearMap.map_zero, LinearEquiv.map_zero]
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, tensorVal₃_assoc_tmul,
      tensorVal_comulOfFractionRing, tensorVal_tmul]
  | add a b ha hb => rw [LinearMap.map_add, LinearEquiv.map_add, LinearMap.map_add, ha, hb, map_add,
      LinearMap.map_add, LinearEquiv.map_add]

/-- The restricted comultiplication is coassociative. -/
theorem coassocOfFractionRing :
    TensorProduct.assoc A S S S ∘ₗ (S.comulOfFractionRing hΔ).toLinearMap.rTensor S ∘ₗ
        (S.comulOfFractionRing hΔ).toLinearMap =
      (S.comulOfFractionRing hΔ).toLinearMap.lTensor S ∘ₗ
        (S.comulOfFractionRing hΔ).toLinearMap := by
  apply LinearMap.ext
  intro x
  apply S.tensorVal₃_injective (K := K)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    AlgHom.toLinearMap_apply]
  rw [tensorVal₃_assoc_rTensor_comul, tensorVal₃_lTensor_comul, tensorVal_comulOfFractionRing,
    Coalgebra.coassoc_apply]

omit [Module.Flat A S] in
/-- Compatibility of `ε ⊗ id` on `S ⊗[A] S` and on `H ⊗[K] H`. -/
theorem coe_lid_rTensor_counit (u : S ⊗[A] S) :
    ((TensorProduct.lid A S ((S.counitOfFractionRing hε).toLinearMap.rTensor S u) : S) : H) =
      TensorProduct.lid K H ((counit (R := K) (A := H)).rTensor H (S.tensorVal (K := K) u)) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, ZeroMemClass.coe_zero]
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.lid_tmul,
      tensorVal_tmul, Subalgebra.coe_smul, ← algebraMap_counitOfFractionRing (K := K) S hε,
      algebraMap_smul]
  | add a b ha hb => simp only [map_add, Subalgebra.coe_add, ha, hb]

omit [Module.Flat A S] in
/-- Compatibility of `id ⊗ ε` on `S ⊗[A] S` and on `H ⊗[K] H`. -/
theorem coe_rid_lTensor_counit (u : S ⊗[A] S) :
    ((TensorProduct.rid A S ((S.counitOfFractionRing hε).toLinearMap.lTensor S u) : S) : H) =
      TensorProduct.rid K H ((counit (R := K) (A := H)).lTensor H (S.tensorVal (K := K) u)) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, ZeroMemClass.coe_zero]
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.rid_tmul,
      tensorVal_tmul, Subalgebra.coe_smul, ← algebraMap_counitOfFractionRing (K := K) S hε,
      algebraMap_smul]
  | add a b ha hb => simp only [map_add, Subalgebra.coe_add, ha, hb]

/-- Left counitality of the restricted structure maps. -/
theorem rTensor_counit_comp_comulOfFractionRing :
    (S.counitOfFractionRing hε).toLinearMap.rTensor S ∘ₗ (S.comulOfFractionRing hΔ).toLinearMap =
      TensorProduct.mk A A S 1 := by
  apply LinearMap.ext
  intro x
  apply (TensorProduct.lid A S).injective
  apply Subtype.val_injective
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply]
  rw [coe_lid_rTensor_counit, tensorVal_comulOfFractionRing, Coalgebra.rTensor_counit_comul]
  simp

/-- Right counitality of the restricted structure maps. -/
theorem lTensor_counit_comp_comulOfFractionRing :
    (S.counitOfFractionRing hε).toLinearMap.lTensor S ∘ₗ (S.comulOfFractionRing hΔ).toLinearMap =
      (TensorProduct.mk A S A).flip 1 := by
  apply LinearMap.ext
  intro x
  apply (TensorProduct.rid A S).injective
  apply Subtype.val_injective
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply]
  rw [coe_rid_lTensor_counit, tensorVal_comulOfFractionRing, Coalgebra.lTensor_counit_comul]
  simp

omit [IsFractionRing A K] [Module.Flat A S] in
/-- Compatibility of `μ ∘ (antipode ⊗ id)` on `S ⊗[A] S` and on `H ⊗[K] H`. -/
theorem coe_mul'_rTensor_antipode (u : S ⊗[A] S) :
    ((LinearMap.mul' A S ((S.antipodeOfFractionRing (K := K) hS).rTensor S u) : S) : H) =
      LinearMap.mul' K H
        ((HopfAlgebra.antipode K (A := H)).rTensor H (S.tensorVal (K := K) u)) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, ZeroMemClass.coe_zero]
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply, tensorVal_tmul, Subalgebra.coe_mul,
      coe_antipodeOfFractionRing]
  | add a b ha hb => simp only [map_add, Subalgebra.coe_add, ha, hb]

omit [IsFractionRing A K] [Module.Flat A S] in
/-- Compatibility of `μ ∘ (id ⊗ antipode)` on `S ⊗[A] S` and on `H ⊗[K] H`. -/
theorem coe_mul'_lTensor_antipode (u : S ⊗[A] S) :
    ((LinearMap.mul' A S ((S.antipodeOfFractionRing (K := K) hS).lTensor S u) : S) : H) =
      LinearMap.mul' K H
        ((HopfAlgebra.antipode K (A := H)).lTensor H (S.tensorVal (K := K) u)) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, ZeroMemClass.coe_zero]
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul, LinearMap.mul'_apply, tensorVal_tmul, Subalgebra.coe_mul,
      coe_antipodeOfFractionRing]
  | add a b ha hb => simp only [map_add, Subalgebra.coe_add, ha, hb]

/-- An `A`-subalgebra `S` of a Hopf algebra `H` over the fraction field `K` of `A` which is flat
over `A` and stable under the structure maps, in the sense that `Δ(S)` lies in the image of
`S ⊗[A] S`, `ε(S) ⊆ A` and `antipode(S) ⊆ S`, is a Hopf algebra over `A` with the restricted
comultiplication, counit and antipode. -/
@[reducible]
noncomputable def hopfAlgebraOfFractionRing : HopfAlgebra A S :=
  letI : Coalgebra A S :=
    { comul := (S.comulOfFractionRing hΔ).toLinearMap
      counit := (S.counitOfFractionRing hε).toLinearMap
      coassoc := S.coassocOfFractionRing hΔ
      rTensor_counit_comp_comul := S.rTensor_counit_comp_comulOfFractionRing hΔ hε
      lTensor_counit_comp_comul := S.lTensor_counit_comp_comulOfFractionRing hΔ hε }
  letI : Bialgebra A S := Bialgebra.mk' A S (map_one (S.counitOfFractionRing hε))
    (map_mul (S.counitOfFractionRing hε) _ _) (map_one (S.comulOfFractionRing hΔ))
    (map_mul (S.comulOfFractionRing hΔ) _ _)
  { antipode := S.antipodeOfFractionRing (K := K) hS
    mul_antipode_rTensor_comul := by
      apply LinearMap.ext
      intro x
      apply Subtype.val_injective
      change ((LinearMap.mul' A S ((S.antipodeOfFractionRing (K := K) hS).rTensor S
        (S.comulOfFractionRing hΔ x)) : S) : H) =
          ((algebraMap A S (S.counitOfFractionRing hε x) : S) : H)
      rw [coe_mul'_rTensor_antipode, tensorVal_comulOfFractionRing,
        HopfAlgebra.mul_antipode_rTensor_comul_apply,
        ← algebraMap_counitOfFractionRing (K := K) S hε, ← IsScalarTower.algebraMap_apply]
      rfl
    mul_antipode_lTensor_comul := by
      apply LinearMap.ext
      intro x
      apply Subtype.val_injective
      change ((LinearMap.mul' A S ((S.antipodeOfFractionRing (K := K) hS).lTensor S
        (S.comulOfFractionRing hΔ x)) : S) : H) =
          ((algebraMap A S (S.counitOfFractionRing hε x) : S) : H)
      rw [coe_mul'_lTensor_antipode, tensorVal_comulOfFractionRing,
        HopfAlgebra.mul_antipode_lTensor_comul_apply,
        ← algebraMap_counitOfFractionRing (K := K) S hε, ← IsScalarTower.algebraMap_apply]
      rfl }

end Structure

section Adjoin

variable {A K H : Type*} [CommRing A] [Field K] [Algebra A K]
  [Ring H] [HopfAlgebra K H] [Algebra A H] [IsScalarTower A K H] {G : Set H}

/-- For `S = Algebra.adjoin A G`: if the comultiplication sends every generator into the image of
`S ⊗[A] S`, then it does so for every member of `S`. -/
theorem comul_mem_range_tensorVal_of_adjoin
    (h : ∀ g ∈ G, comul (R := K) g ∈ ((Algebra.adjoin A G).tensorVal (K := K)).range)
    (x : Algebra.adjoin A G) :
    comul (R := K) (x : H) ∈ ((Algebra.adjoin A G).tensorVal (K := K)).range := by
  have hle : Algebra.adjoin A G ≤
      ((Algebra.adjoin A G).tensorVal (K := K)).range.comap
        ((Bialgebra.comulAlgHom K H).restrictScalars A) :=
    Algebra.adjoin_le fun g hg => h g hg
  exact hle x.2

/-- For `S = Algebra.adjoin A G`: if the counit sends every generator into `A`, then it does so
for every member of `S`. -/
theorem counit_mem_range_of_adjoin
    (h : ∀ g ∈ G, counit (R := K) g ∈ (algebraMap A K).range) (x : Algebra.adjoin A G) :
    counit (R := K) (x : H) ∈ (algebraMap A K).range := by
  have hle : Algebra.adjoin A G ≤
      (Algebra.ofId A K).range.comap ((Bialgebra.counitAlgHom K H).restrictScalars A) :=
    Algebra.adjoin_le fun g hg => by obtain ⟨a, ha⟩ := h g hg; exact ⟨a, ha⟩
  obtain ⟨a, ha⟩ := hle x.2
  exact ⟨a, ha⟩

/-- For `S = Algebra.adjoin A G`: if the antipode sends every generator into `S`, then it maps
`S` into itself. -/
theorem antipode_mem_of_adjoin
    (h : ∀ g ∈ G, HopfAlgebra.antipode K g ∈ Algebra.adjoin A G) (x : Algebra.adjoin A G) :
    HopfAlgebra.antipode K (x : H) ∈ Algebra.adjoin A G := by
  obtain ⟨x, hx⟩ := x
  induction hx using Algebra.adjoin_induction with
  | mem g hg => exact h g hg
  | algebraMap a =>
    have : algebraMap A H a = algebraMap A K a • (1 : H) := by
      rw [Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply]
    simp only [this, map_smul, HopfAlgebra.antipode_one]
    rw [Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ a
  | add a b _ _ ha hb => simpa only [map_add] using Subalgebra.add_mem _ ha hb
  | mul a b _ _ ha hb =>
    simpa only [HopfAlgebra.antipode_mul_antidistrib] using Subalgebra.mul_mem _ hb ha

end Adjoin

end Subalgebra

namespace HopfAlgebra

variable {R A B : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A] [Semiring B] [Algebra R B]
  (e : A ≃ₐ[R] B)

/-- The comultiplication of `A` carried over to `B` along an algebra isomorphism `e : A ≃ B`:
`b ↦ (e ⊗ e) (Δ (e⁻¹ b))`. -/
noncomputable def comulOfAlgEquiv : B →ₐ[R] B ⊗[R] B :=
  (Algebra.TensorProduct.map (e : A →ₐ[R] B) (e : A →ₐ[R] B)).comp
    ((Bialgebra.comulAlgHom R A).comp (e.symm : B →ₐ[R] A))

/-- The counit of `A` carried over to `B` along an algebra isomorphism `e : A ≃ B`:
`b ↦ ε (e⁻¹ b)`. -/
noncomputable def counitOfAlgEquiv : B →ₐ[R] R :=
  (Bialgebra.counitAlgHom R A).comp (e.symm : B →ₐ[R] A)

/-- The antipode of `A` carried over to `B` along an algebra isomorphism `e : A ≃ B`:
`b ↦ e (S (e⁻¹ b))`. -/
noncomputable def antipodeOfAlgEquiv : B →ₗ[R] B :=
  e.toLinearMap ∘ₗ antipode R ∘ₗ e.symm.toLinearMap

/-- The transported comultiplication of `e a` is `(e ⊗ e) (Δ a)`. -/
@[simp]
theorem comulOfAlgEquiv_apply (a : A) :
    comulOfAlgEquiv e (e a) = TensorProduct.map e.toLinearMap e.toLinearMap (comul a) := by
  simp [comulOfAlgEquiv]
  rfl

/-- The transported counit of `e a` is `ε a`. -/
@[simp]
theorem counitOfAlgEquiv_apply (a : A) : counitOfAlgEquiv e (e a) = counit (R := R) a := by
  simp [counitOfAlgEquiv]

/-- The transported antipode of `e a` is `e (S a)`. -/
@[simp]
theorem antipodeOfAlgEquiv_apply (a : A) : antipodeOfAlgEquiv e (e a) = e (antipode R a) := by
  simp [antipodeOfAlgEquiv]

/-- Multiplying out `(S' ⊗ id) ((e ⊗ e) t)`, with `S'` the transported antipode, gives the image
under `e` of the product of `(S ⊗ id) t`. -/
theorem mul'_rTensor_antipodeOfAlgEquiv (t : A ⊗[R] A) :
    LinearMap.mul' R B ((antipodeOfAlgEquiv e).rTensor B
      (TensorProduct.map e.toLinearMap e.toLinearMap t)) =
      e (LinearMap.mul' R A ((antipode R).rTensor A t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Multiplying out `(id ⊗ S') ((e ⊗ e) t)`, with `S'` the transported antipode, gives the image
under `e` of the product of `(id ⊗ S) t`. -/
theorem mul'_lTensor_antipodeOfAlgEquiv (t : A ⊗[R] A) :
    LinearMap.mul' R B ((antipodeOfAlgEquiv e).lTensor B
      (TensorProduct.map e.toLinearMap e.toLinearMap t)) =
      e (LinearMap.mul' R A ((antipode R).lTensor A t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A Hopf algebra structure carried over along an algebra isomorphism `e : A ≃ B`: the
comultiplication, counit and antipode of `B` are those of `A` conjugated by `e`. -/
@[reducible]
noncomputable def ofAlgEquiv : HopfAlgebra R B :=
  letI : CoalgebraStruct R B :=
    { comul := (comulOfAlgEquiv e).toLinearMap
      counit := (counitOfAlgEquiv e).toLinearMap }
  letI : Coalgebra R B := CoalgEquiv.toCoalgebra (R := R) (A := A) (B := B)
    { e.toLinearEquiv with
      counit_comp := by
        apply LinearMap.ext
        intro a
        exact counitOfAlgEquiv_apply e a
      map_comp_comul := by
        apply LinearMap.ext
        intro a
        exact (comulOfAlgEquiv_apply e a).symm }
  letI : Bialgebra R B := Bialgebra.mk' R B (map_one (counitOfAlgEquiv e))
    (map_mul (counitOfAlgEquiv e) _ _) (map_one (comulOfAlgEquiv e))
    (map_mul (comulOfAlgEquiv e) _ _)
  { antipode := antipodeOfAlgEquiv e
    mul_antipode_rTensor_comul := by
      apply LinearMap.ext
      intro b
      obtain ⟨a, rfl⟩ := e.surjective b
      change LinearMap.mul' R B ((antipodeOfAlgEquiv e).rTensor B (comulOfAlgEquiv e (e a))) =
        algebraMap R B (counitOfAlgEquiv e (e a))
      rw [comulOfAlgEquiv_apply, counitOfAlgEquiv_apply, mul'_rTensor_antipodeOfAlgEquiv,
        mul_antipode_rTensor_comul_apply, AlgEquiv.commutes]
    mul_antipode_lTensor_comul := by
      apply LinearMap.ext
      intro b
      obtain ⟨a, rfl⟩ := e.surjective b
      change LinearMap.mul' R B ((antipodeOfAlgEquiv e).lTensor B (comulOfAlgEquiv e (e a))) =
        algebraMap R B (counitOfAlgEquiv e (e a))
      rw [comulOfAlgEquiv_apply, counitOfAlgEquiv_apply, mul'_lTensor_antipodeOfAlgEquiv,
        mul_antipode_lTensor_comul_apply, AlgEquiv.commutes] }

/-- For the transported structure `HopfAlgebra.ofAlgEquiv e`, the comultiplication of `e a` is
`(e ⊗ e) (Δ a)`. -/
theorem comul_ofAlgEquiv (a : A) :
    letI := ofAlgEquiv e
    comul (R := R) (e a) = TensorProduct.map e.toLinearMap e.toLinearMap (comul a) :=
  comulOfAlgEquiv_apply e a

/-- For the transported structure `HopfAlgebra.ofAlgEquiv e`, the counit of `e a` is `ε a`. -/
theorem counit_ofAlgEquiv (a : A) :
    letI := ofAlgEquiv e
    counit (R := R) (e a) = counit (R := R) a :=
  counitOfAlgEquiv_apply e a

/-- For the transported structure `HopfAlgebra.ofAlgEquiv e`, the antipode of `e a` is
`e (S a)`. -/
theorem antipode_ofAlgEquiv (a : A) :
    letI := ofAlgEquiv e
    antipode R (e a) = e (antipode R a) :=
  antipodeOfAlgEquiv_apply e a

end HopfAlgebra

namespace IsLocalizedModule

section Linear

variable {R : Type*} [CommRing R] (S : Submonoid R) (R' : Type*) [CommRing R'] [Algebra R R']
  [IsLocalization S R'] (B : Type*) [CommRing B] [Algebra R B] [Algebra R' B]
  [IsScalarTower R R' B]
  {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [Module R' M']
  [IsScalarTower R R' M'] (f : M →ₗ[R] M') [IsLocalizedModule S f]

/-- Base change does not see a localisation that becomes invertible: if `M'` is the localisation
of the `R`-module `M` at `S`, a module over the localisation `R'` of `R`, and `B` is an
`R'`-algebra, then `B ⊗[R] M ≃ B ⊗[R'] M'`. -/
noncomputable def tensorEquiv : B ⊗[R] M ≃ₗ[B] B ⊗[R'] M' :=
  ((IsLocalizedModule.isBaseChange S R' f).comp (TensorProduct.isBaseChange R' M' B)).equiv

theorem tensorEquiv_tmul (b : B) (m : M) :
    tensorEquiv S R' B f (b ⊗ₜ[R] m) = b ⊗ₜ[R'] f m := by
  simp [tensorEquiv, IsBaseChange.equiv_tmul, TensorProduct.smul_tmul']

end Linear

section Alg

variable {R : Type*} [CommRing R] (S : Submonoid R) (R' : Type*) [CommRing R'] [Algebra R R']
  [IsLocalization S R'] (B : Type*) [CommRing B] [Algebra R B] [Algebra R' B]
  [IsScalarTower R R' B]
  {U U' : Type*} [Ring U] [Algebra R U] [Ring U'] [Algebra R U'] [Algebra R' U']
  [IsScalarTower R R' U'] (f : U →ₐ[R] U') [IsLocalizedModule S f.toLinearMap]

/-- The algebra version of `IsLocalizedModule.tensorEquiv`. -/
noncomputable def tensorAlgEquiv : B ⊗[R] U ≃ₐ[B] B ⊗[R'] U' :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct (tensorEquiv S R' B f.toLinearMap)
    (fun a₁ a₂ b₁ b₂ => by
      simp only [tensorEquiv_tmul, AlgHom.toLinearMap_apply, map_mul,
        Algebra.TensorProduct.tmul_mul_tmul])
    (by
      rw [tensorEquiv_tmul, AlgHom.toLinearMap_apply, map_one]
      rfl)

theorem tensorAlgEquiv_tmul (b : B) (u : U) :
    tensorAlgEquiv S R' B f (b ⊗ₜ[R] u) = b ⊗ₜ[R'] f u :=
  tensorEquiv_tmul S R' B f.toLinearMap b u

end Alg

end IsLocalizedModule

namespace Subalgebra

section Localization

variable {R₀ R₁ k : Type*} [CommRing R₀] [CommRing R₁] [CommRing k] [Algebra R₀ k] [Algebra R₁ k]
  {A₀ : Subalgebra R₀ k} {A₁ : Subalgebra R₁ k} (hA : ∀ z ∈ A₀, z ∈ A₁)

/-- The inclusion of a subalgebra of a commutative ring `k` into a subalgebra containing it, the
two being subalgebras over possibly different rings of scalars, as a ring homomorphism. -/
def inclusionOfMem : A₀ →+* A₁ where
  toFun a := ⟨a.1, hA a.1 a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem coe_inclusionOfMem (a : A₀) : (inclusionOfMem hA a : k) = a :=
  rfl

/-- If every element of a submonoid `M` of scalars has an inverse in the larger subalgebra `A₁`
and every element of `A₁` has a multiple by an element of `M` in the smaller subalgebra `A₀`,
then `A₁` is the localisation of `A₀` at the image of `M`. -/
theorem isLocalization_inclusionOfMem (M : Submonoid R₀)
    (hM : ∀ s ∈ M, ∃ u ∈ A₁, algebraMap R₀ k s * u = 1)
    (hA' : ∀ z ∈ A₁, ∃ s ∈ M, s • z ∈ A₀) :
    letI := (inclusionOfMem hA).toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid A₀ M) A₁ := by
  let _ := (inclusionOfMem hA).toAlgebra
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · rintro ⟨_, s, hs, rfl⟩
    obtain ⟨u, hu, h⟩ := hM s hs
    exact isUnit_iff_exists_inv.2 ⟨⟨u, hu⟩, Subtype.ext h⟩
  · intro z
    obtain ⟨s, hs, h⟩ := hA' z.1 z.2
    refine ⟨⟨⟨_, h⟩, ⟨_, s, hs, rfl⟩⟩, Subtype.ext ?_⟩
    change (z : k) * algebraMap R₀ k s = s • (z : k)
    rw [Algebra.smul_def, mul_comm]
  · intro x y h
    have h' : ((algebraMap A₀ A₁ x : A₁) : k) = (algebraMap A₀ A₁ y : A₁) := congrArg _ h
    exact ⟨1, congrArg _ (Subtype.ext h')⟩

/-- The inclusion `A₀ → A₁` followed by the inclusion of `A₁` into `k` is the inclusion of `A₀`
into `k`. -/
theorem algebraMap_inclusionOfMem (a : A₀) :
    algebraMap A₁ k (inclusionOfMem hA a) = algebraMap A₀ k a :=
  rfl

/-- With `A₁` regarded as an algebra over `A₀` through the inclusion, the scalar actions on `k`
are compatible. -/
theorem isScalarTower_inclusionOfMem :
    letI := (inclusionOfMem hA).toAlgebra
    IsScalarTower A₀ A₁ k := by
  let _ := (inclusionOfMem hA).toAlgebra
  exact IsScalarTower.of_algebraMap_eq (R := A₀) (S := A₁) (A := k) fun _ => rfl

variable [Algebra R₀ R₁] [IsScalarTower R₀ R₁ k] {B : Type*} [Semiring B] [Algebra R₀ B]
  [Algebra R₁ B] [IsScalarTower R₀ R₁ B]

/-- An algebra map out of `A₁` restricts along the inclusion to a given algebra map out of `A₀`
as soon as the two agree on a set generating `A₀`. -/
theorem algHom_eq_comp_inclusionOfMem {s : Set k} (hS : A₀ = Algebra.adjoin R₀ s)
    (φ₀ : A₀ →ₐ[R₀] B) (φ₁ : A₁ →ₐ[R₁] B)
    (h : ∀ x (hx : x ∈ s), φ₀ ⟨x, hS.ge (Algebra.subset_adjoin hx)⟩ =
      φ₁ ⟨x, hA x (hS.ge (Algebra.subset_adjoin hx))⟩) (a : A₀) :
    φ₀ a = φ₁ (inclusionOfMem hA a) := by
  let ψ : A₀ →ₐ[R₀] B :=
    { toRingHom := (φ₁ : A₁ →+* B).comp (inclusionOfMem hA)
      commutes' := fun r => by
        have e : inclusionOfMem hA (algebraMap R₀ A₀ r) = algebraMap R₁ A₁ (algebraMap R₀ R₁ r) :=
          Subtype.ext (IsScalarTower.algebraMap_apply R₀ R₁ k r)
        change φ₁ (inclusionOfMem hA (algebraMap R₀ A₀ r)) = algebraMap R₀ B r
        rw [e, AlgHom.commutes, ← IsScalarTower.algebraMap_apply] }
  exact DFunLike.congr_fun (AlgHom.ext_of_eq_adjoin hS (φ₁ := φ₀) (φ₂ := ψ) h) a

end Localization

section Module

variable {R R' H : Type*} [CommRing R] [CommRing R'] [Algebra R R'] [Ring H] {_ : Algebra R H}
  {_ : Algebra R' H} [IsScalarTower R R' H] {U : Subalgebra R H} {U' : Subalgebra R' H}
  (hU : ∀ x ∈ U, x ∈ U')

/-- The inclusion of a subalgebra `U` over `R` of a ring `H` into a subalgebra `U'` over an
`R`-algebra `R'` that contains it, as a homomorphism of algebras over `R`.  The two algebra
structures on `H` are implicit arguments, to be read off from `U` and `U'`. -/
def inclusionOfMemAlgHom : U →ₐ[R] U' where
  toFun x := ⟨x.1, hU x.1 x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem coe_inclusionOfMemAlgHom (x : U) : (inclusionOfMemAlgHom hU x : H) = x :=
  rfl

/-- If `R'` is the localisation of `R` at a submonoid `S` and every element of `U'` has a
multiple by an element of `S` in `U`, then `U'` is the localisation of the `R`-module `U` at
`S`. -/
theorem isLocalizedModule_inclusionOfMemAlgHom (S : Submonoid R) [IsLocalization S R']
    (hU' : ∀ y ∈ U', ∃ s ∈ S, s • y ∈ U) :
    IsLocalizedModule S (inclusionOfMemAlgHom hU).toLinearMap where
  map_units s := by
    rw [← (Algebra.lsmul R (A := R') R U').commutes]
    exact (IsLocalization.map_units R' s).map _
  surj y := by
    obtain ⟨s, hs, h⟩ := hU' y.1 y.2
    exact ⟨⟨⟨_, h⟩, ⟨s, hs⟩⟩, rfl⟩
  exists_of_eq {x₁ x₂} h := by
    have h' : ((inclusionOfMemAlgHom hU x₁ : U') : H) = inclusionOfMemAlgHom hU x₂ :=
      congrArg _ h
    exact ⟨1, congrArg _ (Subtype.ext h')⟩

variable (S : Submonoid R) [IsLocalization S R'] (hU' : ∀ y ∈ U', ∃ s ∈ S, s • y ∈ U)
  (B : Type*) [CommRing B] [Algebra R B] [Algebra R' B] [IsScalarTower R R' B]

/-- Base change of a subalgebra and of its localisation: if `R'` is the localisation of `R` at
`S`, the subalgebra `U'` over `R'` contains the subalgebra `U` over `R`, and every element of
`U'` has a multiple by an element of `S` in `U`, then for every commutative `R'`-algebra `B` the
base changes `B ⊗[R] U` and `B ⊗[R'] U'` are isomorphic `B`-algebras, by `b ⊗ x ↦ b ⊗ x`. -/
noncomputable def tensorEquivOfLocalization : B ⊗[R] U ≃ₐ[B] B ⊗[R'] U' :=
  haveI := isLocalizedModule_inclusionOfMemAlgHom hU S hU'
  IsLocalizedModule.tensorAlgEquiv S R' B (inclusionOfMemAlgHom hU)

theorem tensorEquivOfLocalization_tmul (b : B) (x : U) :
    tensorEquivOfLocalization hU S hU' B (b ⊗ₜ[R] x) = b ⊗ₜ[R'] (⟨x.1, hU x.1 x.2⟩ : U') :=
  haveI := isLocalizedModule_inclusionOfMemAlgHom hU S hU'
  IsLocalizedModule.tensorAlgEquiv_tmul S R' B (inclusionOfMemAlgHom hU) b x

end Module

end Subalgebra

namespace HopfAlgebra

section BaseChange

variable {R S A T : Type*} [CommRing R] [CommRing S] [Algebra R S] [Ring A] [HopfAlgebra R A]
  [Ring T] [Algebra S T] (e : S ⊗[R] A ≃ₐ[S] T)

/-- The comultiplication of a Hopf algebra structure carried over from a base change
`S ⊗[R] A`: if `Δ a = ∑ i, u i ⊗ v i` in `A ⊗[R] A`, then the image of `b ⊗ a` has
comultiplication `∑ i, e (b ⊗ u i) ⊗ e (1 ⊗ v i)`. -/
theorem comul_ofAlgEquiv_tmul {ι : Type*} (s : Finset ι) (u v : ι → A) {a : A}
    (h : comul (R := R) a = ∑ i ∈ s, u i ⊗ₜ[R] v i) (b : S) :
    letI := ofAlgEquiv e
    comul (R := S) (e (b ⊗ₜ[R] a)) = ∑ i ∈ s, e (b ⊗ₜ[R] u i) ⊗ₜ[S] e (1 ⊗ₜ[R] v i) := by
  rw [comul_ofAlgEquiv, TensorProduct.comul_tmul, h, tmul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [CommSemiring.comul_apply, AlgebraTensorModule.tensorTensorTensorComm_tmul, map_tmul]
  have h₁ : b ⊗ₜ[R] v i = b • ((1 : S) ⊗ₜ[R] v i) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have h₂ : b ⊗ₜ[R] u i = b • ((1 : S) ⊗ₜ[R] u i) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h₁, h₂, AlgEquiv.toLinearMap_apply, AlgEquiv.toLinearMap_apply, map_smul, map_smul,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- The counit of a Hopf algebra structure carried over from a base change `S ⊗[R] A`: the
image of `b ⊗ a` has counit `ε a • b`. -/
theorem counit_ofAlgEquiv_tmul (b : S) (a : A) :
    letI := ofAlgEquiv e
    counit (R := S) (e (b ⊗ₜ[R] a)) = counit (R := R) a • b := by
  rw [counit_ofAlgEquiv, TensorProduct.counit_tmul]
  rfl

/-- The antipode of a Hopf algebra structure carried over from a base change `S ⊗[R] A`: the
image of `b ⊗ a` has antipode the image of `b ⊗ S a`. -/
theorem antipode_ofAlgEquiv_tmul (b : S) (a : A) :
    letI := ofAlgEquiv e
    antipode S (e (b ⊗ₜ[R] a)) = e (b ⊗ₜ[R] antipode R a) := by
  rw [antipode_ofAlgEquiv]
  rfl

end BaseChange

end HopfAlgebra
