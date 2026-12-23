/-
The Larson–Sweedler theorem: in a finite-dimensional Hopf algebra over a field the integrals
form a line and the antipode is bijective.
-/
import Canon.Lemmas.Hopf.HopfModule
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The Larson–Sweedler theorem

Let `H` be a Hopf algebra over a commutative ring `k`, finitely generated and projective as a
`k`-module, with coproduct `Δ`, counit `ε` and antipode `S`. Its linear dual `H*` is a Hopf
module over `H`:

* `H` acts by `(h • f) x = f (S h * x)` (`Hopf.dualAct`);
* `H` coacts by the map `f ↦ ∑ f₋₁ ⊗ f₀` with `∑ f₀ x • f₋₁ = ∑ f x₁ • x₂` (`Hopf.dualCoact`),
  which is the transpose of right multiplication in the convolution algebra `H*`.

Its coinvariants are the linear forms `φ` with `∑ φ x₁ • x₂ = φ x • 1` for all `x`, the right
integrals on `H` (`Hopf.mem_coinvariants_dualCoact`). The fundamental theorem of Hopf modules
gives a linear equivalence `H ⊗ (right integrals on H) ≃ H*`, `h ⊗ φ ↦ φ (S h * ·)`
(`Hopf.dualCoinvEquiv`).

When `k` is a field and `H` is finite-dimensional this yields:

* the right integrals on `H` form a space of dimension one
  (`Hopf.finrank_coinvariants_dualCoact`, `Hopf.exists_rightIntegralOn_ne_zero`,
  `Hopf.rightIntegralOn_eq_smul`), and so do the left integrals on `H`
  (`Hopf.exists_leftIntegralOn_ne_zero`, `Hopf.leftIntegralOn_eq_smul`);
* the antipode is bijective (`Hopf.antipode_bijective`);
* for a nonzero right integral `φ` on `H` the map `h ↦ φ (S h * ·)` is a bijection from `H` to
  `H*` (`Hopf.dualAct_apply_bijective`);
* the left integrals in `H`, the `Λ` with `x * Λ = ε x • Λ`, form a space of dimension one, and
  so do the right integrals in `H` (`Hopf.exists_leftIntegral_ne_zero`,
  `Hopf.leftIntegral_eq_smul`, `Hopf.exists_rightIntegral_ne_zero`,
  `Hopf.rightIntegral_eq_smul`);
* a nonzero integral on `H`, left or right, does not vanish on a nonzero integral in `H`, left
  or right (`Hopf.rightIntegralOn_apply_rightIntegral_ne_zero`,
  `Hopf.leftIntegralOn_apply_leftIntegral_ne_zero`,
  `Hopf.rightIntegralOn_apply_leftIntegral_ne_zero`,
  `Hopf.leftIntegralOn_apply_rightIntegral_ne_zero`);
* for a nonzero right integral `φ` on `H` the maps `h ↦ φ (h * ·)` and `h ↦ φ (· * h)` are
  bijections from `H` to `H*`, so `H` is a Frobenius algebra (`Hopf.mulLeft_apply_bijective`,
  `Hopf.mulRight_apply_bijective`);
* a nonzero left integral `Λ` in `H` satisfies `Λ * x = α x • Λ` for a unique algebra
  homomorphism `α : H → k`, the distinguished character of `H`
  (`Hopf.exists_algHom_leftIntegral_mul`, `Hopf.algHom_leftIntegral_mul_unique`).

All statements are written with Mathlib's notions only.
-/

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace Hopf

section Dual

variable (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The action of a Hopf algebra `H` on its linear dual: `(h • f) x = f (S h * x)`. -/
def dualAct : H →ₐ[k] Module.End k (Module.Dual k H) :=
  AlgHom.ofLinearMap
    (Module.Dual.transpose (R := k) ∘ₗ LinearMap.mul k H ∘ₗ antipode k)
    (by
      ext f x
      simp [Module.Dual.transpose_apply])
    (by
      intro x y
      ext f z
      simp [Module.Dual.transpose_apply, antipode_mul_antidistrib, mul_assoc])

variable {k H} in
/-- The action of `H` on its dual, evaluated. -/
@[simp]
theorem dualAct_apply (h : H) (f : Module.Dual k H) (x : H) :
    dualAct k H h f x = f (antipode k h * x) := rfl

/-- The linear map sending a linear form `f` on `H` to the endomorphism `x ↦ ∑ f x₁ • x₂` of
`H`. -/
def dualSlice : Module.Dual k H →ₗ[k] Module.End k H :=
  LinearMap.lcomp k H comul ∘ₗ
    LinearMap.compRight k (TensorProduct.lid k H).toLinearMap ∘ₗ LinearMap.rTensorHom H

variable {k H} in
/-- The endomorphism `x ↦ ∑ f x₁ • x₂`, evaluated. -/
theorem dualSlice_apply (f : Module.Dual k H) (x : H) :
    dualSlice k H f x = TensorProduct.lid k H (f.rTensor H (comul x)) := rfl

/-- The evaluation map `N ⊗ H* → Hom(H, N)`, `n ⊗ g ↦ (x ↦ g x • n)`. -/
def dualEval (N : Type*) [AddCommGroup N] [Module k N] :
    N ⊗[k] Module.Dual k H →ₗ[k] H →ₗ[k] N :=
  dualTensorHom k H N ∘ₗ (TensorProduct.comm k N (Module.Dual k H)).toLinearMap

variable {k H} in
/-- The evaluation map on a pure tensor. -/
@[simp]
theorem dualEval_tmul {N : Type*} [AddCommGroup N] [Module k N] (n : N) (g : Module.Dual k H)
    (x : H) : dualEval k H N (n ⊗ₜ[k] g) x = g x • n := rfl

variable {k H} in
/-- The evaluation map `N ⊗ H* → Hom(H, N)` is injective when `H` is finitely generated and
projective. -/
theorem dualEval_injective [Module.Finite k H] [Module.Projective k H]
    (N : Type*) [AddCommGroup N] [Module k N] : Function.Injective (dualEval k H N) := by
  have h1 : Function.Injective (dualTensorHom k H N) := (dualTensorHomEquiv k H N).injective
  exact h1.comp (TensorProduct.comm k N (Module.Dual k H)).injective

/-- The coaction of a finitely generated projective Hopf algebra `H` on its linear dual: the
element `∑ f₋₁ ⊗ f₀` of `H ⊗ H*` attached to `f` is the one with `∑ f₀ x • f₋₁ = ∑ f x₁ • x₂`
for all `x`. -/
noncomputable def dualCoact [Module.Finite k H] [Module.Projective k H] :
    Module.Dual k H →ₗ[k] H ⊗[k] Module.Dual k H :=
  ((TensorProduct.comm k H (Module.Dual k H)).trans
    (dualTensorHomEquiv k H H)).symm.toLinearMap ∘ₗ dualSlice k H

variable {k H}

section Axioms

variable [Module.Finite k H] [Module.Projective k H]

/-- The defining property of the coaction on the dual: evaluating `∑ f₋₁ ⊗ f₀` gives the
endomorphism `x ↦ ∑ f x₁ • x₂`. -/
theorem dualEval_dualCoact (f : Module.Dual k H) :
    dualEval k H H (dualCoact k H f) = dualSlice k H f :=
  ((TensorProduct.comm k H (Module.Dual k H)).trans
    (dualTensorHomEquiv k H H)).apply_symm_apply _

/-- The coaction on the dual is counital. -/
theorem dualCoact_counit (f : Module.Dual k H) :
    TensorProduct.lid k (Module.Dual k H) (counit.rTensor (Module.Dual k H) (dualCoact k H f)) =
      f := by
  have L1 : ∀ (u : H ⊗[k] Module.Dual k H) (x : H),
      TensorProduct.lid k (Module.Dual k H) (counit.rTensor (Module.Dual k H) u) x =
        counit (R := k) (dualEval k H H u x) := by
    intro u x
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul h g => simp [mul_comm]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  have L2 : ∀ t : H ⊗[k] H, counit (R := k) (TensorProduct.lid k H (f.rTensor H t)) =
      f (TensorProduct.rid k H (counit.lTensor H t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [mul_comm]
    | add a b ha hb => simp only [map_add, ha, hb]
  ext x
  rw [L1, dualEval_dualCoact, dualSlice_apply, L2]
  simp

/-- The coaction on the dual is coassociative. -/
theorem dualCoact_coassoc (f : Module.Dual k H) :
    TensorProduct.assoc k H H (Module.Dual k H)
        (comul.rTensor (Module.Dual k H) (dualCoact k H f)) =
      (dualCoact k H).lTensor H (dualCoact k H f) := by
  have L3 : ∀ (u : H ⊗[k] Module.Dual k H) (x : H),
      dualEval k H (H ⊗[k] H) (comul.rTensor (Module.Dual k H) u) x =
        comul (dualEval k H H u x) := by
    intro u x
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul h g => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  have L4a : ∀ (h : H) (w : H ⊗[k] Module.Dual k H) (x : H),
      dualEval k H (H ⊗[k] H)
          ((TensorProduct.assoc k H H (Module.Dual k H)).symm (h ⊗ₜ[k] w)) x =
        h ⊗ₜ[k] dualEval k H H w x := by
    intro h w x
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul c g => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add, ha, hb]
  have L4b : ∀ (h : H) (g : Module.Dual k H) (t : H ⊗[k] H),
      h ⊗ₜ[k] TensorProduct.lid k H (g.rTensor H t) =
        (dualEval k H H (h ⊗ₜ[k] g)).rTensor H t := by
    intro h g t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [TensorProduct.smul_tmul]
    | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
  have L4 : ∀ (u : H ⊗[k] Module.Dual k H) (x : H),
      dualEval k H (H ⊗[k] H) ((TensorProduct.assoc k H H (Module.Dual k H)).symm
        ((dualCoact k H).lTensor H u)) x = (dualEval k H H u).rTensor H (comul x) := by
    intro u x
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul h g =>
      rw [LinearMap.lTensor_tmul, L4a, dualEval_dualCoact, dualSlice_apply, L4b]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, LinearMap.rTensor_add, ha, hb]
  have L5a : ∀ t : H ⊗[k] H, comul (TensorProduct.lid k H (f.rTensor H t)) =
      TensorProduct.lid k (H ⊗[k] H) (f.rTensor (H ⊗[k] H) (comul.lTensor H t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  have L5b : ∀ s : (H ⊗[k] H) ⊗[k] H,
      ((TensorProduct.lid k H).toLinearMap ∘ₗ f.rTensor H).rTensor H s =
        TensorProduct.lid k (H ⊗[k] H)
          (f.rTensor (H ⊗[k] H) (TensorProduct.assoc k H H H s)) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul t c =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [TensorProduct.smul_tmul']
      | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]
  apply (TensorProduct.assoc k H H (Module.Dual k H)).symm.injective
  apply dualEval_injective (H ⊗[k] H)
  ext x : 1
  rw [LinearEquiv.symm_apply_apply, L3, L4, dualEval_dualCoact, dualSlice_apply, L5a]
  have h1 : dualSlice k H f =
      ((TensorProduct.lid k H).toLinearMap ∘ₗ f.rTensor H) ∘ₗ comul := rfl
  rw [h1, LinearMap.rTensor_comp, LinearMap.comp_apply, L5b, coassoc_apply]

/-- The coaction on the dual is compatible with the action: the coaction of `h • f` is the
coproduct of `h` acting on the coaction of `f`. -/
theorem dualCoact_compat (h : H) (f : Module.Dual k H) :
    dualCoact k H (dualAct k H h f) = tensorAct (dualAct k H) h (dualCoact k H f) := by
  have L6 : ∀ (u : H ⊗[k] Module.Dual k H) (x : H),
      dualEval k H H (tensorAct (dualAct k H) h u) x =
        ∑ i ∈ (ℛ k h).index,
          (ℛ k h).left i * dualEval k H H u (antipode k ((ℛ k h).right i) * x) := by
    intro u x
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul c g =>
      rw [tensorAct_tmul' (dualAct k H) h]
      simp [LinearMap.sum_apply]
    | add a b ha hb =>
      simp only [map_add, LinearMap.add_apply, ha, hb, mul_add, Finset.sum_add_distrib]
  have L7 : ∀ (g : Module.Dual k H) (p q : H) (t : H ⊗[k] H),
      TensorProduct.lid k H (g.rTensor H ((p ⊗ₜ[k] q) * t)) =
        q * TensorProduct.lid k H ((g ∘ₗ LinearMap.mul k H p).rTensor H t) := by
    intro g p q t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  set Lm : H →ₐ[k] Module.End k H := Algebra.lmul k H with hLm
  set θ : H →ₗ[k] Module.End k H := dualSlice k H ∘ₗ (dualAct k H).toLinearMap.flip f with hθ
  set τ : H →ₗ[k] Module.End k H :=
    LinearMap.compRight k (dualSlice k H f) ∘ₗ Lm.toLinearMap ∘ₗ antipode k with hτ
  have h1 : toConv τ = toConv (Lm.toLinearMap ∘ₗ antipode k) * toConv θ := by
    ext y x
    rw [(ℛ k y).convMul_apply]
    simp only [hτ, hθ, hLm, LinearMap.comp_apply, LinearMap.compRight_apply,
      AlgHom.toLinearMap_apply, LinearMap.sum_apply, Module.End.mul_apply,
      LinearMap.flip_apply, dualSlice_apply]
    change TensorProduct.lid k H (f.rTensor H (comul (antipode k y * x))) =
      ∑ d ∈ (ℛ k y).index, antipode k ((ℛ k y).left d) *
        TensorProduct.lid k H
          ((f ∘ₗ LinearMap.mul k H (antipode k ((ℛ k y).right d))).rTensor H (comul x))
    rw [Bialgebra.comul_mul, comul_antipode_eq_sum _ _ _ (ℛ k y).eq.symm, Finset.sum_mul,
      map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => L7 f _ _ _
  have h2 : toConv Lm.toLinearMap * toConv τ = toConv θ := by
    rw [h1, ← mul_assoc, toConv_mul_comp_antipode, one_mul]
  apply dualEval_injective H
  ext x : 1
  rw [L6, dualEval_dualCoact, dualEval_dualCoact]
  have h3 := congrArg (fun φ : WithConv (H →ₗ[k] Module.End k H) => φ.ofConv h x) h2
  dsimp only at h3
  rw [(ℛ k h).convMul_apply] at h3
  simp only [hτ, hθ, hLm, LinearMap.comp_apply, LinearMap.compRight_apply,
      AlgHom.toLinearMap_apply, LinearMap.sum_apply, Module.End.mul_apply,
      LinearMap.flip_apply] at h3
  exact h3.symm

/-- The coinvariants of the dual are the linear forms `φ` with `∑ φ x₁ • x₂ = φ x • 1`, the
right integrals on `H`. -/
theorem mem_coinvariants_dualCoact {f : Module.Dual k H} :
    f ∈ coinvariants (dualCoact k H) ↔
      ∀ x : H, TensorProduct.lid k H (f.rTensor H (comul x)) = f x • (1 : H) := by
  rw [mem_coinvariants, ← (dualEval_injective (k := k) (H := H) H).eq_iff, dualEval_dualCoact]
  constructor
  · intro h x
    simpa [dualSlice_apply] using LinearMap.congr_fun h x
  · intro h
    ext x
    simpa [dualSlice_apply] using h x

variable (k H) in
/-- The dual of a finitely generated projective Hopf algebra `H` is free over its right
integrals: `h ⊗ φ ↦ φ (S h * ·)` is a linear equivalence from `H ⊗ (right integrals on H)` to
the dual of `H`. -/
noncomputable def dualCoinvEquiv :
    (H ⊗[k] coinvariants (dualCoact k H)) ≃ₗ[k] Module.Dual k H :=
  coinvEquiv (dualAct k H) (dualCoact k H) dualCoact_coassoc dualCoact_counit dualCoact_compat

/-- The equivalence `H ⊗ (right integrals on H) ≃ H*` on a pure tensor. -/
@[simp]
theorem dualCoinvEquiv_tmul (h : H) (n : coinvariants (dualCoact k H)) (x : H) :
    dualCoinvEquiv k H (h ⊗ₜ[k] n) x = (n : Module.Dual k H) (antipode k h * x) := rfl

end Axioms

end Dual

section Field

/-- In a Hopf algebra over a field, `1 ≠ 0`. -/
theorem one_ne_zero_of_hopfAlgebra (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] :
    (1 : H) ≠ 0 := by
  intro h
  have h1 : counit (R := k) (1 : H) = 1 := Bialgebra.counit_one
  rw [h, map_zero] at h1
  exact zero_ne_one h1

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-! ### Integrals on `H` -/

variable (k H) in
/-- **Larson–Sweedler**: the right integrals on a finite-dimensional Hopf algebra over a field
form a space of dimension one. -/
theorem finrank_coinvariants_dualCoact :
    Module.finrank k (coinvariants (dualCoact k H)) = 1 := by
  have : Module.Free k (coinvariants (dualCoact k H)) :=
    Module.Free.of_divisionRing k (coinvariants (dualCoact k H))
  have h1 := LinearEquiv.finrank_eq (dualCoinvEquiv k H)
  rw [Module.finrank_tensorProduct, Subspace.dual_finrank_eq] at h1
  have h2 : 0 < Module.finrank k H := by
    have : Nontrivial H := ⟨⟨1, 0, one_ne_zero_of_hopfAlgebra k H⟩⟩
    exact Module.finrank_pos
  exact Nat.eq_of_mul_eq_mul_left h2 (by rw [h1, mul_one])

/-- A finite-dimensional Hopf algebra over a field has a nonzero right integral on it: a linear
form `φ ≠ 0` with `∑ φ x₁ • x₂ = φ x • 1` for all `x`. -/
theorem exists_rightIntegralOn_ne_zero :
    ∃ φ : Module.Dual k H, φ ≠ 0 ∧
      ∀ x : H, TensorProduct.lid k H (φ.rTensor H (comul x)) = φ x • (1 : H) := by
  have : Module.Free k (coinvariants (dualCoact k H)) :=
    Module.Free.of_divisionRing k (coinvariants (dualCoact k H))
  obtain ⟨v, hv, -⟩ := (finrank_eq_one_iff' (K := k)
    (V := coinvariants (dualCoact k H))).mp (finrank_coinvariants_dualCoact k H)
  exact ⟨v, fun h => hv (Subtype.ext h), mem_coinvariants_dualCoact.mp v.2⟩

/-- On a finite-dimensional Hopf algebra over a field, every right integral is a scalar multiple
of a given nonzero one. -/
theorem rightIntegralOn_eq_smul {φ ψ : Module.Dual k H} (hφ0 : φ ≠ 0)
    (hφ : ∀ x : H, TensorProduct.lid k H (φ.rTensor H (comul x)) = φ x • (1 : H))
    (hψ : ∀ x : H, TensorProduct.lid k H (ψ.rTensor H (comul x)) = ψ x • (1 : H)) :
    ∃ c : k, ψ = c • φ := by
  set φ' : coinvariants (dualCoact k H) := ⟨φ, mem_coinvariants_dualCoact.mpr hφ⟩
  set ψ' : coinvariants (dualCoact k H) := ⟨ψ, mem_coinvariants_dualCoact.mpr hψ⟩
  have hφ' : φ' ≠ 0 := fun h => hφ0 (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (K := k)
    (V := coinvariants (dualCoact k H)) φ' hφ').mp (finrank_coinvariants_dualCoact k H) ψ'
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- For a nonzero right integral `φ` on a finite-dimensional Hopf algebra `H` over a field, the
map `h ↦ φ (S h * ·)` from `H` to its dual is injective. -/
theorem dualAct_apply_injective {φ : Module.Dual k H} (hφ0 : φ ≠ 0)
    (hφ : ∀ x : H, TensorProduct.lid k H (φ.rTensor H (comul x)) = φ x • (1 : H)) :
    Function.Injective fun h : H => dualAct k H h φ := by
  set φ' : coinvariants (dualCoact k H) := ⟨φ, mem_coinvariants_dualCoact.mpr hφ⟩
  have hφ' : φ' ≠ 0 := fun h => hφ0 (congrArg Subtype.val h)
  have : Module.Free k (coinvariants (dualCoact k H)) :=
    Module.Free.of_divisionRing k (coinvariants (dualCoact k H))
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero k hφ'
  intro a b hab
  have h1 : dualCoinvEquiv k H (a ⊗ₜ[k] φ') = dualCoinvEquiv k H (b ⊗ₜ[k] φ') := hab
  have h2 := congrArg (fun t => TensorProduct.rid k H (g.lTensor H t))
    ((dualCoinvEquiv k H).injective h1)
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h2
  exact smul_right_injective H hg h2

/-- For a nonzero right integral `φ` on a finite-dimensional Hopf algebra `H` over a field, the
map `h ↦ φ (S h * ·)` is a bijection from `H` to its dual. -/
theorem dualAct_apply_bijective {φ : Module.Dual k H} (hφ0 : φ ≠ 0)
    (hφ : ∀ x : H, TensorProduct.lid k H (φ.rTensor H (comul x)) = φ x • (1 : H)) :
    Function.Bijective fun h : H => dualAct k H h φ := by
  have h1 : Function.Injective ((dualAct k H).toLinearMap.flip φ) :=
    dualAct_apply_injective hφ0 hφ
  exact ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp h1⟩

/-! ### The antipode -/

variable (k H) in
/-- The antipode of a finite-dimensional Hopf algebra over a field is injective. -/
theorem antipode_injective : Function.Injective (antipode k : H → H) := by
  obtain ⟨φ, hφ0, hφ⟩ := exists_rightIntegralOn_ne_zero (k := k) (H := H)
  intro a b hab
  apply dualAct_apply_injective hφ0 hφ
  ext x
  simp [hab]

variable (k H) in
/-- **Larson–Sweedler**: the antipode of a finite-dimensional Hopf algebra over a field is
bijective. -/
theorem antipode_bijective : Function.Bijective (antipode k : H → H) :=
  ⟨antipode_injective k H, LinearMap.injective_iff_surjective.mp (antipode_injective k H)⟩

/-- Composing linear forms with the antipode of a finite-dimensional Hopf algebra over a field is
injective. -/
theorem comp_antipode_injective :
    Function.Injective fun φ : Module.Dual k H => φ ∘ₗ antipode k := by
  intro φ ψ h
  ext x
  obtain ⟨y, rfl⟩ := (antipode_bijective k H).2 x
  exact LinearMap.congr_fun h y

/-- If `φ` is a right integral on `H` then `φ ∘ S` is a left integral on `H`:
`∑ φ (S x₂) • x₁ = φ (S x) • 1`. -/
theorem leftIntegralOn_comp_antipode {φ : Module.Dual k H}
    (hφ : ∀ x : H, TensorProduct.lid k H (φ.rTensor H (comul x)) = φ x • (1 : H)) (x : H) :
    TensorProduct.rid k H ((φ ∘ₗ antipode k).lTensor H (comul x)) =
      (φ ∘ₗ antipode k) x • (1 : H) := by
  have key : ∀ t : H ⊗[k] H,
      TensorProduct.lid k H (φ.rTensor H (TensorProduct.map (antipode k) (antipode k)
        (TensorProduct.comm k H H t))) =
      antipode k (TensorProduct.rid k H ((φ ∘ₗ antipode k).lTensor H t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  apply antipode_injective k H
  rw [← key, ← comul_antipode, hφ]
  simp

/-- If `φ` is a left integral on `H` then `φ ∘ S` is a right integral on `H`:
`∑ φ (S x₁) • x₂ = φ (S x) • 1`. -/
theorem rightIntegralOn_comp_antipode {φ : Module.Dual k H}
    (hφ : ∀ x : H, TensorProduct.rid k H (φ.lTensor H (comul x)) = φ x • (1 : H)) (x : H) :
    TensorProduct.lid k H ((φ ∘ₗ antipode k).rTensor H (comul x)) =
      (φ ∘ₗ antipode k) x • (1 : H) := by
  have key : ∀ t : H ⊗[k] H,
      TensorProduct.rid k H (φ.lTensor H (TensorProduct.map (antipode k) (antipode k)
        (TensorProduct.comm k H H t))) =
      antipode k (TensorProduct.lid k H ((φ ∘ₗ antipode k).rTensor H t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  apply antipode_injective k H
  rw [← key, ← comul_antipode, hφ]
  simp

/-- A finite-dimensional Hopf algebra over a field has a nonzero left integral on it: a linear
form `φ ≠ 0` with `∑ φ x₂ • x₁ = φ x • 1` for all `x`. -/
theorem exists_leftIntegralOn_ne_zero :
    ∃ φ : Module.Dual k H, φ ≠ 0 ∧
      ∀ x : H, TensorProduct.rid k H (φ.lTensor H (comul x)) = φ x • (1 : H) := by
  obtain ⟨φ, hφ0, hφ⟩ := exists_rightIntegralOn_ne_zero (k := k) (H := H)
  refine ⟨φ ∘ₗ antipode k, fun h => hφ0 ?_, leftIntegralOn_comp_antipode hφ⟩
  exact comp_antipode_injective (by simpa using h)

/-- On a finite-dimensional Hopf algebra over a field, every left integral is a scalar multiple
of a given nonzero one. -/
theorem leftIntegralOn_eq_smul {φ ψ : Module.Dual k H} (hφ0 : φ ≠ 0)
    (hφ : ∀ x : H, TensorProduct.rid k H (φ.lTensor H (comul x)) = φ x • (1 : H))
    (hψ : ∀ x : H, TensorProduct.rid k H (ψ.lTensor H (comul x)) = ψ x • (1 : H)) :
    ∃ c : k, ψ = c • φ := by
  have h0 : φ ∘ₗ antipode k ≠ 0 := fun h => hφ0 (comp_antipode_injective (by simpa using h))
  obtain ⟨c, hc⟩ := rightIntegralOn_eq_smul h0 (rightIntegralOn_comp_antipode hφ)
    (rightIntegralOn_comp_antipode hψ)
  refine ⟨c, comp_antipode_injective ?_⟩
  change ψ ∘ₗ antipode k = (c • φ) ∘ₗ antipode k
  rw [hc, LinearMap.smul_comp]

/-! ### Integrals in `H` -/

/-- The antipode of a finite-dimensional Hopf algebra over a field sends left integrals in `H`
to right integrals in `H`. -/
theorem rightIntegral_antipode {Λ : H} (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ) (x : H) :
    antipode k Λ * x = counit (R := k) x • antipode k Λ := by
  obtain ⟨y, rfl⟩ := (antipode_bijective k H).2 x
  rw [← antipode_mul_antidistrib, hΛ, map_smul, counit_antipode]

/-- The antipode of a finite-dimensional Hopf algebra over a field sends right integrals in `H`
to left integrals in `H`. -/
theorem leftIntegral_antipode {Λ : H} (hΛ : ∀ x : H, Λ * x = counit (R := k) x • Λ) (x : H) :
    x * antipode k Λ = counit (R := k) x • antipode k Λ := by
  obtain ⟨y, rfl⟩ := (antipode_bijective k H).2 x
  rw [← antipode_mul_antidistrib, hΛ, map_smul, counit_antipode]

/-- For a nonzero right integral `φ` on a finite-dimensional Hopf algebra `H` over a field there
is a left integral `Λ` in `H` with `φ (S Λ) = 1`, and every left integral `Λ'` in `H` is the
multiple `φ (S Λ') • Λ` of it. -/
theorem exists_leftIntegral_of_rightIntegralOn {φ : Module.Dual k H} (hφ0 : φ ≠ 0)
    (hφ : ∀ x : H, TensorProduct.lid k H (φ.rTensor H (comul x)) = φ x • (1 : H)) :
    ∃ Λ : H, (∀ x : H, x * Λ = counit (R := k) x • Λ) ∧ φ (antipode k Λ) = 1 ∧
      ∀ Λ' : H, (∀ x : H, x * Λ' = counit (R := k) x • Λ') → Λ' = φ (antipode k Λ') • Λ := by
  have hbij := dualAct_apply_bijective hφ0 hφ
  obtain ⟨Λ, hΛ⟩ := hbij.2 counit
  have hΛ' : ∀ y : H, φ (antipode k Λ * y) = counit (R := k) y := fun y =>
    LinearMap.congr_fun hΛ y
  refine ⟨Λ, ?_, ?_, ?_⟩
  · intro x
    apply hbij.1
    ext y
    simp only [dualAct_apply, map_smul, LinearMap.smul_apply, antipode_mul_antidistrib,
      mul_assoc, hΛ', Bialgebra.counit_mul, counit_antipode, smul_eq_mul]
  · simpa using hΛ' 1
  · intro Λ₁ hΛ₁
    apply hbij.1
    ext y
    simp only [dualAct_apply, map_smul, LinearMap.smul_apply, hΛ', rightIntegral_antipode hΛ₁,
      smul_eq_mul, mul_comm]

/-- A finite-dimensional Hopf algebra `H` over a field has a nonzero left integral in it: an
element `Λ ≠ 0` with `x * Λ = ε x • Λ` for all `x`. -/
theorem exists_leftIntegral_ne_zero :
    ∃ Λ : H, Λ ≠ 0 ∧ ∀ x : H, x * Λ = counit (R := k) x • Λ := by
  obtain ⟨φ, hφ0, hφ⟩ := exists_rightIntegralOn_ne_zero (k := k) (H := H)
  obtain ⟨Λ, hΛ, h1, -⟩ := exists_leftIntegral_of_rightIntegralOn hφ0 hφ
  refine ⟨Λ, ?_, hΛ⟩
  rintro rfl
  simp at h1

/-- In a finite-dimensional Hopf algebra over a field, every left integral is a scalar multiple
of a given nonzero one. -/
theorem leftIntegral_eq_smul {Λ Λ' : H} (hΛ0 : Λ ≠ 0)
    (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ)
    (hΛ' : ∀ x : H, x * Λ' = counit (R := k) x • Λ') : ∃ c : k, Λ' = c • Λ := by
  obtain ⟨φ, hφ0, hφ⟩ := exists_rightIntegralOn_ne_zero (k := k) (H := H)
  obtain ⟨Λ₀, -, -, huniq⟩ := exists_leftIntegral_of_rightIntegralOn hφ0 hφ
  have h1 := huniq Λ hΛ
  have h2 := huniq Λ' hΛ'
  have hc : φ (antipode k Λ) ≠ 0 := by
    intro h
    rw [h, zero_smul] at h1
    exact hΛ0 h1
  have h3 : Λ₀ = (φ (antipode k Λ))⁻¹ • Λ := by
    rw [eq_inv_smul_iff₀ hc]
    exact h1.symm
  refine ⟨φ (antipode k Λ') * (φ (antipode k Λ))⁻¹, ?_⟩
  calc Λ' = φ (antipode k Λ') • Λ₀ := h2
    _ = φ (antipode k Λ') • (φ (antipode k Λ))⁻¹ • Λ := by rw [← h3]
    _ = (φ (antipode k Λ') * (φ (antipode k Λ))⁻¹) • Λ := by rw [smul_smul]

/-- A finite-dimensional Hopf algebra `H` over a field has a nonzero right integral in it: an
element `Λ ≠ 0` with `Λ * x = ε x • Λ` for all `x`. -/
theorem exists_rightIntegral_ne_zero :
    ∃ Λ : H, Λ ≠ 0 ∧ ∀ x : H, Λ * x = counit (R := k) x • Λ := by
  obtain ⟨Λ₀, h0, hΛ₀⟩ := exists_leftIntegral_ne_zero (k := k) (H := H)
  refine ⟨antipode k Λ₀, fun h => h0 (antipode_injective k H ?_), rightIntegral_antipode hΛ₀⟩
  rw [h, map_zero]

/-- In a finite-dimensional Hopf algebra over a field, every right integral is a scalar multiple
of a given nonzero one. -/
theorem rightIntegral_eq_smul {Λ Λ' : H} (hΛ0 : Λ ≠ 0)
    (hΛ : ∀ x : H, Λ * x = counit (R := k) x • Λ)
    (hΛ' : ∀ x : H, Λ' * x = counit (R := k) x • Λ') : ∃ c : k, Λ' = c • Λ := by
  have h0 : antipode k Λ ≠ 0 := fun h => hΛ0 (antipode_injective k H (by rw [h, map_zero]))
  obtain ⟨c, hc⟩ := leftIntegral_eq_smul h0 (leftIntegral_antipode hΛ) (leftIntegral_antipode hΛ')
  exact ⟨c, antipode_injective k H (by rw [hc, map_smul])⟩

/-! ### Pairing integrals on `H` with integrals in `H` -/

/-- On a finite-dimensional Hopf algebra over a field, a nonzero right integral on `H` does not
vanish on a nonzero right integral in `H`. -/
theorem rightIntegralOn_apply_rightIntegral_ne_zero {φ : Module.Dual k H} {Λ : H} (hφ0 : φ ≠ 0)
    (hφ : ∀ x : H, TensorProduct.lid k H (φ.rTensor H (comul x)) = φ x • (1 : H)) (hΛ0 : Λ ≠ 0)
    (hΛ : ∀ x : H, Λ * x = counit (R := k) x • Λ) : φ Λ ≠ 0 := by
  obtain ⟨Λ₁, h2, h1, -⟩ := exists_leftIntegral_of_rightIntegralOn hφ0 hφ
  obtain ⟨c, hc⟩ := rightIntegral_eq_smul hΛ0 hΛ (rightIntegral_antipode h2)
  intro h5
  rw [hc, map_smul, h5, smul_zero] at h1
  exact zero_ne_one h1

/-- On a finite-dimensional Hopf algebra over a field, a nonzero left integral on `H` does not
vanish on a nonzero left integral in `H`. -/
theorem leftIntegralOn_apply_leftIntegral_ne_zero {φ : Module.Dual k H} {Λ : H} (hφ0 : φ ≠ 0)
    (hφ : ∀ x : H, TensorProduct.rid k H (φ.lTensor H (comul x)) = φ x • (1 : H)) (hΛ0 : Λ ≠ 0)
    (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ) : φ Λ ≠ 0 := by
  obtain ⟨Λ₁, rfl⟩ := (antipode_bijective k H).2 Λ
  have h1 : ∀ x : H, Λ₁ * x = counit (R := k) x • Λ₁ := by
    intro x
    apply antipode_injective k H
    rw [antipode_mul_antidistrib, hΛ, map_smul, counit_antipode]
  have h2 : Λ₁ ≠ 0 := by
    rintro rfl
    exact hΛ0 (map_zero _)
  have h3 : φ ∘ₗ antipode k ≠ 0 := fun h => hφ0 (comp_antipode_injective (by simpa using h))
  exact rightIntegralOn_apply_rightIntegral_ne_zero (φ := φ ∘ₗ antipode k) (Λ := Λ₁) h3
    (rightIntegralOn_comp_antipode hφ) h2 h1

/-! ### The Frobenius form of a right integral -/

/-- For a nonzero right integral `φ` on a finite-dimensional Hopf algebra `H` over a field, the
map `h ↦ φ (h * ·)` is a bijection from `H` to its dual: `H` is a Frobenius algebra. -/
theorem mulLeft_apply_bijective {φ : Module.Dual k H} (hφ0 : φ ≠ 0)
    (hφ : ∀ x : H, TensorProduct.lid k H (φ.rTensor H (comul x)) = φ x • (1 : H)) :
    Function.Bijective ((LinearMap.mul k H).compr₂ φ) := by
  have h1 : (fun h : H => dualAct k H h φ) = (LinearMap.mul k H).compr₂ φ ∘ antipode k := by
    funext h
    ext x
    simp
  have h2 := dualAct_apply_bijective hφ0 hφ
  rw [h1] at h2
  exact (Function.Bijective.of_comp_iff _ (antipode_bijective k H)).mp h2

/-- For a nonzero right integral `φ` on a finite-dimensional Hopf algebra `H` over a field, the
map `h ↦ φ (· * h)` is a bijection from `H` to its dual. -/
theorem mulRight_apply_bijective {φ : Module.Dual k H} (hφ0 : φ ≠ 0)
    (hφ : ∀ x : H, TensorProduct.lid k H (φ.rTensor H (comul x)) = φ x • (1 : H)) :
    Function.Bijective ((LinearMap.mul k H).compr₂ φ).flip :=
  LinearMap.flip_bijective_iff₁.mpr (mulLeft_apply_bijective hφ0 hφ)

/-- For a nonzero right integral `φ` on a finite-dimensional Hopf algebra `H` over a field there
is a left integral `Λ` in `H` with `φ Λ = 1`; it satisfies `φ (x * Λ) = ε x` for all `x`. -/
theorem exists_leftIntegral_apply_eq_one {φ : Module.Dual k H} (hφ0 : φ ≠ 0)
    (hφ : ∀ x : H, TensorProduct.lid k H (φ.rTensor H (comul x)) = φ x • (1 : H)) :
    ∃ Λ : H, (∀ x : H, x * Λ = counit (R := k) x • Λ) ∧ φ Λ = 1 := by
  have hbij := mulRight_apply_bijective hφ0 hφ
  obtain ⟨Λ, hΛ⟩ := hbij.2 counit
  have hΛ' : ∀ y : H, φ (y * Λ) = counit (R := k) y := fun y => LinearMap.congr_fun hΛ y
  refine ⟨Λ, ?_, ?_⟩
  · intro x
    apply hbij.1
    ext y
    change φ (y * (x * Λ)) = φ (y * (counit (R := k) x • Λ))
    rw [← mul_assoc, hΛ', mul_smul_comm, map_smul, hΛ', Bialgebra.counit_mul, smul_eq_mul,
      mul_comm]
  · simpa using hΛ' 1

/-- On a finite-dimensional Hopf algebra over a field, a nonzero right integral on `H` does not
vanish on a nonzero left integral in `H`. -/
theorem rightIntegralOn_apply_leftIntegral_ne_zero {φ : Module.Dual k H} {Λ : H} (hφ0 : φ ≠ 0)
    (hφ : ∀ x : H, TensorProduct.lid k H (φ.rTensor H (comul x)) = φ x • (1 : H)) (hΛ0 : Λ ≠ 0)
    (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ) : φ Λ ≠ 0 := by
  obtain ⟨Λ₁, h2, h1⟩ := exists_leftIntegral_apply_eq_one hφ0 hφ
  obtain ⟨c, hc⟩ := leftIntegral_eq_smul hΛ0 hΛ h2
  intro h5
  rw [hc, map_smul, h5, smul_zero] at h1
  exact zero_ne_one h1

/-- On a finite-dimensional Hopf algebra over a field, a nonzero left integral on `H` does not
vanish on a nonzero right integral in `H`. -/
theorem leftIntegralOn_apply_rightIntegral_ne_zero {φ : Module.Dual k H} {Λ : H} (hφ0 : φ ≠ 0)
    (hφ : ∀ x : H, TensorProduct.rid k H (φ.lTensor H (comul x)) = φ x • (1 : H)) (hΛ0 : Λ ≠ 0)
    (hΛ : ∀ x : H, Λ * x = counit (R := k) x • Λ) : φ Λ ≠ 0 := by
  obtain ⟨Λ₁, rfl⟩ := (antipode_bijective k H).2 Λ
  have h1 : ∀ x : H, x * Λ₁ = counit (R := k) x • Λ₁ := by
    intro x
    apply antipode_injective k H
    rw [antipode_mul_antidistrib, hΛ, map_smul, counit_antipode]
  have h2 : Λ₁ ≠ 0 := by
    rintro rfl
    exact hΛ0 (map_zero _)
  have h3 : φ ∘ₗ antipode k ≠ 0 := fun h => hφ0 (comp_antipode_injective (by simpa using h))
  exact rightIntegralOn_apply_leftIntegral_ne_zero (φ := φ ∘ₗ antipode k) (Λ := Λ₁) h3
    (rightIntegralOn_comp_antipode hφ) h2 h1

/-! ### The distinguished character -/

/-- In a finite-dimensional Hopf algebra `H` over a field, a nonzero left integral `Λ` spans a
two-sided ideal: there is an algebra homomorphism `α : H → k`, the distinguished character (or
modular function) of `H`, with `Λ * x = α x • Λ` for all `x`. -/
theorem exists_algHom_leftIntegral_mul {Λ : H} (hΛ0 : Λ ≠ 0)
    (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ) :
    ∃ α : H →ₐ[k] k, ∀ x : H, Λ * x = α x • Λ := by
  obtain ⟨φ, hφ0, hφ⟩ := exists_rightIntegralOn_ne_zero (k := k) (H := H)
  have hc := rightIntegralOn_apply_leftIntegral_ne_zero hφ0 hφ hΛ0 hΛ
  have key : ∀ x : H, Λ * x = ((φ Λ)⁻¹ * φ (Λ * x)) • Λ := by
    intro x
    obtain ⟨c, hc'⟩ := leftIntegral_eq_smul (Λ' := Λ * x) hΛ0 hΛ
      (fun y => by rw [← mul_assoc, hΛ, smul_mul_assoc])
    rw [hc', map_smul, smul_eq_mul, mul_comm c, inv_mul_cancel_left₀ hc]
  have hinj : Function.Injective fun c : k => c • Λ := smul_left_injective k hΛ0
  refine ⟨AlgHom.ofLinearMap ((φ Λ)⁻¹ • (φ ∘ₗ LinearMap.mulLeft k Λ)) ?_ ?_, key⟩
  · simp [inv_mul_cancel₀ hc]
  · intro x y
    apply hinj
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, smul_eq_mul]
    calc ((φ Λ)⁻¹ * φ (Λ * (x * y))) • Λ = Λ * x * y := by rw [← key, mul_assoc]
      _ = ((φ Λ)⁻¹ * φ (Λ * x)) • (Λ * y) := by rw [← smul_mul_assoc, ← key]
      _ = ((φ Λ)⁻¹ * φ (Λ * x)) • ((φ Λ)⁻¹ * φ (Λ * y)) • Λ := by rw [← key]
      _ = _ := by rw [smul_smul]

/-- The distinguished character of a finite-dimensional Hopf algebra over a field does not
depend on the nonzero left integral used to define it. -/
theorem algHom_leftIntegral_mul_unique {Λ Λ' : H} (hΛ0 : Λ ≠ 0) (hΛ'0 : Λ' ≠ 0)
    (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ)
    (hΛ' : ∀ x : H, x * Λ' = counit (R := k) x • Λ') {α α' : H →ₐ[k] k}
    (hα : ∀ x : H, Λ * x = α x • Λ) (hα' : ∀ x : H, Λ' * x = α' x • Λ') : α = α' := by
  obtain ⟨c, rfl⟩ := leftIntegral_eq_smul hΛ0 hΛ hΛ'
  ext x
  have h1 := hα' x
  rw [smul_mul_assoc, hα, smul_smul, smul_smul, mul_comm] at h1
  have hc : c ≠ 0 := by
    rintro rfl
    exact hΛ'0 (zero_smul _ _)
  exact mul_right_cancel₀ hc (smul_left_injective k hΛ0 h1)

/-- In a finite-dimensional Hopf algebra over a field, as soon as one nonzero left integral is a
right integral, every left integral is a right integral. -/
theorem rightIntegral_of_leftIntegral {Λ₀ Λ : H} (h0 : Λ₀ ≠ 0)
    (hl₀ : ∀ x : H, x * Λ₀ = counit (R := k) x • Λ₀)
    (hr₀ : ∀ x : H, Λ₀ * x = counit (R := k) x • Λ₀)
    (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ) (x : H) :
    Λ * x = counit (R := k) x • Λ := by
  obtain ⟨c, rfl⟩ := leftIntegral_eq_smul h0 hl₀ hΛ
  rw [smul_mul_assoc, hr₀, smul_comm]

/-- In a finite-dimensional Hopf algebra over a field, as soon as one nonzero right integral is a
left integral, every right integral is a left integral. -/
theorem leftIntegral_of_rightIntegral {Λ₀ Λ : H} (h0 : Λ₀ ≠ 0)
    (hl₀ : ∀ x : H, x * Λ₀ = counit (R := k) x • Λ₀)
    (hr₀ : ∀ x : H, Λ₀ * x = counit (R := k) x • Λ₀)
    (hΛ : ∀ x : H, Λ * x = counit (R := k) x • Λ) (x : H) :
    x * Λ = counit (R := k) x • Λ := by
  obtain ⟨c, rfl⟩ := rightIntegral_eq_smul h0 hr₀ hΛ
  rw [mul_smul_comm, hl₀, smul_comm]

end Field

end Hopf
