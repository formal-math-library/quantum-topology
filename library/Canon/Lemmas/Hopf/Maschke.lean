/-
Semisimplicity of Hopf algebras: Maschke's theorem (a Hopf algebra over a field is a semisimple
ring exactly when it has a left integral of counit `1`), the integrals of a finite free Hopf
algebra given by traces, and Radford's trace formula.
-/
import Canon.Lemmas.Frobenius.TensorSquare
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.Hopf.LarsonSweedler
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Maschke's theorem for Hopf algebras, and integrals from traces

Let `H` be a Hopf algebra over a commutative ring `k`, with coproduct `Δ a = ∑ a₁ ⊗ a₂`, counit
`ε` and antipode `S`. A left integral in `H` is an element `Λ` with `x * Λ = ε x • Λ` for all
`x`; a left integral on `H` is a linear form `φ` with `∑ x₁ φ(x₂) = φ(x) 1` for all `x`, and a
right integral on `H` one with `∑ φ(x₁) x₂ = φ(x) 1`. Everything here is stated in Mathlib's
vocabulary.

## Maschke's theorem

* `Hopf.tmul_one_mul_lTensor_antipode_comul`: for a left integral `Λ`, the tensor
  `u = ∑ Λ₁ ⊗ S Λ₂` of `H ⊗ H` satisfies `(h ⊗ 1) * u = u * (1 ⊗ h)` for all `h`.
* `Hopf.mul'_lTensor_antipode_comul`: the product `∑ Λ₁ * S Λ₂` of its legs is `ε Λ • 1`.
* `Hopf.exists_linear_retraction_of_integral`: if `ε Λ = 1`, an `H`-submodule that is the image
  of a `k`-linear projection is the image of an `H`-linear one;
  `Hopf.exists_rep_projection_of_integral` says the same for a representation `ρ : H → End V`
  and a subspace stable under `ρ`.
* `Hopf.isSemisimpleModule_of_integral`, `Hopf.isSemisimpleRing_of_integral`: over a field, if
  `ε Λ = 1` then every `H`-module is semisimple and `H` is a semisimple ring.
* `Hopf.exists_left_integral_of_isSemisimpleRing`, `Hopf.exists_integral_of_isSemisimpleRing`:
  conversely a semisimple ring with an algebra homomorphism `ε` to `k` has a left integral, and
  even a two-sided one, with `ε Λ = 1`; its left and right integrals coincide.
* `Hopf.isSemisimpleRing_iff_exists_integral`: a Hopf algebra over a field is a semisimple ring
  if and only if it has a left integral of counit `1`.

For the group algebra of a finite group `G` and `Λ = |G|⁻¹ ∑ g` this is Maschke's theorem.

## Integrals from traces

Let `H` be finite and free as a `k`-module, and write `L_x` for the left multiplication by `x`.

* `Hopf.evalLeft φ`: the endomorphism `a ↦ ∑ φ(a₁) a₂` of `H`, for a linear form `φ`.
* `Hopf.traceElement k H`: the element `Λ` of `H` with `φ Λ = tr (evalLeft φ ∘ S²)` for all
  linear forms `φ` (`Hopf.apply_traceElement`).
* `Hopf.mul_traceElement`: if `S` is surjective, `x * Λ = ε x • Λ` for all `x`, so `Λ` is a left
  integral in `H`; `Hopf.counit_traceElement`: `ε Λ = tr (S²)`.
* `Hopf.traceFunctional k H`: the linear form `x ↦ tr (L_x ∘ S²)` on `H`.
* `Hopf.rid_lTensor_traceFunctional_comul`: if `S` is bijective, `∑ x₁ λ(x₂) = λ(x) 1` for the
  trace functional `λ`, so `λ` is a left integral on `H`; `Hopf.traceFunctional_one`:
  `λ 1 = tr (S²)`.

When `S² = id` the trace element has counit `dim H` and the trace functional is `x ↦ tr (L_x)`,
with value `dim H` at `1`. For the group algebra of a finite group `G` the trace element is the
sum of the elements of `G` and the trace functional is `|G|` times the coefficient of the unit.

The proofs use the cyclicity of the trace. For the trace element: conjugating `evalLeft φ` by
the left multiplications by the legs of `h` gives `evalLeft (φ (S h ·))`, and `X ↦ tr (X ∘ S²)`
is invariant under this conjugation. For the trace functional: with a basis `bⱼ` of `H`, the
left multiplication by `∑ g(S x₁) x₂` is `∑ⱼ evalLeft (bʲ ∘ S) ∘ L_x ∘ evalLeft (g (· bⱼ))`,
while `∑ⱼ evalLeft (g (· bⱼ)) ∘ S² ∘ evalLeft (bʲ ∘ S) = g(1) S²`.

## Radford's trace formula

Let `k` be a field and `H` finite-dimensional; then `S` is bijective (Larson–Sweedler) and the
integrals form lines.

* `Hopf.trace_antipode_sq_mul_apply`: `tr (S²) * φ Λ = ε Λ * φ 1` for a left integral `Λ` in `H`
  and a right integral `φ` on `H`; `Hopf.trace_antipode_sq_mul_apply'`: the same for a right
  integral in `H` and a left integral on `H`.
* `Hopf.trace_antipode_sq_ne_zero_iff`: `tr (S²) ≠ 0` if and only if `H` is a semisimple ring
  and some left integral on `H` takes the value `1` at `1` (Larson–Radford).
* `Hopf.isSemisimpleRing_iff_counit_ne_zero`: `H` is a semisimple ring if and only if
  `ε Λ ≠ 0` for a non-zero left integral `Λ`.

## Involutory Hopf algebras

If moreover `S (S x) = x` for all `x` and `dim H` is non-zero in `k`:

* `Hopf.isSemisimpleRing_of_involutive`: `H` is a semisimple ring.
* `Hopf.exists_integral_pair_of_involutive`: there are a two-sided integral `Λ` in `H` and a
  two-sided integral `φ` on `H` with `ε Λ = 1`, `φ 1 = dim H` and `φ Λ = 1`.
* `Hopf.finrank_mul_apply_of_involutive`: `dim H * φ Λ = ε Λ * φ 1` for every left integral `Λ`
  in `H` and right integral `φ` on `H` (this needs no hypothesis on `dim H`).
-/

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace Hopf

section Casimir

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- `(id ⊗ S) ((x ⊗ y) * w) = (x ⊗ 1) * (id ⊗ S) w * (1 ⊗ S y)` in `H ⊗ H`. -/
theorem lTensor_antipode_tmul_mul (x y : H) (w : H ⊗[k] H) :
    (antipode k).lTensor H ((x ⊗ₜ[k] y) * w) =
      (x ⊗ₜ[k] (1 : H)) * (antipode k).lTensor H w * ((1 : H) ⊗ₜ[k] antipode k y) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [antipode_mul_antidistrib]
  | add w₁ w₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂, add_mul]

/-- For a left integral `Λ` in a Hopf algebra, the tensor `u = ∑ Λ₁ ⊗ S Λ₂` satisfies
`(h ⊗ 1) * u = u * (1 ⊗ h)` for every `h`. -/
theorem tmul_one_mul_lTensor_antipode_comul {Λ : H}
    (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ) (h : H) :
    (h ⊗ₜ[k] (1 : H)) * (antipode k).lTensor H (comul Λ) =
      (antipode k).lTensor H (comul Λ) * ((1 : H) ⊗ₜ[k] h) := by
  set u : H ⊗[k] H := (antipode k).lTensor H (comul Λ) with hu
  let a : H →ₗ[k] H ⊗[k] H := LinearMap.mulRight k u ∘ₗ
    (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H).toLinearMap
  let c : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeRight
  let e : H →ₗ[k] H ⊗[k] H := LinearMap.toSpanSingleton k _ u ∘ₗ counit
  have hbc : toConv (c.toLinearMap ∘ₗ antipode k) * toConv c.toLinearMap = 1 :=
    toConv_comp_antipode_mul c
  have hab : toConv a * toConv (c.toLinearMap ∘ₗ antipode k) = toConv e := by
    ext x
    rw [(ℛ k x).convMul_apply]
    have h1 := lTensor_antipode_tmul_mul (k := k) (H := H)
    have h2 : (antipode k).lTensor H (comul (R := k) (x * Λ)) = counit (R := k) x • u := by
      rw [hΛ x, map_smul, map_smul]
    rw [Bialgebra.comul_mul, ← (ℛ k x).eq, Finset.sum_mul, map_sum] at h2
    simp only [h1] at h2
    simpa [a, c, e] using h2
  have hac : toConv a = toConv e * toConv c.toLinearMap := by
    rw [← hab, mul_assoc, hbc, mul_one]
  have h3 := congrArg (fun f => f.ofConv h) hac
  rw [(ℛ k h).convMul_apply] at h3
  have h4 : ∀ i ∈ (ℛ k h).index, e ((ℛ k h).left i) * c.toLinearMap ((ℛ k h).right i) =
      u * ((1 : H) ⊗ₜ[k] (counit (R := k) ((ℛ k h).left i) • (ℛ k h).right i)) := by
    intro i _
    simp [e, c]
  rw [Finset.sum_congr rfl h4, ← Finset.mul_sum, ← tmul_sum, sum_counit_smul] at h3
  simpa [a] using h3

/-- For any `Λ` in a Hopf algebra, the tensor `u = ∑ Λ₁ ⊗ S Λ₂` multiplies to `ε Λ • 1`. -/
theorem mul'_lTensor_antipode_comul (Λ : H) :
    LinearMap.mul' k H ((antipode k).lTensor H (comul Λ)) = counit (R := k) Λ • (1 : H) := by
  rw [mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one]

/-- A Hopf algebra with a left integral of counit `1` is a separable algebra: the tensor
`u = ∑ Λ₁ ⊗ S Λ₂` satisfies `(w ⊗ 1) * u = u * (1 ⊗ w)` for all `w` and multiplies to `1`. -/
theorem exists_central_tensor_of_integral {Λ : H}
    (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ) (h1 : counit (R := k) Λ = 1) :
    ∃ u : H ⊗[k] H, (∀ w : H, (w ⊗ₜ[k] (1 : H)) * u = u * ((1 : H) ⊗ₜ[k] w)) ∧
      LinearMap.mul' k H u = 1 :=
  ⟨_, tmul_one_mul_lTensor_antipode_comul hΛ, by
    rw [mul'_lTensor_antipode_comul, h1, one_smul]⟩

/-- **Maschke's theorem for Hopf algebras**, relative form. Let the Hopf algebra `H` over `k`
have a left integral `Λ` of counit `1`, and let `N` be an `H`-submodule of an `H`-module `M`.
If `N` is the image of a `k`-linear projection `p` of `M`, then `M` has an `H`-linear
retraction onto `N`. -/
theorem exists_linear_retraction_of_integral {Λ : H}
    (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ) (h1 : counit (R := k) Λ = 1)
    {M : Type*} [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M]
    (N : Submodule H M) (p : Module.End k M) (hpN : ∀ m, p m ∈ N) (hp : ∀ n ∈ N, p n = n) :
    ∃ f : M →ₗ[H] N, ∀ n : N, f n = n := by
  obtain ⟨u, hu, hu1⟩ := exists_central_tensor_of_integral hΛ h1
  exact Frobenius.exists_linear_retraction hu hu1 N p hpN hp

end Casimir

section Representation

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- **Maschke's theorem for Hopf algebras**, for a representation `ρ : H → End V`. Let `H` have
a left integral `Λ` of counit `1` and let `W` be a subspace of `V` stable under `ρ`. If `W` is
the image of a `k`-linear projection `π` of `V`, it is the image of a projection that commutes
with `ρ a` for every `a`. -/
theorem exists_rep_projection_of_integral {Λ : H}
    (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ) (h1 : counit (R := k) Λ = 1)
    {V : Type*} [AddCommGroup V] [Module k V] (ρ : H →ₐ[k] Module.End k V) (W : Submodule k V)
    (hW : ∀ a : H, ∀ w ∈ W, ρ a w ∈ W) (π : Module.End k V) (hπW : ∀ v, π v ∈ W)
    (hπ : ∀ w ∈ W, π w = w) :
    ∃ p : Module.End k V, (∀ a : H, p ∘ₗ ρ a = ρ a ∘ₗ p) ∧ (∀ v, p v ∈ W) ∧
      ∀ w ∈ W, p w = w := by
  let _ : Module H V := Module.compHom V (ρ : H →+* Module.End k V)
  have hsmul : ∀ (a : H) (v : V), a • v = ρ a v := fun _ _ => rfl
  have : IsScalarTower k H V := ⟨fun c a v => by
    rw [hsmul, hsmul, map_smul, LinearMap.smul_apply]⟩
  let N : Submodule H V :=
    { carrier := W
      add_mem' := W.add_mem
      zero_mem' := W.zero_mem
      smul_mem' := fun a w hw => hW a w hw }
  obtain ⟨f, hf⟩ := exists_linear_retraction_of_integral hΛ h1 N π hπW hπ
  refine ⟨(N.subtype ∘ₗ f).restrictScalars k, fun a => ?_, fun v => (f v).2, fun w hw => ?_⟩
  · ext v
    change N.subtype (f (a • v)) = a • N.subtype (f v)
    rw [map_smul, map_smul]
  · exact congrArg Subtype.val (hf ⟨w, hw⟩)

/-- **Maschke's theorem for Hopf algebras**, for a representation `ρ : H → End V` over a field:
if `H` has a left integral of counit `1`, every subspace of `V` stable under `ρ` is the image of
a projection that commutes with `ρ a` for every `a`. -/
theorem exists_rep_projection_of_integral_of_field {k H : Type*} [Field k] [Ring H]
    [HopfAlgebra k H] {Λ : H} (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ)
    (h1 : counit (R := k) Λ = 1) {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : H →ₐ[k] Module.End k V) (W : Submodule k V) (hW : ∀ a : H, ∀ w ∈ W, ρ a w ∈ W) :
    ∃ p : Module.End k V, (∀ a : H, p ∘ₗ ρ a = ρ a ∘ₗ p) ∧ (∀ v, p v ∈ W) ∧
      ∀ w ∈ W, p w = w := by
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl W
  refine exists_rep_projection_of_integral hΛ h1 ρ W hW (W.projection Q hQ) (fun v => ?_)
    (fun w hw => ?_)
  · rw [← Submodule.coe_projectionOnto_apply]
    exact (W.projectionOnto Q hQ v).2
  · rw [← Submodule.coe_projectionOnto_apply,
      Submodule.projectionOnto_apply_of_mem_left hQ (x := w) hw]

end Representation

section Field

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- **Maschke's theorem for Hopf algebras.** If a Hopf algebra `H` over a field has a left
integral of counit `1`, every `H`-module is semisimple. -/
theorem isSemisimpleModule_of_integral {Λ : H}
    (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ) (h1 : counit (R := k) Λ = 1)
    (M : Type*) [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M] :
    IsSemisimpleModule H M := by
  obtain ⟨u, hu, hu1⟩ := exists_central_tensor_of_integral hΛ h1
  exact Frobenius.isSemisimpleModule_of_central hu hu1

/-- **Maschke's theorem for Hopf algebras.** A Hopf algebra over a field with a left integral
of counit `1` is a semisimple ring. -/
theorem isSemisimpleRing_of_integral {Λ : H}
    (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ) (h1 : counit (R := k) Λ = 1) :
    IsSemisimpleRing H :=
  isSemisimpleModule_of_integral hΛ h1 H

/-- A Hopf algebra over a field with a left integral of non-zero counit is a semisimple
ring. -/
theorem isSemisimpleRing_of_integral_of_counit_ne_zero {Λ : H}
    (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ) (h0 : counit (R := k) Λ ≠ 0) :
    IsSemisimpleRing H := by
  refine isSemisimpleRing_of_integral (k := k) (Λ := (counit (R := k) Λ)⁻¹ • Λ) (fun x => ?_) ?_
  · rw [mul_smul_comm, hΛ x, smul_comm]
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h0]

end Field

section Augmented

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- A semisimple ring `A` with an algebra homomorphism `ε : A → k` has a left integral of
counit `1`: an element `Λ` with `x * Λ = ε x • Λ` for all `x` and `ε Λ = 1`. It spans a
complement of the kernel of `ε` among the left ideals. -/
theorem exists_left_integral_of_isSemisimpleRing [IsSemisimpleRing A] (ε : A →ₐ[k] k) :
    ∃ Λ : A, (∀ x : A, x * Λ = ε x • Λ) ∧ ε Λ = 1 := by
  obtain ⟨I, hI⟩ := exists_isCompl (RingHom.ker (ε : A →+* k) : Ideal A)
  obtain ⟨n, hn, Λ, hΛ, h1⟩ := Submodule.mem_sup.1
    (hI.sup_eq_top ▸ Submodule.mem_top : (1 : A) ∈ RingHom.ker (ε : A →+* k) ⊔ I)
  have hn0 : ε n = 0 := hn
  have hε : ε Λ = 1 := by
    have := congrArg ε h1
    rwa [map_add, hn0, zero_add, map_one] at this
  refine ⟨Λ, fun x => ?_, hε⟩
  have hmem : x * Λ - ε x • Λ ∈ (RingHom.ker (ε : A →+* k) ⊓ I : Ideal A) := by
    refine ⟨?_, ?_⟩
    · change ε (x * Λ - ε x • Λ) = 0
      rw [map_sub, map_mul, map_smul, hε, smul_eq_mul, sub_self]
    · refine I.sub_mem (I.mul_mem_left x hΛ) ?_
      rw [← algebraMap_smul A (ε x) Λ]
      exact I.smul_mem _ hΛ
  rw [hI.inf_eq_bot] at hmem
  exact sub_eq_zero.1 hmem

/-- A semisimple ring `A` with an algebra homomorphism `ε : A → k` has a right integral of
counit `1`: an element `Λ` with `Λ * x = ε x • Λ` for all `x` and `ε Λ = 1`. -/
theorem exists_right_integral_of_isSemisimpleRing [IsSemisimpleRing A] (ε : A →ₐ[k] k) :
    ∃ Λ : A, (∀ x : A, Λ * x = ε x • Λ) ∧ ε Λ = 1 := by
  let ε' : Aᵐᵒᵖ →ₐ[k] k := ((AlgEquiv.toOpposite k k).symm : kᵐᵒᵖ →ₐ[k] k).comp ε.op
  obtain ⟨Λ, hΛ, h1⟩ := exists_left_integral_of_isSemisimpleRing ε'
  refine ⟨Λ.unop, fun x => ?_, ?_⟩
  · have := congrArg MulOpposite.unop (hΛ (MulOpposite.op x))
    simpa [ε'] using this
  · simpa [ε'] using h1

/-- A semisimple ring `A` with an algebra homomorphism `ε : A → k` has a two-sided integral of
counit `1`: an element `Λ` with `x * Λ = ε x • Λ = Λ * x` for all `x` and `ε Λ = 1`. -/
theorem exists_integral_of_isSemisimpleRing [IsSemisimpleRing A] (ε : A →ₐ[k] k) :
    ∃ Λ : A, (∀ x : A, x * Λ = ε x • Λ) ∧ (∀ x : A, Λ * x = ε x • Λ) ∧ ε Λ = 1 := by
  obtain ⟨Λ, hΛ, h1⟩ := exists_left_integral_of_isSemisimpleRing ε
  obtain ⟨Λ', hΛ', h1'⟩ := exists_right_integral_of_isSemisimpleRing ε
  have e1 := hΛ Λ'
  have e2 := hΛ' Λ
  rw [h1', one_smul] at e1
  rw [h1, one_smul] at e2
  have h : Λ = Λ' := e1.symm.trans e2
  subst h
  exact ⟨Λ, hΛ, hΛ', h1⟩

/-- In a semisimple ring `A` with an algebra homomorphism `ε : A → k`, the left integrals and
the right integrals are the same elements. -/
theorem left_integral_iff_right_integral_of_isSemisimpleRing [IsSemisimpleRing A]
    (ε : A →ₐ[k] k) (Λ : A) :
    (∀ x : A, x * Λ = ε x • Λ) ↔ ∀ x : A, Λ * x = ε x • Λ := by
  obtain ⟨Λ₀, hl, hr, h1⟩ := exists_integral_of_isSemisimpleRing ε
  constructor
  · intro h x
    have e : Λ = ε Λ • Λ₀ := by
      have e1 := h Λ₀
      rw [h1, one_smul] at e1
      exact e1.symm.trans (hr Λ)
    rw [e, smul_mul_assoc, hr x, smul_comm]
  · intro h x
    have e : Λ = ε Λ • Λ₀ := by
      have e1 := h Λ₀
      rw [h1, one_smul] at e1
      exact e1.symm.trans (hl Λ)
    rw [e, mul_smul_comm, hl x, smul_comm]

end Augmented

section Iff

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- **Maschke's theorem for Hopf algebras.** A Hopf algebra `H` over a field is a semisimple
ring if and only if it has a left integral of counit `1`. -/
theorem isSemisimpleRing_iff_exists_integral :
    IsSemisimpleRing H ↔
      ∃ Λ : H, (∀ x : H, x * Λ = counit (R := k) x • Λ) ∧ counit (R := k) Λ = 1 := by
  constructor
  · intro h
    exact exists_left_integral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H)
  · rintro ⟨Λ, hΛ, h1⟩
    exact isSemisimpleRing_of_integral hΛ h1

end Iff

section EvalLeft

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- For a linear form `φ` on `H`, the endomorphism `a ↦ ∑ φ(a₁) a₂` of `H`, which applies `φ`
to the left leg of the coproduct; it is linear in `φ`. -/
noncomputable def evalLeft : (H →ₗ[k] k) →ₗ[k] H →ₗ[k] H where
  toFun φ := (TensorProduct.lid k H).toLinearMap ∘ₗ φ.rTensor H ∘ₗ comul
  map_add' φ ψ := by
    ext a
    simp [LinearMap.rTensor_add]
  map_smul' c φ := by
    ext a
    simp [LinearMap.rTensor_smul]

/-- `evalLeft φ a = (φ ⊗ id) (Δ a)`. -/
theorem evalLeft_apply (φ : H →ₗ[k] k) (a : H) :
    evalLeft φ a = TensorProduct.lid k H (φ.rTensor H (comul a)) := rfl

/-- If `Δ a = ∑ lᵢ ⊗ rᵢ` then `evalLeft φ a = ∑ φ(lᵢ) rᵢ`. -/
theorem evalLeft_eq_sum (φ : H →ₗ[k] k) {a : H} {ι : Type*} (s : Finset ι) (l r : ι → H)
    (h : ∑ i ∈ s, l i ⊗ₜ[k] r i = comul a) : evalLeft φ a = ∑ i ∈ s, φ (l i) • r i := by
  rw [evalLeft_apply, ← h]
  simp

/-- Applying the counit to the left leg of the coproduct is the identity. -/
theorem evalLeft_counit : evalLeft (counit : H →ₗ[k] k) = LinearMap.id := by
  ext a
  rw [evalLeft_apply, rTensor_counit_comul]
  simp

/-- `(φ ⊗ id) ((l ⊗ r) * w) = r * (φ(l ·) ⊗ id) w` for `w` in `H ⊗ H`. -/
theorem lid_rTensor_tmul_mul (φ : H →ₗ[k] k) (l r : H) (w : H ⊗[k] H) :
    TensorProduct.lid k H (φ.rTensor H ((l ⊗ₜ[k] r) * w)) =
      r * TensorProduct.lid k H ((φ ∘ₗ LinearMap.mulLeft k l).rTensor H w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add w₁ w₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]

/-- `∑ (1 ⊗ h₁) * Δ (S h₂) = S h ⊗ 1`. -/
theorem sum_one_tmul_mul_comul_antipode (h : H) :
    ∑ i ∈ (ℛ k h).index,
        ((1 : H) ⊗ₜ[k] (ℛ k h).left i) * comul (antipode k ((ℛ k h).right i)) =
      antipode k h ⊗ₜ[k] (1 : H) := by
  set i₁ : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeLeft
  set i₂ : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeRight
  have h1 : toConv (comul : H →ₗ[k] H ⊗[k] H) =
      toConv i₁.toLinearMap * toConv i₂.toLinearMap := by
    ext c
    rw [(ℛ k c).convMul_apply]
    simp [i₁, i₂, (ℛ k c).eq]
  have h2 : toConv i₂.toLinearMap * toConv (comul ∘ₗ antipode k) =
      toConv (i₁.toLinearMap ∘ₗ antipode k) := by
    calc toConv i₂.toLinearMap * toConv (comul ∘ₗ antipode k)
        = toConv (i₁.toLinearMap ∘ₗ antipode k) * toConv i₁.toLinearMap *
            toConv i₂.toLinearMap * toConv (comul ∘ₗ antipode k) := by
          rw [toConv_comp_antipode_mul, one_mul]
      _ = toConv (i₁.toLinearMap ∘ₗ antipode k) *
            (toConv (comul : H →ₗ[k] H ⊗[k] H) * toConv (comul ∘ₗ antipode k)) := by
          rw [h1]
          simp only [mul_assoc]
      _ = toConv (i₁.toLinearMap ∘ₗ antipode k) := by
          rw [LinearMap.comul_right_inv, mul_one]
  have h3 := congrArg (fun f => f.ofConv h) h2
  simp only at h3
  rw [(ℛ k h).convMul_apply] at h3
  simpa [i₁, i₂] using h3

/-- `∑ h₁ * evalLeft φ (S h₂ * a) = evalLeft (φ (S h ·)) a`: conjugating `evalLeft φ` by the
left multiplications with the legs of `h` precomposes `φ` with the left multiplication by
`S h`. -/
theorem sum_mulLeft_comp_evalLeft_comp_mulLeft (φ : H →ₗ[k] k) (h : H) :
    ∑ i ∈ (ℛ k h).index, LinearMap.mulLeft k ((ℛ k h).left i) ∘ₗ evalLeft φ ∘ₗ
        LinearMap.mulLeft k (antipode k ((ℛ k h).right i)) =
      evalLeft (φ ∘ₗ LinearMap.mulLeft k (antipode k h)) := by
  ext a
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, evalLeft_apply,
    Bialgebra.comul_mul]
  have h1 : ∀ i ∈ (ℛ k h).index, (ℛ k h).left i * TensorProduct.lid k H (φ.rTensor H
      (comul (antipode k ((ℛ k h).right i)) * comul a)) =
      TensorProduct.lid k H (φ.rTensor H (((1 : H) ⊗ₜ[k] (ℛ k h).left i) *
        comul (antipode k ((ℛ k h).right i)) * comul a)) := by
    intro i _
    rw [mul_assoc, lid_rTensor_tmul_mul]
    congr 3
    ext b
    simp
  rw [Finset.sum_congr rfl h1, ← map_sum, ← map_sum, ← Finset.sum_mul,
    sum_one_tmul_mul_comul_antipode, lid_rTensor_tmul_mul, one_mul]

/-- `evalLeft φ (evalLeft ψ a) = ∑ ψ(a₁) φ(a₂) a₃ = evalLeft (φ ∘ evalLeft ψ) a`. -/
theorem evalLeft_comp_evalLeft (φ ψ : H →ₗ[k] k) :
    evalLeft φ ∘ₗ evalLeft ψ = evalLeft (φ ∘ₗ evalLeft ψ) := by
  ext a
  have h := sum_tmul_tmul_eq (ℛ k a) (fun i => ℛ k ((ℛ k a).left i))
    (fun i => ℛ k ((ℛ k a).right i))
  have h' := congrArg ((TensorProduct.lid k H).toLinearMap ∘ₗ TensorProduct.map ψ
    ((TensorProduct.lid k H).toLinearMap ∘ₗ φ.rTensor H)) h
  simp only [map_sum, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul] at h'
  rw [LinearMap.comp_apply, evalLeft_eq_sum ψ _ _ _ (ℛ k a).eq, map_sum,
    evalLeft_eq_sum (φ ∘ₗ evalLeft ψ) _ _ _ (ℛ k a).eq]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (h'.symm.trans
    (Finset.sum_congr rfl fun i _ => ?_))
  · rw [map_smul, evalLeft_eq_sum φ _ _ _ (ℛ k ((ℛ k a).right i)).eq, Finset.smul_sum]
  · rw [LinearMap.comp_apply, evalLeft_eq_sum ψ _ _ _ (ℛ k ((ℛ k a).left i)).eq, map_sum,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_smul]

/-- `evalLeft φ (x * a) = ∑ x₂ * evalLeft (φ (x₁ ·)) a`. -/
theorem evalLeft_comp_mulLeft (φ : H →ₗ[k] k) (x : H) :
    evalLeft φ ∘ₗ LinearMap.mulLeft k x = ∑ i ∈ (ℛ k x).index,
      LinearMap.mulLeft k ((ℛ k x).right i) ∘ₗ
        evalLeft (φ ∘ₗ LinearMap.mulLeft k ((ℛ k x).left i)) := by
  ext a
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.sum_apply, evalLeft_apply,
    Bialgebra.comul_mul]
  conv_lhs => rw [← (ℛ k x).eq, Finset.sum_mul, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => lid_rTensor_tmul_mul φ _ _ _

/-- `evalLeft φ (S (S a)) = S (S (evalLeft (φ ∘ S ∘ S) a))`. -/
theorem evalLeft_comp_antipode_antipode (φ : H →ₗ[k] k) :
    evalLeft φ ∘ₗ antipode k ∘ₗ antipode k =
      antipode k ∘ₗ antipode k ∘ₗ evalLeft (φ ∘ₗ antipode k ∘ₗ antipode k) := by
  ext a
  have h1 := comul_antipode_eq_sum (R := k) _ _ _ (ℛ k a).eq.symm
  have h2 := comul_antipode_eq_sum (R := k) _ _ _ h1
  simp only [LinearMap.comp_apply]
  rw [evalLeft_eq_sum φ _ _ _ h2.symm, evalLeft_eq_sum _ _ _ _ (ℛ k a).eq]
  simp

/-- Pointwise form of `evalLeft_comp_evalLeft`. -/
theorem evalLeft_evalLeft (φ ψ : H →ₗ[k] k) (a : H) :
    evalLeft φ (evalLeft ψ a) = evalLeft (φ ∘ₗ evalLeft ψ) a :=
  LinearMap.congr_fun (evalLeft_comp_evalLeft φ ψ) a

/-- Pointwise form of `evalLeft_comp_mulLeft`. -/
theorem evalLeft_mul (φ : H →ₗ[k] k) (x a : H) :
    evalLeft φ (x * a) = ∑ i ∈ (ℛ k x).index,
      (ℛ k x).right i * evalLeft (φ ∘ₗ LinearMap.mulLeft k ((ℛ k x).left i)) a := by
  have h := LinearMap.congr_fun (evalLeft_comp_mulLeft φ x) a
  simpa using h

/-- Pointwise form of `evalLeft_comp_antipode_antipode`. -/
theorem evalLeft_antipode_antipode (φ : H →ₗ[k] k) (a : H) :
    evalLeft φ (antipode k (antipode k a)) =
      antipode k (antipode k (evalLeft (φ ∘ₗ antipode k ∘ₗ antipode k) a)) :=
  LinearMap.congr_fun (evalLeft_comp_antipode_antipode φ) a

/-- `S (S (x * a)) = S (S x) * S (S a)`: the square of the antipode is multiplicative. -/
theorem antipode_antipode_mul (x a : H) :
    antipode k (antipode k (x * a)) = antipode k (antipode k x) * antipode k (antipode k a) := by
  rw [antipode_mul_antidistrib, antipode_mul_antidistrib]

end EvalLeft

section TraceElement

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Module.Free k H]
  [Module.Finite k H]

/-- The functional `X ↦ tr (X ∘ S²)` on the endomorphisms of `H` is invariant under the adjoint
action of `H`: `∑ tr (L_{h₁} ∘ X ∘ L_{S h₂} ∘ S²) = ε h * tr (X ∘ S²)`, where `L_x` is the left
multiplication by `x`. -/
theorem sum_trace_mulLeft_comp_comp_mulLeft (X : H →ₗ[k] H) (h : H) :
    ∑ i ∈ (ℛ k h).index, LinearMap.trace k H (LinearMap.mulLeft k ((ℛ k h).left i) ∘ₗ X ∘ₗ
        LinearMap.mulLeft k (antipode k ((ℛ k h).right i)) ∘ₗ antipode k ∘ₗ antipode k) =
      counit (R := k) h * LinearMap.trace k H (X ∘ₗ antipode k ∘ₗ antipode k) := by
  have key : ∀ i ∈ (ℛ k h).index,
      LinearMap.trace k H (LinearMap.mulLeft k ((ℛ k h).left i) ∘ₗ X ∘ₗ
        LinearMap.mulLeft k (antipode k ((ℛ k h).right i)) ∘ₗ antipode k ∘ₗ antipode k) =
      LinearMap.trace k H (X ∘ₗ LinearMap.mulLeft k
        (antipode k (antipode k ((ℛ k h).left i) * (ℛ k h).right i)) ∘ₗ
          antipode k ∘ₗ antipode k) := by
    intro i _
    rw [LinearMap.trace_comp_comm']
    congr 1
    ext a
    simp [antipode_mul_antidistrib]
  rw [Finset.sum_congr rfl key, ← map_sum]
  have h2 : ∑ i ∈ (ℛ k h).index, X ∘ₗ LinearMap.mulLeft k
      (antipode k (antipode k ((ℛ k h).left i) * (ℛ k h).right i)) ∘ₗ
        antipode k ∘ₗ antipode k = counit (R := k) h • (X ∘ₗ antipode k ∘ₗ antipode k) := by
    ext a
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.smul_apply]
    rw [← map_sum, ← Finset.sum_mul, ← map_sum, sum_antipode_mul_eq_algebraMap_counit,
      Algebra.algebraMap_eq_smul_one, map_smul, antipode_one, smul_mul_assoc, one_mul, map_smul]
  rw [h2, map_smul, smul_eq_mul]

variable (k H) in
/-- The linear form `φ ↦ tr (evalLeft φ ∘ S²)` on the dual of `H`. -/
noncomputable def traceDualForm : Module.Dual k (Module.Dual k H) :=
  LinearMap.trace k H ∘ₗ LinearMap.lcomp k H (antipode k ∘ₗ antipode k) ∘ₗ evalLeft

variable (k H) in
/-- The *trace element* of a finite free Hopf algebra `H`: the element `Λ` of `H` such that
`φ Λ = tr (a ↦ ∑ φ(S² a₁) S² a₂)` for every linear form `φ` on `H`. In terms of a basis `bᵢ`
with dual basis `bⁱ` it is `∑ᵢ ∑ (S² bᵢ)₁ bⁱ((S² bᵢ)₂)`. -/
noncomputable def traceElement : H :=
  (Module.evalEquiv k H).symm (traceDualForm k H)

/-- The defining property of the trace element: `φ Λ = tr (evalLeft φ ∘ S²)`. -/
theorem apply_traceElement (φ : H →ₗ[k] k) :
    φ (traceElement k H) = LinearMap.trace k H (evalLeft φ ∘ₗ antipode k ∘ₗ antipode k) :=
  Module.apply_evalEquiv_symm_apply k H φ (traceDualForm k H)

/-- Two elements of a finite free module on which all linear forms agree are equal. -/
theorem eq_of_forall_dual_apply_eq {x y : H} (h : ∀ φ : H →ₗ[k] k, φ x = φ y) : x = y := by
  apply (Module.evalEquiv k H).injective
  ext φ
  simpa using h φ

/-- The trace element `Λ` satisfies `S h * Λ = ε h • Λ` for every `h`. -/
theorem antipode_mul_traceElement (h : H) :
    antipode k h * traceElement k H = counit (R := k) h • traceElement k H := by
  refine eq_of_forall_dual_apply_eq (k := k) fun φ => ?_
  have h1 : φ (antipode k h * traceElement k H) =
      (φ ∘ₗ LinearMap.mulLeft k (antipode k h)) (traceElement k H) := rfl
  have h2 : (∑ i ∈ (ℛ k h).index, LinearMap.mulLeft k ((ℛ k h).left i) ∘ₗ evalLeft φ ∘ₗ
      LinearMap.mulLeft k (antipode k ((ℛ k h).right i))) ∘ₗ antipode k ∘ₗ antipode k =
      ∑ i ∈ (ℛ k h).index, LinearMap.mulLeft k ((ℛ k h).left i) ∘ₗ evalLeft φ ∘ₗ
        LinearMap.mulLeft k (antipode k ((ℛ k h).right i)) ∘ₗ antipode k ∘ₗ antipode k := by
    ext a
    simp
  rw [h1, apply_traceElement, ← sum_mulLeft_comp_evalLeft_comp_mulLeft, h2, map_sum,
    sum_trace_mulLeft_comp_comp_mulLeft (evalLeft φ) h, map_smul, apply_traceElement,
    smul_eq_mul]

/-- **The trace element is a left integral.** In a finite free Hopf algebra with surjective
antipode, the trace element `Λ` satisfies `x * Λ = ε x • Λ` for every `x`. -/
theorem mul_traceElement (hS : Function.Surjective (antipode k (A := H))) (x : H) :
    x * traceElement k H = counit (R := k) x • traceElement k H := by
  obtain ⟨h, rfl⟩ := hS x
  rw [antipode_mul_traceElement, counit_antipode]

/-- The counit of the trace element is the trace of the square of the antipode. -/
theorem counit_traceElement :
    counit (R := k) (traceElement k H) = LinearMap.trace k H (antipode k ∘ₗ antipode k) := by
  rw [apply_traceElement, evalLeft_counit, LinearMap.id_comp]

end TraceElement

section TraceForm

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- For a basis `bⱼ` of `H` with coordinate forms `bʲ`, and linear forms `g` and elements `l`:
`∑ⱼ ∑ g(a₁ bⱼ) bʲ(S (l a₂)) = ε(a) g(S l)`. -/
theorem sum_coord_comp_evalLeft_mulRight {ι : Type*} [Fintype ι] (b : Module.Basis ι k H)
    (g : H →ₗ[k] k) (l : H) :
    ∑ j, (b.coord j ∘ₗ antipode k ∘ₗ LinearMap.mulLeft k l) ∘ₗ
        evalLeft (g ∘ₗ LinearMap.mulRight k (b j)) =
      g (antipode k l) • (counit : H →ₗ[k] k) := by
  ext a
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.smul_apply, smul_eq_mul]
  have h1 : ∀ j, b.coord j (antipode k (l * evalLeft (g ∘ₗ LinearMap.mulRight k (b j)) a)) =
      ∑ m ∈ (ℛ k a).index, g ((ℛ k a).left m * (b.coord j
        (antipode k (l * (ℛ k a).right m)) • b j)) := by
    intro j
    rw [evalLeft_eq_sum _ _ _ _ (ℛ k a).eq, Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [mul_comm]
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ m ∈ (ℛ k a).index, ∑ j, g ((ℛ k a).left m * (b.coord j
      (antipode k (l * (ℛ k a).right m)) • b j)) =
      g ((ℛ k a).left m * antipode k ((ℛ k a).right m) * antipode k l) := by
    intro m _
    rw [← map_sum, ← Finset.mul_sum]
    simp only [Module.Basis.coord_apply]
    rw [b.sum_repr, antipode_mul_antidistrib, mul_assoc]
  rw [Finset.sum_congr rfl h2, ← map_sum, ← Finset.sum_mul,
    sum_mul_antipode_eq_algebraMap_counit, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, map_smul, smul_eq_mul, mul_comm]

/-- For a basis `bⱼ` of `H` with coordinate forms `bʲ`, and a linear form `g`:
`∑ⱼ ∑ bʲ(S a₁) g(S² a₂ * bⱼ) = ε(a) g(1)`. -/
theorem sum_mulRight_comp_evalLeft_coord {ι : Type*} [Fintype ι] (b : Module.Basis ι k H)
    (g : H →ₗ[k] k) :
    ∑ j, (g ∘ₗ LinearMap.mulRight k (b j) ∘ₗ antipode k ∘ₗ antipode k) ∘ₗ
        evalLeft (b.coord j ∘ₗ antipode k) =
      g 1 • (counit : H →ₗ[k] k) := by
  ext a
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
    LinearMap.smul_apply, smul_eq_mul]
  have h1 : ∀ j, g (antipode k (antipode k (evalLeft (b.coord j ∘ₗ antipode k) a)) * b j) =
      ∑ m ∈ (ℛ k a).index, g (antipode k (antipode k ((ℛ k a).right m)) *
        (b.coord j (antipode k ((ℛ k a).left m)) • b j)) := by
    intro j
    rw [evalLeft_eq_sum _ _ _ _ (ℛ k a).eq, map_sum, map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ m ∈ (ℛ k a).index, ∑ j, g (antipode k (antipode k ((ℛ k a).right m)) *
      (b.coord j (antipode k ((ℛ k a).left m)) • b j)) =
      g (antipode k ((ℛ k a).left m * antipode k ((ℛ k a).right m))) := by
    intro m _
    rw [← map_sum, ← Finset.mul_sum]
    simp only [Module.Basis.coord_apply]
    rw [b.sum_repr, antipode_mul_antidistrib]
  rw [Finset.sum_congr rfl h2, ← map_sum, ← map_sum,
    sum_mul_antipode_eq_algebraMap_counit, Algebra.algebraMap_eq_smul_one, map_smul,
    antipode_one, map_smul, smul_eq_mul, mul_comm]

/-- The left multiplication by `∑ g(S x₁) x₂`, written with a basis `bⱼ` of `H`:
it is `∑ⱼ evalLeft (bʲ ∘ S) ∘ L_x ∘ evalLeft (g (· bⱼ))`. -/
theorem mulLeft_evalLeft_comp_antipode {ι : Type*} [Fintype ι] (b : Module.Basis ι k H)
    (g : H →ₗ[k] k) (x : H) :
    LinearMap.mulLeft k (evalLeft (g ∘ₗ antipode k) x) =
      ∑ j, evalLeft (b.coord j ∘ₗ antipode k) ∘ₗ LinearMap.mulLeft k x ∘ₗ
        evalLeft (g ∘ₗ LinearMap.mulRight k (b j)) := by
  ext a
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  have h1 : ∀ j, evalLeft (b.coord j ∘ₗ antipode k)
      (x * evalLeft (g ∘ₗ LinearMap.mulRight k (b j)) a) =
      ∑ i ∈ (ℛ k x).index, (ℛ k x).right i *
        evalLeft ((b.coord j ∘ₗ antipode k ∘ₗ LinearMap.mulLeft k ((ℛ k x).left i)) ∘ₗ
          evalLeft (g ∘ₗ LinearMap.mulRight k (b j))) a := by
    intro j
    rw [evalLeft_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalLeft_evalLeft]
    rfl
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ i ∈ (ℛ k x).index, ∑ j, (ℛ k x).right i *
      evalLeft ((b.coord j ∘ₗ antipode k ∘ₗ LinearMap.mulLeft k ((ℛ k x).left i)) ∘ₗ
        evalLeft (g ∘ₗ LinearMap.mulRight k (b j))) a =
      (g (antipode k ((ℛ k x).left i)) • (ℛ k x).right i) * a := by
    intro i _
    rw [← Finset.mul_sum, ← LinearMap.sum_apply, ← map_sum, sum_coord_comp_evalLeft_mulRight,
      map_smul, evalLeft_counit]
    simp
  rw [Finset.sum_congr rfl h2, evalLeft_eq_sum _ _ _ _ (ℛ k x).eq, Finset.sum_mul]
  rfl

/-- For a basis `bⱼ` of `H` and a linear form `g`:
`∑ⱼ evalLeft (g (· bⱼ)) ∘ S² ∘ evalLeft (bʲ ∘ S) = g(1) S²`. -/
theorem sum_evalLeft_comp_antipode_antipode_comp_evalLeft {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k H) (g : H →ₗ[k] k) :
    ∑ j, evalLeft (g ∘ₗ LinearMap.mulRight k (b j)) ∘ₗ antipode k ∘ₗ antipode k ∘ₗ
        evalLeft (b.coord j ∘ₗ antipode k) =
      g 1 • (antipode k ∘ₗ antipode k : H →ₗ[k] H) := by
  ext a
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply]
  have h1 : ∀ j, evalLeft (g ∘ₗ LinearMap.mulRight k (b j))
      (antipode k (antipode k (evalLeft (b.coord j ∘ₗ antipode k) a))) =
      antipode k (antipode k
        (evalLeft ((g ∘ₗ LinearMap.mulRight k (b j) ∘ₗ antipode k ∘ₗ antipode k) ∘ₗ
          evalLeft (b.coord j ∘ₗ antipode k)) a)) := by
    intro j
    rw [evalLeft_antipode_antipode, evalLeft_evalLeft]
    rfl
  simp only [h1]
  rw [← map_sum, ← map_sum, ← LinearMap.sum_apply, ← map_sum, sum_mulRight_comp_evalLeft_coord,
    map_smul, evalLeft_counit]
  simp

/-- `φ ((id ⊗ ψ) w) = ψ ((φ ⊗ id) w)` for linear forms `φ`, `ψ` and `w` in `H ⊗ H`. -/
theorem apply_rid_lTensor (φ ψ : H →ₗ[k] k) (w : H ⊗[k] H) :
    φ (TensorProduct.rid k H (ψ.lTensor H w)) = ψ (TensorProduct.lid k H (φ.rTensor H w)) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]

variable (k H) in
/-- The *trace functional* of a finite free Hopf algebra `H`: the linear form `x ↦ tr (L_x ∘ S²)`,
where `L_x` is the left multiplication by `x` and `S` the antipode. -/
noncomputable def traceFunctional : H →ₗ[k] k :=
  LinearMap.trace k H ∘ₗ LinearMap.lcomp k H (antipode k ∘ₗ antipode k) ∘ₗ LinearMap.mul k H

/-- `traceFunctional k H x = tr (L_x ∘ S²)`. -/
theorem traceFunctional_apply (x : H) :
    traceFunctional k H x =
      LinearMap.trace k H (LinearMap.mulLeft k x ∘ₗ antipode k ∘ₗ antipode k) := rfl

/-- The value of the trace functional at `1` is the trace of the square of the antipode. -/
theorem traceFunctional_one :
    traceFunctional k H 1 = LinearMap.trace k H (antipode k ∘ₗ antipode k) := by
  rw [traceFunctional_apply, LinearMap.mulLeft_one, LinearMap.id_comp]

variable [Module.Free k H] [Module.Finite k H]

/-- The trace functional `λ` satisfies `∑ g(S x₁) λ(x₂) = g(1) λ(x)` for every linear form `g`. -/
theorem traceFunctional_evalLeft_comp_antipode (g : H →ₗ[k] k) (x : H) :
    traceFunctional k H (evalLeft (g ∘ₗ antipode k) x) = g 1 * traceFunctional k H x := by
  set b := Module.Free.chooseBasis k H
  rw [traceFunctional_apply, mulLeft_evalLeft_comp_antipode b g x]
  have h1 : (∑ j, evalLeft (b.coord j ∘ₗ antipode k) ∘ₗ LinearMap.mulLeft k x ∘ₗ
      evalLeft (g ∘ₗ LinearMap.mulRight k (b j))) ∘ₗ antipode k ∘ₗ antipode k =
      ∑ j, evalLeft (b.coord j ∘ₗ antipode k) ∘ₗ (LinearMap.mulLeft k x ∘ₗ
        evalLeft (g ∘ₗ LinearMap.mulRight k (b j)) ∘ₗ antipode k ∘ₗ antipode k) := by
    ext a
    simp
  have h2 : ∑ j, (LinearMap.mulLeft k x ∘ₗ
      evalLeft (g ∘ₗ LinearMap.mulRight k (b j)) ∘ₗ antipode k ∘ₗ antipode k) ∘ₗ
        evalLeft (b.coord j ∘ₗ antipode k) =
      LinearMap.mulLeft k x ∘ₗ (∑ j, evalLeft (g ∘ₗ LinearMap.mulRight k (b j)) ∘ₗ antipode k ∘ₗ
        antipode k ∘ₗ evalLeft (b.coord j ∘ₗ antipode k)) := by
    ext a
    simp
  rw [h1, map_sum, Finset.sum_congr rfl fun j _ => LinearMap.trace_comp_comm' _ _, ← map_sum,
    h2, sum_evalLeft_comp_antipode_antipode_comp_evalLeft, LinearMap.comp_smul, map_smul,
    smul_eq_mul, traceFunctional_apply]

/-- **The trace functional is a left integral on `H`.** In a finite free Hopf algebra with bijective
antipode, the trace functional `λ` satisfies `∑ x₁ λ(x₂) = λ(x) 1` for every `x`. -/
theorem rid_lTensor_traceFunctional_comul (hS : Function.Bijective (antipode k (A := H))) (x : H) :
    TensorProduct.rid k H ((traceFunctional k H).lTensor H (comul x)) =
      traceFunctional k H x • (1 : H) := by
  refine eq_of_forall_dual_apply_eq (k := k) fun φ => ?_
  set e : H ≃ₗ[k] H := LinearEquiv.ofBijective (antipode k) hS
  have h1 : φ = (φ ∘ₗ e.symm.toLinearMap) ∘ₗ antipode k := by
    ext a
    simp [e]
  have h2 : e.symm 1 = 1 := by
    rw [LinearEquiv.symm_apply_eq]
    simp [e]
  rw [apply_rid_lTensor, ← evalLeft_apply]
  conv_lhs => rw [h1]
  rw [traceFunctional_evalLeft_comp_antipode, map_smul, LinearMap.comp_apply,
    LinearEquiv.coe_coe, h2, smul_eq_mul, mul_comm]

end TraceForm

section Involutive

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- If `S (S x) = x` for all `x`, the square of the antipode is the identity map. -/
theorem antipode_comp_antipode_of_involutive
    (hS : ∀ x : H, antipode k (antipode k x) = x) :
    (antipode k ∘ₗ antipode k : H →ₗ[k] H) = LinearMap.id :=
  LinearMap.ext hS

variable [Module.Free k H] [Module.Finite k H]

/-- If `S (S x) = x` for all `x`, the counit of the trace element is the rank of `H`. -/
theorem counit_traceElement_of_involutive (hS : ∀ x : H, antipode k (antipode k x) = x) :
    counit (R := k) (traceElement k H) = (Module.finrank k H : k) := by
  rw [counit_traceElement, antipode_comp_antipode_of_involutive hS, LinearMap.trace_id]

/-- If `S (S x) = x` for all `x`, the trace functional takes the value `rank H` at `1`. -/
theorem traceFunctional_one_of_involutive (hS : ∀ x : H, antipode k (antipode k x) = x) :
    traceFunctional k H 1 = (Module.finrank k H : k) := by
  rw [traceFunctional_one, antipode_comp_antipode_of_involutive hS, LinearMap.trace_id]

end Involutive

section Radford

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- In a finite-dimensional Hopf algebra over a field the trace element `Λ` is a left integral:
`x * Λ = ε x • Λ` for every `x`. -/
theorem mul_traceElement_of_field (x : H) :
    x * traceElement k H = counit (R := k) x • traceElement k H :=
  mul_traceElement (antipode_bijective k H).2 x

/-- On a finite-dimensional Hopf algebra over a field the trace functional `λ` is a left
integral: `∑ x₁ λ(x₂) = λ(x) 1` for every `x`. -/
theorem rid_lTensor_traceFunctional_comul_of_field (x : H) :
    TensorProduct.rid k H ((traceFunctional k H).lTensor H (comul x)) =
      traceFunctional k H x • (1 : H) :=
  rid_lTensor_traceFunctional_comul (antipode_bijective k H) x

/-- A right integral `φ` on `H` takes the value `φ 1` at the trace element. -/
theorem apply_traceElement_of_right_integralOn {φ : H →ₗ[k] k}
    (hφ : ∀ x : H, TensorProduct.lid k H (φ.rTensor H (comul x)) = φ x • (1 : H)) :
    φ (traceElement k H) = φ 1 := by
  have h : evalLeft φ ∘ₗ antipode k ∘ₗ antipode k =
      dualTensorHom k H H ((φ ∘ₗ antipode k ∘ₗ antipode k) ⊗ₜ[k] (1 : H)) := by
    ext a
    simp [evalLeft_apply, hφ]
  rw [apply_traceElement, h, LinearMap.trace_eq_contract_apply, contractLeft_apply]
  simp

/-- The trace functional takes the value `ε Λ` at a right integral `Λ` in `H`. -/
theorem traceFunctional_apply_of_right_integral {Λ : H}
    (hΛ : ∀ x : H, Λ * x = counit (R := k) x • Λ) :
    traceFunctional k H Λ = counit (R := k) Λ := by
  have h : LinearMap.mulLeft k Λ ∘ₗ antipode k ∘ₗ antipode k =
      dualTensorHom k H H ((counit : H →ₗ[k] k) ⊗ₜ[k] Λ) := by
    ext a
    simp [hΛ]
  rw [traceFunctional_apply, h, LinearMap.trace_eq_contract_apply, contractLeft_apply]

/-- **Radford's trace formula.** In a finite-dimensional Hopf algebra `H` over a field, for a
left integral `Λ` in `H` and a right integral `φ` on `H`: `tr (S²) * φ Λ = ε Λ * φ 1`. -/
theorem trace_antipode_sq_mul_apply {Λ : H} {φ : H →ₗ[k] k}
    (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ)
    (hφ : ∀ x : H, TensorProduct.lid k H (φ.rTensor H (comul x)) = φ x • (1 : H)) :
    LinearMap.trace k H (antipode k ∘ₗ antipode k) * φ Λ = counit (R := k) Λ * φ 1 := by
  by_cases hΛ0 : Λ = 0
  · simp [hΛ0]
  obtain ⟨c, hc⟩ := leftIntegral_eq_smul hΛ0 hΛ (mul_traceElement_of_field (k := k) (H := H))
  have h1 : c * φ Λ = φ 1 := by
    rw [← apply_traceElement_of_right_integralOn hφ, hc, map_smul, smul_eq_mul]
  rw [← counit_traceElement, hc, map_smul, smul_eq_mul, mul_assoc, mul_comm (counit Λ) (φ Λ),
    ← mul_assoc, h1, mul_comm]

/-- **Radford's trace formula**, for a right integral `Λ` in `H` and a left integral `ψ` on `H`:
`tr (S²) * ψ Λ = ε Λ * ψ 1`. -/
theorem trace_antipode_sq_mul_apply' {Λ : H} {ψ : H →ₗ[k] k}
    (hΛ : ∀ x : H, Λ * x = counit (R := k) x • Λ)
    (hψ : ∀ x : H, TensorProduct.rid k H (ψ.lTensor H (comul x)) = ψ x • (1 : H)) :
    LinearMap.trace k H (antipode k ∘ₗ antipode k) * ψ Λ = counit (R := k) Λ * ψ 1 := by
  by_cases hψ0 : ψ = 0
  · simp [hψ0]
  obtain ⟨c, hc⟩ := leftIntegralOn_eq_smul hψ0 hψ
    (rid_lTensor_traceFunctional_comul_of_field (k := k) (H := H))
  have h1 : c * ψ Λ = counit (R := k) Λ := by
    rw [← traceFunctional_apply_of_right_integral hΛ, hc, LinearMap.smul_apply, smul_eq_mul]
  rw [← traceFunctional_one, hc, LinearMap.smul_apply, smul_eq_mul, ← h1]
  ring

/-- **Radford's trace formula**, normalised: if a left integral `Λ` in `H` and a right integral
`φ` on `H` satisfy `φ Λ = 1`, then `tr (S²) = ε Λ * φ 1`. -/
theorem trace_antipode_sq_eq {Λ : H} {φ : H →ₗ[k] k}
    (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ)
    (hφ : ∀ x : H, TensorProduct.lid k H (φ.rTensor H (comul x)) = φ x • (1 : H))
    (h1 : φ Λ = 1) :
    LinearMap.trace k H (antipode k ∘ₗ antipode k) = counit (R := k) Λ * φ 1 := by
  rw [← trace_antipode_sq_mul_apply hΛ hφ, h1, mul_one]

/-- A finite-dimensional Hopf algebra over a field whose squared antipode has non-zero trace is
a semisimple ring. -/
theorem isSemisimpleRing_of_trace_antipode_sq_ne_zero
    (h : LinearMap.trace k H (antipode k ∘ₗ antipode k) ≠ 0) : IsSemisimpleRing H :=
  isSemisimpleRing_of_integral_of_counit_ne_zero (k := k)
    (mul_traceElement_of_field (k := k) (H := H)) (by rwa [counit_traceElement])

/-- On a finite-dimensional Hopf algebra over a field whose squared antipode has non-zero trace
there is a left integral with value `1` at `1`: the Hopf algebra is cosemisimple. -/
theorem exists_left_integralOn_of_trace_antipode_sq_ne_zero
    (h : LinearMap.trace k H (antipode k ∘ₗ antipode k) ≠ 0) :
    ∃ φ : H →ₗ[k] k,
      (∀ x : H, TensorProduct.rid k H (φ.lTensor H (comul x)) = φ x • (1 : H)) ∧ φ 1 = 1 := by
  refine ⟨(LinearMap.trace k H (antipode k ∘ₗ antipode k))⁻¹ • traceFunctional k H,
    fun x => ?_, ?_⟩
  · rw [LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul,
      rid_lTensor_traceFunctional_comul_of_field, LinearMap.smul_apply, smul_eq_mul, mul_smul]
  · rw [LinearMap.smul_apply, traceFunctional_one, smul_eq_mul, inv_mul_cancel₀ h]

/-- A finite-dimensional Hopf algebra over a field is a semisimple ring if and only if the
counit does not vanish on a non-zero left integral. -/
theorem isSemisimpleRing_iff_counit_ne_zero {Λ : H} (hΛ0 : Λ ≠ 0)
    (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ) :
    IsSemisimpleRing H ↔ counit (R := k) Λ ≠ 0 := by
  constructor
  · intro hss h0
    obtain ⟨Λ₁, hΛ₁, h1⟩ := exists_left_integral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H)
    obtain ⟨c, rfl⟩ := leftIntegral_eq_smul hΛ0 hΛ hΛ₁
    have h2 : counit (R := k) (c • Λ) = 1 := h1
    rw [map_smul, h0, smul_zero] at h2
    exact zero_ne_one h2
  · exact isSemisimpleRing_of_integral_of_counit_ne_zero hΛ

/-- **Larson–Radford.** For a finite-dimensional Hopf algebra `H` over a field, the trace of the
squared antipode is non-zero if and only if `H` is a semisimple ring and there is a left
integral on `H` with value `1` at `1`, that is, `H` is semisimple and cosemisimple. -/
theorem trace_antipode_sq_ne_zero_iff :
    LinearMap.trace k H (antipode k ∘ₗ antipode k) ≠ 0 ↔
      IsSemisimpleRing H ∧ ∃ φ : H →ₗ[k] k,
        (∀ x : H, TensorProduct.rid k H (φ.lTensor H (comul x)) = φ x • (1 : H)) ∧ φ 1 = 1 := by
  constructor
  · intro h
    exact ⟨isSemisimpleRing_of_trace_antipode_sq_ne_zero h,
      exists_left_integralOn_of_trace_antipode_sq_ne_zero h⟩
  · rintro ⟨hss, φ, hφ, h1⟩ h0
    obtain ⟨Λ, -, hr, hε⟩ := exists_integral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H)
    have h2 := trace_antipode_sq_mul_apply' (k := k) hr hφ
    have h3 : counit (R := k) Λ = 1 := hε
    rw [h0, zero_mul, h3, h1, mul_one] at h2
    exact zero_ne_one h2

end Radford

section InvolutoryField

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- For a left integral `ψ` on `H` and a right integral `ρ` on `H`:
`ψ x * ρ 1 = ρ x * ψ 1`; both sides are `∑ ρ(x₁) ψ(x₂)`. -/
theorem left_integralOn_mul_right_integralOn {k H : Type*} [CommRing k] [Ring H]
    [HopfAlgebra k H] {ψ ρ : H →ₗ[k] k}
    (hψ : ∀ x : H, TensorProduct.rid k H (ψ.lTensor H (comul x)) = ψ x • (1 : H))
    (hρ : ∀ x : H, TensorProduct.lid k H (ρ.rTensor H (comul x)) = ρ x • (1 : H)) (x : H) :
    ψ x * ρ 1 = ρ x * ψ 1 := by
  have h := apply_rid_lTensor ρ ψ (comul x)
  rwa [hψ, hρ, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h

/-- In a finite-dimensional Hopf algebra `H` over a field whose antipode is an involution, a
left integral `Λ` in `H` and a right integral `φ` on `H` satisfy `dim H * φ Λ = ε Λ * φ 1`. -/
theorem finrank_mul_apply_of_involutive (hS : ∀ x : H, antipode k (antipode k x) = x) {Λ : H}
    {φ : H →ₗ[k] k} (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ)
    (hφ : ∀ x : H, TensorProduct.lid k H (φ.rTensor H (comul x)) = φ x • (1 : H)) :
    (Module.finrank k H : k) * φ Λ = counit (R := k) Λ * φ 1 := by
  rw [← trace_antipode_sq_mul_apply hΛ hφ, antipode_comp_antipode_of_involutive hS,
    LinearMap.trace_id]

/-- A finite-dimensional Hopf algebra over a field whose antipode is an involution and whose
dimension is non-zero in the field is a semisimple ring. -/
theorem isSemisimpleRing_of_involutive (hS : ∀ x : H, antipode k (antipode k x) = x)
    (hd : (Module.finrank k H : k) ≠ 0) : IsSemisimpleRing H := by
  apply isSemisimpleRing_of_trace_antipode_sq_ne_zero (k := k)
  rwa [antipode_comp_antipode_of_involutive hS, LinearMap.trace_id]

/-- On a finite-dimensional Hopf algebra over a field whose antipode is an involution and whose
dimension is non-zero in the field, the trace functional `x ↦ tr (L_x)` is also a right
integral: `∑ λ(x₁) x₂ = λ(x) 1` for every `x`. -/
theorem lid_rTensor_traceFunctional_comul_of_involutive
    (hS : ∀ x : H, antipode k (antipode k x) = x) (hd : (Module.finrank k H : k) ≠ 0) (x : H) :
    TensorProduct.lid k H ((traceFunctional k H).rTensor H (comul x)) =
      traceFunctional k H x • (1 : H) := by
  have hl := rid_lTensor_traceFunctional_comul_of_field (k := k) (H := H)
  have hr := rightIntegralOn_comp_antipode hl
  have h1 : traceFunctional k H ∘ₗ antipode k = traceFunctional k H := by
    ext y
    have h := left_integralOn_mul_right_integralOn hl hr y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, antipode_one,
      traceFunctional_one_of_involutive hS] at h
    exact (mul_right_cancel₀ hd h).symm
  rw [h1] at hr
  exact hr x

/-- In a finite-dimensional Hopf algebra over a field whose antipode is an involution and whose
dimension is non-zero in the field, the trace element `Λ` is also a right integral:
`Λ * x = ε x • Λ` for every `x`. -/
theorem traceElement_mul_of_involutive (hS : ∀ x : H, antipode k (antipode k x) = x)
    (hd : (Module.finrank k H : k) ≠ 0) (x : H) :
    traceElement k H * x = counit (R := k) x • traceElement k H := by
  have hss : IsSemisimpleRing H := isSemisimpleRing_of_involutive hS hd
  exact (left_integral_iff_right_integral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H)
    (traceElement k H)).1 (mul_traceElement_of_field (k := k) (H := H)) x

/-- In a finite-dimensional Hopf algebra over a field whose antipode is an involution and whose
dimension is non-zero in the field, the trace functional takes the value `dim H` at the trace
element. -/
theorem traceFunctional_traceElement_of_involutive
    (hS : ∀ x : H, antipode k (antipode k x) = x) (hd : (Module.finrank k H : k) ≠ 0) :
    traceFunctional k H (traceElement k H) = (Module.finrank k H : k) := by
  rw [traceFunctional_apply_of_right_integral (traceElement_mul_of_involutive hS hd),
    counit_traceElement_of_involutive hS]

/-- A finite-dimensional Hopf algebra over a field whose antipode is an involution and whose
dimension is non-zero in the field has a two-sided integral of counit `1`. -/
theorem exists_integral_of_involutive (hS : ∀ x : H, antipode k (antipode k x) = x)
    (hd : (Module.finrank k H : k) ≠ 0) :
    ∃ Λ : H, (∀ x : H, x * Λ = counit (R := k) x • Λ) ∧
      (∀ x : H, Λ * x = counit (R := k) x • Λ) ∧ counit (R := k) Λ = 1 := by
  have : IsSemisimpleRing H := isSemisimpleRing_of_involutive hS hd
  exact exists_integral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H)

/-- **Integrals of pairing `1`.** A finite-dimensional Hopf algebra `H` over a field whose
antipode is an involution and whose dimension is non-zero in the field has a two-sided integral
`Λ` in `H` and a two-sided integral `φ` on `H` with `ε Λ = 1`, `φ 1 = dim H` and `φ Λ = 1`:
`Λ` is the trace element divided by `dim H` and `φ` is the trace `x ↦ tr (L_x)`. -/
theorem exists_integral_pair_of_involutive (hS : ∀ x : H, antipode k (antipode k x) = x)
    (hd : (Module.finrank k H : k) ≠ 0) :
    ∃ (Λ : H) (φ : H →ₗ[k] k),
      (∀ x : H, x * Λ = counit (R := k) x • Λ) ∧ (∀ x : H, Λ * x = counit (R := k) x • Λ) ∧
      (∀ x : H, TensorProduct.rid k H (φ.lTensor H (comul x)) = φ x • (1 : H)) ∧
      (∀ x : H, TensorProduct.lid k H (φ.rTensor H (comul x)) = φ x • (1 : H)) ∧
      counit (R := k) Λ = 1 ∧ φ 1 = (Module.finrank k H : k) ∧ φ Λ = 1 := by
  refine ⟨(Module.finrank k H : k)⁻¹ • traceElement k H, traceFunctional k H, fun x => ?_,
    fun x => ?_, rid_lTensor_traceFunctional_comul_of_field,
    lid_rTensor_traceFunctional_comul_of_involutive hS hd, ?_,
    traceFunctional_one_of_involutive hS, ?_⟩
  · rw [mul_smul_comm, mul_traceElement_of_field, smul_comm]
  · rw [smul_mul_assoc, traceElement_mul_of_involutive hS hd, smul_comm]
  · rw [map_smul, counit_traceElement_of_involutive hS, smul_eq_mul, inv_mul_cancel₀ hd]
  · rw [map_smul, traceFunctional_traceElement_of_involutive hS hd, smul_eq_mul,
      inv_mul_cancel₀ hd]

end InvolutoryField

end Hopf
