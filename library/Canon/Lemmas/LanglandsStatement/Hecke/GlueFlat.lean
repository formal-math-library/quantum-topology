import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Flatness from the localisation and the reduction at a regular element

Let `f` be regular in `S` and on an `S`-module `M`. If `M` with `f` inverted is flat and `M/fM` is
flat over `S/f`, then `M` is flat. This makes modules glued over a completion and over the
complement of a divisor flat.

## Main result

* `Module.Flat.of_isLocalizedModule_of_quotient`
-/

open TensorProduct

universe u v

namespace Module.Flat

variable {S : Type u} [CommRing S] {f : S} {M : Type v} [AddCommGroup M] [Module S M]

/-- The elements of a module that vanish in its reduction are the multiples of `f`. -/
theorem one_tmul_eq_zero_iff {X : Type*} [AddCommGroup X] [Module S X] (x : X) :
    (1 : S ⧸ Ideal.span {f}) ⊗ₜ[S] x = 0 ↔ ∃ y, f • y = x := by
  constructor
  · intro h
    have h' := congrArg (TensorProduct.quotTensorEquivQuotSMul X (Ideal.span {f})) h
    rw [map_zero, ← map_one (Ideal.Quotient.mk (Ideal.span {f}))] at h'
    erw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul, Submodule.Quotient.mk_eq_zero,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h'
    obtain ⟨y, -, hy⟩ := h'
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    rw [← smul_tmul, Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self f), zero_tmul]

/-- A module on which a regular `f` is regular, flat after inverting `f` and modulo `f`, is
flat. -/
theorem of_isLocalizedModule_of_quotient (hf : IsSMulRegular S f) (hM : IsSMulRegular M f)
    {M' : Type*} [AddCommGroup M'] [Module S M'] (iM : M →ₗ[S] M')
    [IsLocalizedModule (Submonoid.powers f) iM] [Module.Flat S M']
    [Module.Flat (S ⧸ Ideal.span {f}) ((S ⧸ Ideal.span {f}) ⊗[S] M)] : Module.Flat S M := by
  classical
  rw [Module.Flat.iff_rTensor_injective']
  intro I
  set A := S ⧸ Ideal.span {f}
  let p : (I →₀ S) →ₗ[S] I := Finsupp.linearCombination S id
  have hp : Function.Surjective p := fun m => ⟨Finsupp.single m 1, by simp [p]⟩
  let ι := (LinearMap.ker p).subtype
  have hex : Function.Exact ι p := LinearMap.exact_subtype_ker_map p
  have hex' := _root_.rTensor_exact (R := S) (M := ↥(LinearMap.ker p)) (N := I →₀ S) (P := I) M hex hp
  have hI : ∀ a : I, f • a = 0 → a = 0 := fun a ha =>
    Subtype.ext (hf ((congrArg (Subtype.val (p := (· ∈ I))) ha).trans (smul_zero f).symm))
  have hbar : Function.Injective (ι.baseChange A) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨k, rfl⟩ : ∃ k : LinearMap.ker p, (1 : A) ⊗ₜ[S] k = z :=
      TensorProduct.mk_surjective S (LinearMap.ker p) A Ideal.Quotient.mk_surjective z
    rw [LinearMap.baseChange_tmul, one_tmul_eq_zero_iff] at hz
    obtain ⟨x, hx⟩ := hz
    refine (one_tmul_eq_zero_iff k).2 ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    refine LinearMap.mem_ker.2 (hI _ ?_)
    rw [← map_smul, hx]
    exact LinearMap.mem_ker.1 k.2
  -- reducing the relations modulo `f` stays injective after tensoring with the module
  have hbarM : Function.Injective ((ι.rTensor M).baseChange A) := by
    have hflat := Module.Flat.rTensor_preserves_injective_linearMap (M := A ⊗[S] M) _ hbar
    let E₁ := AlgebraTensorModule.distribBaseChange S A (LinearMap.ker p) M
    let E₂ := AlgebraTensorModule.distribBaseChange S A (I →₀ S) M
    have hsq : E₂.toLinearMap ∘ₗ (ι.rTensor M).baseChange A =
        (ι.baseChange A).rTensor (A ⊗[S] M) ∘ₗ E₁.toLinearMap := by
      refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext fun a => ?_)
      refine TensorProduct.ext' fun k m => ?_
      simp [E₁, E₂]
    intro a b hab
    exact E₁.injective (hflat ((LinearMap.congr_fun hsq a).symm.trans
      ((congrArg E₂ hab).trans (LinearMap.congr_fun hsq b))))
  have hFM : ∀ w : (I →₀ S) ⊗[S] M, f • w = 0 → w = 0 := by
    intro w hw
    refine (TensorProduct.finsuppScalarLeft S M I).injective ?_
    rw [map_zero]
    refine Finsupp.ext fun i => hM ?_
    show f • _ = f • (0 : M)
    rw [smul_zero]
    have := congrArg (fun z => TensorProduct.finsuppScalarLeft S M I z i) hw
    simpa using this
  have hIM : ∀ z : I ⊗[S] M, f • z = 0 → z = 0 := by
    intro z hz
    obtain ⟨w, rfl⟩ := LinearMap.rTensor_surjective M hp z
    rw [← map_smul] at hz
    obtain ⟨κ, hκ⟩ := (hex' _).1 hz
    let _ : AddCommGroup (↥(LinearMap.ker p) ⊗[S] M) := Module.addCommMonoidToAddCommGroup S
    have h0 : (1 : A) ⊗ₜ[S] κ = 0 := hbarM <| by
      rw [map_zero, LinearMap.baseChange_tmul]
      exact (one_tmul_eq_zero_iff _).2 ⟨w, hκ.symm⟩
    obtain ⟨κ', hκ'⟩ := (one_tmul_eq_zero_iff κ).1 h0
    have hw : w = ι.rTensor M κ' := sub_eq_zero.1 (hFM _ ((smul_sub f _ _).trans (sub_eq_zero.2 (by
      rw [← map_smul]
      exact hκ.symm.trans (congrArg (ι.rTensor M) hκ'.symm)))))
    rw [hw]
    exact hex'.apply_apply_eq_zero κ'
  rw [injective_iff_map_eq_zero]
  intro z hz
  have h1 : (LinearMap.lTensor I iM) z = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := M') I.subtype I.injective_subtype
    rw [map_zero, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, hz, map_zero]
  obtain ⟨⟨_, e, rfl⟩, he⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers f)
    (AlgebraTensorModule.rTensor S I iM) (m := TensorProduct.comm S _ _ z)).1 (by
      refine Eq.trans ?_ ((congrArg (TensorProduct.comm S I M') h1).trans (map_zero _))
      exact LinearMap.rTensor_comm _ z)
  have key : ∀ (e : ℕ) (x : I ⊗[S] M), f ^ e • x = 0 → x = 0 := by
    intro e
    induction e with
    | zero => intro x hx; rwa [pow_zero, one_smul] at hx
    | succ e ih =>
      intro x hx
      exact ih x (hIM _ (by rwa [smul_smul, ← pow_succ']))
  refine key e z ((TensorProduct.comm S I M).injective ?_)
  rw [map_smul, map_zero]
  exact he

end Module.Flat
