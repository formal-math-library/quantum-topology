/-
The top component of a perfect balanced form on a full module.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Forms.Product
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Forms.Slices

/-!
# Perfect balanced forms

Let `N` be a full module over `O` with weights in the orbits up to `i`, on which the possible top
components at `i` are the multiples of one form `p` with a value `1`.  A balanced form on `N` that
is perfect over `R` has a unit multiple of `p ⊗ p` as top component.  When the units of `H` come
from `R`, the form may be rescaled so that its top component is `p ⊗ p`.

## Main results

* `WeightSystem.exists_perfect_hasTop`: a perfect form with top component `p ⊗ p`.
-/

noncomputable section

open TensorProduct

namespace FurtherTheory.GinzburgKazhdan.WeightSystem

variable {R H O W L : Type*} [CommRing R] [CommRing H] [Algebra R H] [CommRing O] [Algebra R O]
  [Group W] [MulSemiringAction W H] [SMulCommClass W R H] [Fintype W] [LinearOrder L]
  [LocallyFiniteOrderBot L] {S : WeightSystem R H O W L} {N : Type*} [AddCommGroup N] [Module R N]
  [Module O N] [IsScalarTower R O N]

/-- If the possible top components of a module at an index are the multiples of one form with a
value `1`, those of its square are the multiples of the square of the form. -/
theorem IsTopForm.eq_smul_tensorForm {i : L} {p : N →ₗ[R] H} (hp : S.IsTopForm i p) {v : N}
    (hv : p v = 1) (hpi : ∀ q, S.IsTopForm i q → ∃ a : H, q = a • p) {τ : N ⊗[O] N →ₗ[R] H}
    (hτ : S.IsTopForm i τ) : τ = τ (v ⊗ₜ v) • tensorForm hp.1 hp.1 := by
  refine ext_balanced fun u w ↦ ?_
  obtain ⟨a, ha⟩ := hpi _ (hτ.pull (TensorProduct.mk O N N u))
  obtain ⟨b, hb⟩ := hpi _ (hτ.pull ((TensorProduct.mk O N N).flip v))
  have h₁ : τ (u ⊗ₜ w) = a * p w := LinearMap.congr_fun ha w
  have h₂ : τ (u ⊗ₜ v) = a * p v := LinearMap.congr_fun ha v
  have h₃ : τ (u ⊗ₜ v) = b * p u := LinearMap.congr_fun hb u
  have h₄ : τ (v ⊗ₜ v) = b * p v := LinearMap.congr_fun hb v
  rw [hv, mul_one] at h₂ h₄
  rw [h₁, ← h₂, h₃, h₄, LinearMap.smul_apply, tensorForm_tmul, smul_eq_mul, mul_assoc]

/-- **Top components of perfect forms.**  A full module with a balanced form that is perfect over
`R` has one whose top component is the square of a given form. -/
theorem exists_perfect_hasTop [IsDomain H] [FaithfulSMul R H] [Algebra.IsInvariant R H W]
    (hN : S.IsFull N) {i : L}
    (hNi : ∀ z : N →ₗ[R] R, extendForm H z ∈ weightForms N (S.weights (Finset.Iic i)))
    {p : N →ₗ[R] H} (hp : S.IsTopForm i p) {v : N} (hv : p v = 1)
    (hpi : ∀ q, S.IsTopForm i q → ∃ a : H, q = a • p)
    (hH : ∀ a : H, IsUnit a → ∃ r : R, IsUnit r ∧ algebraMap R H r = a) {c : N ⊗[O] N →ₗ[R] R}
    (hc : Function.Bijective fun u : N ↦ pullForm (TensorProduct.mk O N N u) c) :
    ∃ c' : N ⊗[O] N →ₗ[R] R,
      (Function.Bijective fun u : N ↦ pullForm (TensorProduct.mk O N N u) c') ∧
        S.HasTop i (extendForm H c') (tensorForm hp.1 hp.1) := by
  obtain ⟨ξ, -, -, -, hξ, -⟩ := S.exists_wall i
  have hci : extendForm H c ∈ weightForms (N ⊗[O] N) (S.weights (Finset.Iic i)) :=
    mem_weightForms_of_forall_slice (hξ 0) fun w ↦
      hNi (pullForm ((TensorProduct.mk O N N).flip w) c)
  obtain ⟨α, hα⟩ := S.exists_hasTop hci
  obtain ⟨z, hz⟩ := exists_hasTop_tensorForm hN hN i hp hp
  choose φ hφ using fun u ↦ hc.2 (pullForm (TensorProduct.mk O N N u) z)
  have hφ (u w : N) : c (φ u ⊗ₜ w) = z (u ⊗ₜ w) := LinearMap.congr_fun (hφ u) w
  have hc₁ {u u' : N} (h : ∀ w, c (u ⊗ₜ w) = c (u' ⊗ₜ w)) : u = u' := hc.1 (LinearMap.ext h)
  let Φ : N →ₗ[O] N :=
    { toFun := φ
      map_add' := fun u u' ↦ hc₁ fun w ↦ by rw [add_tmul, map_add, hφ, hφ, hφ, add_tmul, map_add]
      map_smul' := fun x u ↦ hc₁ fun w ↦ by rw [RingHom.id_apply, hφ, smul_tmul, smul_tmul, hφ] }
  have hcz : pullForm (Φ.rTensor N) (extendForm H c) = extendForm H z :=
    ext_balanced fun u w ↦ congrArg (algebraMap R H) (hφ u w)
  have h₁ := LinearMap.congr_fun ((hcz ▸ hα.pull (Φ.rTensor N)).unique hz) (v ⊗ₜ v)
  have h₂ := hp.eq_smul_tensorForm hv hpi hα.isTopForm
  rw [h₂] at h₁
  simp only [pullForm_apply, LinearMap.rTensor_tmul, LinearMap.smul_apply, tensorForm_tmul, hv,
    mul_one, smul_eq_mul] at h₁
  obtain ⟨r, hr, hrα⟩ := hH _ (IsUnit.of_mul_eq_one _ h₁)
  obtain ⟨s, hs⟩ := hr.exists_left_inv
  refine ⟨s • c, ?_, ?_⟩
  · have hu : Function.Bijective fun z : N →ₗ[R] R ↦ s • z :=
      ⟨fun z z' h ↦ by simpa [smul_smul, mul_comm r s, hs] using congrArg (r • ·) h,
        fun z ↦ ⟨r • z, by simp [smul_smul, hs]⟩⟩
    exact hu.comp hc
  · have h₃ := hα.smul (algebraMap R H s)
    rw [h₂, ← hrα, smul_smul, ← map_mul, hs, map_one, one_smul, algebraMap_smul, ← map_smul] at h₃
    exact h₃

end FurtherTheory.GinzburgKazhdan.WeightSystem
