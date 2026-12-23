/-
The centred power sums as coordinates for different numbers up to translation.
-/
import Canon.Lemmas.GromovWitten.BranchMap.CentredPowerSum
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Centred power sums as coordinates

The centred power sums of the degrees `2`, …, `k` of `k` different numbers are local coordinates for
these numbers up to translation.

## Main definitions

* `GromovWitten.centredPowerSums`.

## Main results

* `GromovWitten.exists_differentiable_section`: a map with a surjective derivative has a section.
* `GromovWitten.eq_const_of_centredDeriv`, `GromovWitten.exists_section_centredPowerSums`.
-/

open Set Filter Topology Function Module

noncomputable section

namespace GromovWitten

/-- **Sections of submersions.** -/
theorem exists_differentiable_section {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {f : E → F}
    {f' : E →L[ℂ] F} {a : E} (hf : ContDiffAt ℂ 1 f a) (hf' : HasFDerivAt f f' a)
    (hsurj : Surjective f') :
    ∃ β : F → E, β (f a) = a ∧ ∀ᶠ b in 𝓝 (f a), DifferentiableAt ℂ β b ∧ f (β b) = b := by
  have := FiniteDimensional.complete ℂ F
  obtain ⟨J, hJ⟩ := (f' : E →ₗ[ℂ] F).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hsurj)
  set J' : F →L[ℂ] E := LinearMap.toContinuousLinearMap J
  have hg : ContDiffAt ℂ 1 (fun w => f (a + J' w)) 0 :=
    ContDiffAt.comp (g := f) (f := fun w => a + J' w) 0 (by simpa using hf) (by fun_prop)
  have hg' : HasFDerivAt (fun w => f (a + J' w)) ((ContinuousLinearEquiv.refl ℂ F : F ≃L[ℂ] F) :
      F →L[ℂ] F) 0 :=
    (HasFDerivAt.comp (g := f) (f := fun w => a + J' w) (g' := f') (0 : F) (by simpa using hf')
      (J'.hasFDerivAt.const_add a)).congr_fderiv
        (ContinuousLinearMap.ext fun w => LinearMap.congr_fun hJ w)
  have h0 : f (a + J' 0) = f a := by simp
  have hl := hg.localInverse_apply_image hg' one_ne_zero
  have hc := hg.to_localInverse hg' one_ne_zero
  have hr := (hg.hasStrictFDerivAt' hg' one_ne_zero).eventually_right_inverse
  simp only [h0] at hl hc hr
  refine ⟨fun b => a + J' (hg.localInverse hg' one_ne_zero b), by simp [hl], ?_⟩
  filter_upwards [hc.eventually (by simp), hr] with b h₁ h₂
  exact ⟨(J'.differentiableAt.comp b (h₁.differentiableAt one_ne_zero)).const_add a, h₂⟩

variable {k : ℕ}

/-- The centred power sums of the degrees `2`, …, `k` of `k` numbers. -/
def centredPowerSums (x : Fin k → ℂ) (l : Fin (k - 1)) : ℂ :=
  ∑ j, (x j - (∑ i, x i) / k) ^ (l.1 + 2)

/-- They are those of the multiset. -/
theorem centredPowerSums_eq (x : Fin k → ℂ) (l : Fin (k - 1)) :
    centredPowerSums x l = centredPowerSum (l + 2) (Finset.univ.val.map x) := by
  rw [centredPowerSum, powerSum_apply, Multiset.map_map, Multiset.map_map, centredPowerSums]
  simp [Finset.sum]

/-- The differences to the mean. -/
def centring (k : ℕ) (j : Fin k) : (Fin k → ℂ) →L[ℂ] ℂ :=
  .proj j - (k : ℂ)⁻¹ • ∑ i, .proj i

/-- The value of the difference. -/
theorem centring_apply (j : Fin k) (x : Fin k → ℂ) : centring k j x = x j - (∑ i, x i) / k := by
  simp [centring, div_eq_inv_mul]

/-- The derivative of the centred power sums. -/
def centredDeriv (x : Fin k → ℂ) : (Fin k → ℂ) →L[ℂ] Fin (k - 1) → ℂ :=
  .pi fun l => ∑ j, ((l.1 + 2 : ℕ) * centring k j x ^ (l.1 + 1)) • centring k j

/-- The centred power sums are smooth. -/
theorem contDiff_centredPowerSums : ContDiff ℂ 1 (centredPowerSums (k := k)) := by
  refine contDiff_pi.2 fun l => ?_
  unfold centredPowerSums
  fun_prop

/-- The derivative of the centred power sums. -/
theorem hasFDerivAt_centredPowerSums (x : Fin k → ℂ) :
    HasFDerivAt centredPowerSums (centredDeriv x) x := by
  refine hasFDerivAt_pi.2 fun l => ?_
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun (j : Fin k) _ =>
    (centring k j).hasFDerivAt (x := x) |>.pow (l.1 + 2)
  simp only [centring_apply] at h
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [centring_apply]

/-- Numbers killed by the derivative at different numbers are equal. -/
theorem eq_const_of_centredDeriv {x : Fin k → ℂ} (hx : Injective x) {v : Fin k → ℂ}
    (hv : centredDeriv x v = 0) (j : Fin k) : v j = (∑ i, v i) / k := by
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast (Fin.pos j).ne'
  have key := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    (f := fun j => centring k j x) (v := fun j => centring k j v) (fun i i' h => hx (by
      simpa [centring_apply] using h)) fun i => by
      obtain ⟨i, hi⟩ := i
      rcases i with _ | i
      · simp [centring_apply, Finset.sum_sub_distrib, mul_div_cancel₀ _ hk]
      · have h := congrFun hv ⟨i, by omega⟩
        have h2 : ((i + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : i + 2 ≠ 0)
        simp only [centredDeriv, ContinuousLinearMap.coe_pi', FunLike.coe_sum,
          Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply, mul_assoc, ← Finset.mul_sum] at h
        simpa only [mul_comm] using (mul_eq_zero.1 h).resolve_left h2
  have := congrFun key j
  simpa [centring_apply, sub_eq_zero] using this

/-- Different numbers stay different when they move a little. -/
theorem eventually_injective {x : Fin k → ℂ} (hx : Injective x) : ∀ᶠ y in 𝓝 x, Injective y := by
  have h : ∀ᶠ y : Fin k → ℂ in 𝓝 x, ∀ i j, i ≠ j → y i - y j ≠ 0 :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hij : i = j
      · exact Eventually.of_forall fun y h => absurd hij h
      · exact (((continuous_apply i).sub (continuous_apply j)).continuousAt.eventually_ne
          (sub_ne_zero.2 (hx.ne hij))).mono fun y hy _ => hy
  exact h.mono fun y hy i j h' => by_contra fun hij => hy i j hij (sub_eq_zero.2 h')

/-- **Centred power sums are coordinates**: near different numbers they have a section. -/
theorem exists_section_centredPowerSums {x : Fin k → ℂ} (hx : Injective x) :
    ∃ β : (Fin (k - 1) → ℂ) → Fin k → ℂ, β (centredPowerSums x) = x ∧
      ∀ᶠ b in 𝓝 (centredPowerSums x),
        DifferentiableAt ℂ β b ∧ Injective (β b) ∧ centredPowerSums (β b) = b := by
  suffices hsurj : Surjective (centredDeriv x) by
    obtain ⟨β, h1, h2⟩ := exists_differentiable_section contDiff_centredPowerSums.contDiffAt
      (hasFDerivAt_centredPowerSums x) hsurj
    have h3 := h2.self_of_nhds.1.continuousAt.tendsto
    rw [h1] at h3
    exact ⟨β, h1, (h2.and (h3.eventually (eventually_injective hx))).mono fun b h =>
      ⟨h.1.1, h.2, h.1.2⟩⟩
  set D : (Fin k → ℂ) →ₗ[ℂ] Fin (k - 1) → ℂ := (centredDeriv x).toLinearMap
  have hker : LinearMap.ker D ≤ Submodule.span ℂ {fun _ => (1 : ℂ)} := fun v hv => by
    refine Submodule.mem_span_singleton.2 ⟨(∑ i, v i) / k, funext fun j => ?_⟩
    simpa using (eq_const_of_centredDeriv hx hv j).symm
  have h1 : finrank ℂ (LinearMap.ker D) ≤ 1 :=
    (Submodule.finrank_mono hker).trans (finrank_span_le_card _ |>.trans (by simp))
  have h2 : finrank ℂ (LinearMap.range D) + finrank ℂ (LinearMap.ker D) = k := by
    rw [D.finrank_range_add_finrank_ker, finrank_fin_fun]
  have h3 : finrank ℂ (LinearMap.range D) ≤ k - 1 := by
    simpa using Submodule.finrank_le (LinearMap.range D)
  have h4 : LinearMap.range D = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [finrank_fin_fun]
    omega)
  exact LinearMap.range_eq_top.1 h4

end GromovWitten
