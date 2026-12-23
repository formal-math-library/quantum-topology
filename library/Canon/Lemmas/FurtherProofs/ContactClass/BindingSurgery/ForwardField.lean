/-
A field across the fibres of a submersion to the circle.
-/
import Canon.Lemmas.Manifold.NormalisedField
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Fields across the fibres of a submersion to the circle

A smooth submersion of a manifold to the unit circle has a smooth field along which its angle
increases.

## Main results

* `FurtherProofs.ContactClass.re_conj_mfderiv_eq_zero`: the differential of a map to the unit
  circle is tangent to the circle.
* `FurtherProofs.ContactClass.exists_forwardField`: the field.
-/

open Set Filter Bundle
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The differential of a map to the unit circle is tangent to the circle. -/
theorem re_conj_mfderiv_eq_zero {f : M → ℂ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x)
    (h1 : ∀ y, ‖f y‖ = 1) (v : TangentSpace I x) :
    (conj (f x) * (show ℂ from mfderiv I 𝓘(ℝ, ℂ) f x v)).re = 0 := by
  have hn : HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2) (2 • (innerSL ℝ (f x))) (f x) :=
    (hasStrictFDerivAt_norm_sq (f x)).hasFDerivAt
  have h := mfderiv_comp_apply x hn.differentiableAt.mdifferentiableAt hf v
  have hc : (fun z : ℂ => ‖z‖ ^ 2) ∘ f = fun _ => (1 : ℝ) := funext fun y => by simp [h1 y]
  rw [hc, mfderiv_const, mfderiv_eq_fderiv, hn.fderiv] at h
  have h2 : (0 : ℝ) = (2 • innerSL ℝ (f x)) (show ℂ from mfderiv I 𝓘(ℝ, ℂ) f x v) := h
  generalize (show ℂ from mfderiv I 𝓘(ℝ, ℂ) f x v) = w at h2 ⊢
  rw [smul_apply, innerSL_apply_apply, Complex.inner, nsmul_eq_mul, mul_comm w] at h2
  push_cast at h2
  linarith

/-- The derivative of the angle of `f` along `v`, as a linear functional. -/
theorem exists_linear_im_conj (f : M → ℂ) (x : M) : ∃ A : TangentSpace I x →ₗ[ℝ] ℝ, ∀ v,
    (conj (f x) * (show ℂ from mfderiv I 𝓘(ℝ, ℂ) f x v)).im = A v :=
  ⟨(Complex.imLm ∘ₗ LinearMap.mulLeft ℝ (conj (f x))) ∘ₗ
    (show TangentSpace I x →L[ℝ] ℂ from mfderiv I 𝓘(ℝ, ℂ) f x).toLinearMap, fun _ => rfl⟩

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E]

/-- About a point where a map to the unit circle is regular there is a field along which the angle
increases. -/
theorem exists_local_forwardField {f : M → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f)
    (h1 : ∀ y, ‖f y‖ = 1) {x₀ : M} (h0 : mfderiv I 𝓘(ℝ, ℂ) f x₀ ≠ 0) :
    ∃ U ∈ 𝓝 x₀, ∃ Z : (x : M) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle I M)) U ∧
      ∀ y ∈ U, 0 < (conj (f y) * (show ℂ from mfderiv I 𝓘(ℝ, ℂ) f y (Z y))).im := by
  let L : ℂ →L[ℝ] ℝ := Complex.imCLM ∘L ContinuousLinearMap.mul ℝ ℂ (conj (f x₀))
  have hd : ∀ y (v : TangentSpace I y), mfderiv I 𝓘(ℝ, ℝ) (fun y => L (f y)) y v =
      (conj (f x₀) * (show ℂ from mfderiv I 𝓘(ℝ, ℂ) f y v)).im := fun y v => by
    have h := mfderiv_comp_apply y L.differentiableAt.mdifferentiableAt
      ((hf y).mdifferentiableAt (by simp)) v
    rw [mfderiv_eq_fderiv, L.fderiv] at h
    exact h
  have hreal : ∀ y (v : TangentSpace I y), (show ℂ from mfderiv I 𝓘(ℝ, ℂ) f y v) =
      ((conj (f y) * (show ℂ from mfderiv I 𝓘(ℝ, ℂ) f y v)).im : ℂ) * Complex.I * f y :=
    fun y v => by
    have hre := re_conj_mfderiv_eq_zero ((hf y).mdifferentiableAt (by simp)) h1 v
    generalize (show ℂ from mfderiv I 𝓘(ℝ, ℂ) f y v) = w at hre ⊢
    have he : conj (f y) * w = ((conj (f y) * w).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    rw [← he, mul_right_comm, mul_comm (conj (f y)), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      h1]
    simp
  obtain ⟨U, hU, Z, hZ, hZ1⟩ := Manifold.exists_local_field_mfderiv_eq_one
    (L.contDiff.contMDiff.comp hf) (x₀ := x₀) fun h => h0 <| by
      ext v
      refine (hreal x₀ v).trans ?_
      rw [← hd x₀ v]
      have h2 : mfderiv I 𝓘(ℝ, ℝ) (fun y => L (f y)) x₀ v = (0 : ℝ) := congrArg (fun A => A v) h
      rw [h2]
      exact (congrArg (· * f x₀) (by simp)).trans (zero_mul _)
  have hV : ∀ᶠ y in 𝓝 x₀, 0 < (conj (f x₀) * f y).re := by
    have hc : ContinuousAt (fun y => (conj (f x₀) * f y).re) x₀ :=
      (Complex.continuous_re.comp (continuous_const.mul hf.continuous)).continuousAt
    refine hc.eventually (lt_mem_nhds ?_)
    show 0 < (conj (f x₀) * f x₀).re
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
    simp
  refine ⟨U ∩ {y | 0 < (conj (f x₀) * f y).re}, inter_mem hU hV, Z, hZ.mono inter_subset_left,
    fun y hy => ?_⟩
  have h2 := (hd y (Z y)).symm.trans (hZ1 y hy.1)
  rw [hreal y (Z y)] at h2
  generalize (conj (f y) * (show ℂ from mfderiv I 𝓘(ℝ, ℂ) f y (Z y))).im = s at h2 ⊢
  have h3 : (conj (f x₀) * ((s : ℂ) * Complex.I * f y)).im = s * (conj (f x₀) * f y).re := by
    simp [Complex.mul_im, Complex.mul_re]
    ring
  have h4 : s * (conj (f x₀) * f y).re = 1 := h3.symm.trans h2
  exact (mul_pos_iff_of_pos_right hy.2).1 (h4.symm ▸ one_pos)

variable [T2Space M] [SigmaCompactSpace M]

/-- A submersion to the unit circle has a smooth field along which the angle increases. -/
theorem exists_forwardField {f : M → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) (h1 : ∀ y, ‖f y‖ = 1)
    (hreg : ∀ x, mfderiv I 𝓘(ℝ, ℂ) f x ≠ 0) :
    ∃ Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I M)) ∧
      ∀ x, 0 < (conj (f x) * (show ℂ from mfderiv I 𝓘(ℝ, ℂ) f x (Y x))).im := by
  have ht : ∀ x, Convex ℝ {v : TangentSpace I x |
      0 < (conj (f x) * (show ℂ from mfderiv I 𝓘(ℝ, ℂ) f x v)).im} := fun x => by
    obtain ⟨A, hA⟩ := exists_linear_im_conj (I := I) f x
    simp only [hA]
    exact (convex_Ioi (0 : ℝ)).linear_preimage A
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (TangentSpace I)
    (n := ⊤) _ ht fun x₀ => exists_local_forwardField hf h1 (hreg x₀)
  exact ⟨fun x => s x, s.contMDiff, hs⟩

end FurtherProofs.ContactClass
