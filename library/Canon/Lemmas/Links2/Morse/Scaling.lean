/-
Multiplying the function of a gradient-like field by a positive number.
-/
import Canon.Lemmas.Links2.Morse.MorseChart
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Gradient-like fields of multiples of a function

A gradient-like field of a function is gradient-like for all its positive multiples, with the same
critical points and the same indices.
-/

open Set Manifold
open scoped Manifold ContDiff Topology

namespace Published2.Morse

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ}
  {ξ : ∀ x : M, TangentSpace I x} {c s : ℝ}

/-- The derivative of a multiple of a function. -/
private theorem hasMFDerivAt_const_mul (c : ℝ) {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    HasMFDerivAt I 𝓘(ℝ, ℝ) (fun x => c * f x) x (c • mfderiv I 𝓘(ℝ, ℝ) f x) :=
  hf.hasMFDerivAt.const_smul c

/-- A function and its multiples have the same critical points. -/
theorem isCriticalPoint_const_mul_iff (hf : MDifferentiable I 𝓘(ℝ, ℝ) f) (hc : c ≠ 0) {x : M} :
    IsCriticalPoint I (fun x => c * f x) x ↔ IsCriticalPoint I f x := by
  have h := hasMFDerivAt_const_mul c (hf x)
  refine ⟨fun h' => ⟨hf x, ?_⟩, fun h' => ⟨h.mdifferentiableAt, h.mfderiv.trans ?_⟩⟩
  · exact (smul_eq_zero.1 (h.mfderiv.symm.trans h'.2)).resolve_left hc
  · rw [h'.2]
    exact smul_zero c

variable [IsManifold I ∞ M] {n k : ℕ} {p : M} {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- The multiples of a centred chart are centred charts. -/
theorem IsCentredChart.smul (h : IsCentredChart I p φ) (hs : s ≠ 0) :
    IsCentredChart I p (φ.transHomeomorph (Homeomorph.smulOfNeZero s hs)) where
  contMDiffOn := (contDiff_const_smul s).contMDiff.comp_contMDiffOn h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm.comp (contDiff_const_smul s⁻¹).contMDiff.contMDiffOn
    fun _ hx => hx
  mem_source := h.mem_source
  apply_eq_zero := by
    show s • φ p = 0
    rw [h.apply_eq_zero, smul_zero]

/-- A multiple of a Morse chart is a Morse chart of a multiple of the function. -/
theorem IsMorseChart.smul (h : IsMorseChart I f p k φ) (hs : s ≠ 0) :
    IsMorseChart I (fun x => s ^ 2 * f x) p k
      (φ.transHomeomorph (Homeomorph.smulOfNeZero s hs)) where
  toIsCentredChart := h.toIsCentredChart.smul hs
  index_le := h.index_le
  apply_eq x hx := by
    rw [h.apply_eq x hx, mul_add, Finset.mul_sum]
    refine congrArg (s ^ 2 * f p + ·) (Finset.sum_congr rfl fun i _ => ?_)
    show _ = if (i : ℕ) < k then -(s * φ x i) ^ 2 else (s * φ x i) ^ 2
    split <;> ring

/-- The multiples of a linear chart are linear charts. -/
theorem IsLinearChart.smul (h : IsLinearChart I ξ p k φ) (hs : s ≠ 0) :
    IsLinearChart I ξ p k (φ.transHomeomorph (Homeomorph.smulOfNeZero s hs)) where
  toIsCentredChart := h.toIsCentredChart.smul hs
  index_le := h.index_le
  mfderiv_apply x hx := by
    have h₁ : HasMFDerivAt I (𝓡 n) (fun x => s • φ x) x (s • mfderiv I (𝓡 n) φ x) :=
      ((h.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hx)).mdifferentiableAt
        (by simp)).hasMFDerivAt.const_smul s
    refine (DFunLike.congr_fun h₁.mfderiv (ξ x)).trans
      ((congrArg (s • ·) (h.mfderiv_apply x hx)).trans ?_)
    refine PiLp.ext fun i => ?_
    show s * (if (i : ℕ) < k then -φ x i else φ x i) = if (i : ℕ) < k then -(s * φ x i) else s * φ x i
    split <;> ring

/-- A gradient-like field of a function is gradient-like for its positive multiples. -/
theorem IsGradientLike.const_mul (h : IsGradientLike I f ξ) (hc : 0 < c) :
    IsGradientLike I (fun x => c * f x) ξ := by
  have hf := h.contMDiff.mdifferentiable (by simp)
  refine ⟨(contDiff_const_smul c).contMDiff.comp h.contMDiff, h.contMDiff_field, fun x hx => ?_, fun p hp => ?_⟩
  · rw [isCriticalPoint_const_mul_iff hf hc.ne'] at hx
    rw [(hasMFDerivAt_const_mul c (hf x)).mfderiv]
    exact mul_pos hc (h.pos x hx)
  · obtain ⟨n, k, φ, h₁, h₂⟩ := h.exists_chart p ((isCriticalPoint_const_mul_iff hf hc.ne').1 hp)
    have hs := (Real.sqrt_pos.2 hc).ne'
    have h₃ := h₁.smul hs
    rw [Real.sq_sqrt hc.le] at h₃
    exact ⟨n, k, _, h₃, h₂.smul hs⟩

/-- At the critical points the index of a function with a gradient-like field is also that of its
positive multiples. -/
theorem IsGradientLike.morseIndexB_const_mul (h : IsGradientLike I f ξ) (hc : 0 < c)
    (hp : IsCriticalPoint I f p) : morseIndexB I (fun x => c * f x) p = morseIndexB I f p := by
  obtain ⟨n, k, φ, h₁, -⟩ := h.exists_chart p hp
  have h₂ := h₁.smul (Real.sqrt_pos.2 hc).ne'
  rw [Real.sq_sqrt hc.le] at h₂
  rw [h₁.morseIndexB_eq, h₂.morseIndexB_eq]

end Published2.Morse
