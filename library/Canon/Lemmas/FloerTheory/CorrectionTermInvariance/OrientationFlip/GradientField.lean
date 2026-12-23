/-
A continuous field along which a smooth function increases.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# A continuous field along which a smooth function increases

A smooth real function has a continuous vector field on which its differential is positive at
every point that is not critical: on the domain of a frame take the sum of the frame fields
weighted by their derivatives, and glue by a partition of unity.

## Main results

* `FloerTheory.CorrectionTermInvariance.continuous_differential`: the differential is continuous
  on continuous families of tangent vectors.
* `FloerTheory.CorrectionTermInvariance.exists_continuous_field`: the field.
-/

open scoped Manifold ContDiff
open Bundle Module Set

noncomputable section

namespace FloerTheory.CorrectionTermInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ}

/-- The differential of a real function, with values in `ℝ`. -/
abbrev differential (f : M → ℝ) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  mfderiv I 𝓘(ℝ, ℝ) f x

variable [IsManifold I ∞ M]

/-- The differential of a smooth function is continuous on a continuous family of vectors. -/
theorem continuousOn_differential (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {Z : Type*} [TopologicalSpace Z]
    {s : Set Z} {b : Z → M} {σ : ∀ z, TangentSpace I (b z)}
    (hσ : ContinuousOn (fun z => (⟨b z, σ z⟩ : TangentBundle I M)) s) :
    ContinuousOn (fun z => differential (I := I) f (b z) (σ z)) s :=
  (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous).comp_continuousOn
    ((hf.continuous_tangentMap (by simp)).comp_continuousOn hσ)

/-- The differential of a smooth function is continuous on a continuous family of vectors. -/
theorem continuous_differential (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {Z : Type*} [TopologicalSpace Z]
    {b : Z → M} {σ : ∀ z, TangentSpace I (b z)}
    (hσ : Continuous fun z => (⟨b z, σ z⟩ : TangentBundle I M)) :
    Continuous fun z => differential (I := I) f (b z) (σ z) :=
  continuousOn_univ.1 (continuousOn_differential hf hσ.continuousOn)

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

/-- A smooth function has a continuous field on which its differential is positive off the
critical points. -/
theorem exists_continuous_field (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ∃ ν : ∀ x : M, TangentSpace I x, Continuous (fun x => (⟨x, ν x⟩ : TangentBundle I M)) ∧
      ∀ x, differential (I := I) f x ≠ 0 → 0 < differential (I := I) f x (ν x) := by
  classical
  let t : ∀ x : M, Set (TangentSpace I x) :=
    fun x => {v | differential (I := I) f x ≠ 0 → 0 < differential (I := I) f x v}
  have ht : ∀ x, Convex ℝ (t x) := fun x v hv w hw a b ha hb hab hx => by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hv' := hv hx
    have hw' := hw hx
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab
      simpa [hab] using hw'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hv') (mul_nonneg hb hw'.le)
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (I := I) (n := (0 : ℕ∞))
    (F_fiber := E)
    (fun x : M => TangentSpace I x) t ht fun x₀ => by
    let e := trivializationAt E (TangentSpace I) x₀
    let b := Module.finBasis ℝ E
    refine ⟨e.baseSet, e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀),
      fun y => ∑ i, differential (I := I) f y (e.localFrame b i y) • e.localFrame b i y, ?_,
      fun y hy hne => ?_⟩
    · refine ContMDiffOn.sum_section fun i _ => ?_
      have hi := (e.contMDiffOn_localFrame_baseSet (I := I) (∞ : ℕ∞ω) b i)
      refine ContMDiffOn.smul_section ?_ (hi.of_le (by simp))
      exact contMDiffOn_zero_iff.2 (continuousOn_differential hf hi.continuousOn)
    · rw [map_sum]
      simp only [map_smul, smul_eq_mul]
      refine Finset.sum_pos' (fun i _ => mul_self_nonneg _) ?_
      by_contra hzero
      refine hne (ContinuousLinearMap.coe_injective ((e.basisAt b hy).ext fun i => ?_))
      rw [← e.localFrame_apply_of_mem_baseSet b hy]
      by_contra hi
      exact hzero ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
  exact ⟨s, s.contMDiff.continuous, hs⟩

end FloerTheory.CorrectionTermInvariance
