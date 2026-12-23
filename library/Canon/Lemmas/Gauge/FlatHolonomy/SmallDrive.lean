/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.GroupODE
import Canon.Lemmas.Manifold.LieGroupModel
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Curves in a compact Lie group with small logarithmic derivative

A curve in a compact Lie group that begins at one and has a small right logarithmic derivative on
`[0, 1]` ends near one.

## Main result

* `LieGroup.exists_forall_mem_of_rightLogDeriv_le`
-/

open Bundle Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

omit [FiniteDimensional ℝ E] in
/-- The derivative of a smooth function in the direction of a right translate is continuous in the
point and the translated vector. -/
theorem continuous_mfderiv_rightTranslate {ρ : G → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) :
    Continuous fun z : G × E => @id ℝ (mfderiv I 𝓘(ℝ, ℝ) ρ z.1 (rightTranslate I z.1 z.2)) := by
  have h1 := contMDiff_parameterField (I := I) (G := G) (V := E) (a := Prod.snd) contDiff_snd
    (c := fun _ => 1) contDiff_const
  have h2 : ContMDiff (𝓘(ℝ, ℝ × E).prod I) 𝓘(ℝ, ℝ) ∞ (ρ ∘ Prod.snd : (ℝ × E) × G → ℝ) :=
    hρ.comp contMDiff_snd
  have h3 := ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ) (n := ∞)).comp
    ((h2.contMDiff_tangentMap le_rfl).comp h1)).continuous
  refine (h3.comp (f := fun z : G × E => (((0 : ℝ), z.2), z.1)) (by fun_prop)).congr fun z => ?_
  have e := congrArg (fun L => L (((1 : ℝ), (0 : E)), rightTranslate I z.1 ((1 : ℝ) • z.2)))
    (mfderiv_comp (I := 𝓘(ℝ, ℝ × E).prod I) (I' := I) (I'' := 𝓘(ℝ, ℝ)) (g := ρ)
      (f := (Prod.snd : (ℝ × E) × G → G)) (((0 : ℝ), z.2), z.1) (hρ.mdifferentiableAt (by simp))
      mdifferentiableAt_snd)
  rw [mfderiv_snd] at e
  refine e.trans ?_
  exact congrArg (fun v : E => (mfderiv I 𝓘(ℝ, ℝ) ρ z.1 (rightTranslate I z.1 v) : ℝ))
    (one_smul ℝ z.2)

variable [CompactSpace G] [T2Space G]

/-- A curve that begins at one and has a small right logarithmic derivative ends near one. -/
theorem exists_forall_mem_of_rightLogDeriv_le {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∃ ε > (0 : ℝ), ∀ (κ : ℝ → G) (b : ℝ → E), κ 0 = 1 →
      (∀ t ∈ Icc (0 : ℝ) 1, HasRightLogDerivAt I κ (b t) t) → (∀ t ∈ Icc (0 : ℝ) 1, ‖b t‖ ≤ ε) →
        κ 1 ∈ V := by
  have : BoundarylessManifold I G := LieGroup.boundarylessManifold I G
  obtain ⟨ρ, hρV⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hV).ex_mem
  have hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ := ρ.contMDiff
  obtain ⟨C, hC⟩ := ((isCompact_univ (X := G)).prod
    (isCompact_closedBall (0 : E) 1)).exists_bound_of_continuousOn
      (continuous_mfderiv_rightTranslate hρ).continuousOn
  set ε : ℝ := (|C| + 1)⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  have hεC : C * ε < 1 := by
    rw [hε, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact (le_abs_self C).trans_lt (lt_add_one _)
  refine ⟨ε, hε0, fun κ b h0 hκ hb => ?_⟩
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖@id ℝ (mfderiv I 𝓘(ℝ, ℝ) ρ (κ t) (rightTranslate I (κ t) (b t)))‖ ≤ C * ε := by
    intro t ht
    let L : E →L[ℝ] ℝ := (mfderiv I 𝓘(ℝ, ℝ) ρ (κ t) : E →L[ℝ] ℝ) ∘L
      (mfderiv I I (fun k : G => k * κ t) 1 : E →L[ℝ] E)
    have h1 : ‖L (ε⁻¹ • b t)‖ ≤ C := hC (κ t, ε⁻¹ • b t) ⟨mem_univ _, by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hε0]
      exact inv_mul_le_one_of_le₀ (hb t ht) hε0.le⟩
    rw [map_smul, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hε0,
      inv_mul_le_iff₀ hε0] at h1
    exact h1.trans_eq (mul_comm _ _)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => ρ (κ t))
      (@id ℝ (mfderiv I 𝓘(ℝ, ℝ) ρ (κ t) (rightTranslate I (κ t) (b t)))) (Icc 0 1) t := by
    intro t ht
    have h1 : HasFDerivAt (fun t => ρ (κ t)) ((mfderiv I 𝓘(ℝ, ℝ) ρ (κ t) : E →L[ℝ] ℝ) ∘L
        ContinuousLinearMap.toSpanSingleton ℝ (@id E (rightTranslate I (κ t) (b t)))) t :=
      hasMFDerivAt_iff_hasFDerivAt.1
        ((hρ.mdifferentiableAt (x := κ t) (by simp)).hasMFDerivAt.comp t (hκ t ht))
    have h2 : (mfderiv I 𝓘(ℝ, ℝ) ρ (κ t) : E →L[ℝ] ℝ)
        ((1 : ℝ) • @id E (rightTranslate I (κ t) (b t))) =
          @id ℝ (mfderiv I 𝓘(ℝ, ℝ) ρ (κ t) (rightTranslate I (κ t) (b t))) :=
      congrArg (fun v : E => (mfderiv I 𝓘(ℝ, ℝ) ρ (κ t) v : ℝ)) (one_smul ℝ _)
    rw [← h2]
    have h3 : HasDerivAt (fun t : ℝ => ρ (κ t)) _ t := HasFDerivAt.hasDerivAt h1
    exact h3.hasDerivWithinAt
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment_01' hd fun t ht =>
    hbound t ⟨ht.1, ht.2.le⟩
  refine hρV (subset_tsupport _ fun h => ?_)
  rw [h, h0, ρ.eq_one, zero_sub, norm_neg, norm_one] at h1
  exact h1.not_gt hεC

end LieGroup
