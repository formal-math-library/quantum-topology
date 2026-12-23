/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.ParametrisationInverse
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Slides along the interval

A point `(m, t)` of the product of a manifold and the interval slides to `(m, t + s t (u m))`, where
`s t` is a linear form that vanishes at both ends and `u` is a small map.

## Main results

* `FurtherTheory.GraphHQFT.exists_diffeomorph_slide`: slides are diffeomorphisms.
-/

open Set Metric Function
open scoped Manifold ContDiff unitInterval NNReal

namespace FurtherTheory.GraphHQFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s : ℝ → E →L[ℝ] ℝ}

/-- For small `u` the map `t ↦ t + s t u` of the interval has an inverse that depends smoothly on
`u`. -/
theorem exists_contDiffOn_inverse (hs : ContDiffOn ℝ ∞ s (Icc 0 1)) (h₀ : s 0 = 0) (h₁ : s 1 = 0) :
    ∃ δ > 0, ∃ T : E × ℝ → ℝ, ContDiffOn ℝ ∞ T (ball 0 δ ×ˢ Icc 0 1) ∧
      ∀ u ∈ ball (0 : E) δ, ∀ t ∈ Icc (0 : ℝ) 1, t + s t u ∈ Icc (0 : ℝ) 1 ∧
        T (u, t + s t u) = t ∧ T (u, t) ∈ Icc (0 : ℝ) 1 ∧ T (u, t) + s (T (u, t)) u = t := by
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) 1, ‖derivWithin s (Icc 0 1) t‖₊ ≤ K := by
    obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image
      (ContDiffOn.continuousOn_derivWithin hs hI (by simp)).nnnorm
    exact ⟨K, fun t ht => hK ⟨t, ht, rfl⟩⟩
  have hL : LipschitzOnWith K s (Icc 0 1) :=
    Convex.lipschitzOnWith_of_nnnorm_derivWithin_le (convex_Icc _ _)
      (ContDiffOn.differentiableOn hs (by simp)) hK
  let δ : ℝ := (2 * (K + 1))⁻¹
  have hδ : 0 < δ := by positivity
  have hKδ : ∀ u ∈ ball (0 : E) δ, K * ‖u‖ ≤ 1 / 2 := fun u hu => by
    have h : ‖u‖ < δ := mem_ball_zero_iff.1 hu
    have h' : (K + 1 : ℝ) * δ = 1 / 2 := by
      simp only [δ]
      field_simp
    nlinarith [norm_nonneg u, K.2]
  have hc : ∀ u ∈ ball (0 : E) δ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      |s t u - s t' u| ≤ 1 / 2 * |t - t'| := fun u hu t ht t' ht' => by
    have h := (s t - s t').le_opNorm u
    have h' := hL.dist_le_mul t ht t' ht'
    rw [dist_eq_norm, Real.dist_eq] at h'
    change |s t u - s t' u| ≤ _ at h
    nlinarith [hKδ u hu, norm_nonneg u, abs_nonneg (t - t')]
  have hmono : ∀ u ∈ ball (0 : E) δ, StrictMonoOn (fun t => t + s t u) (Icc 0 1) :=
    fun u hu t ht t' ht' h => by
      have h₂ := hc u hu t ht t' ht'
      rw [abs_sub_comm t, abs_of_pos (sub_pos.2 h)] at h₂
      change t + s t u < t' + s t' u
      linarith [(abs_le.1 h₂).2]
  have hmaps : ∀ u ∈ ball (0 : E) δ, MapsTo (fun t => t + s t u) (Icc 0 1) (Icc 0 1) :=
    fun u hu => by
      have h := (hmono u hu).monotoneOn.mapsTo_Icc
      simpa [h₀, h₁] using h
  have hcont : ∀ u, ContinuousOn (fun t => t + s t u) (Icc 0 1) := fun u =>
    continuousOn_id.add (hs.continuousOn.clm_apply continuousOn_const)
  have hsurj : ∀ u, SurjOn (fun t => t + s t u) (Icc 0 1) (Icc 0 1) := fun u => by
    have h := intermediate_value_Icc zero_le_one (hcont u)
    simp only [h₀, h₁, zero_apply, add_zero] at h
    exact h
  let T : E × ℝ → ℝ := fun p => invFunOn (fun t => t + s t p.1) (Icc 0 1) p.2
  have hT : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, T (u, t) ∈ Icc (0 : ℝ) 1 ∧ T (u, t) + s (T (u, t)) u = t :=
    fun u t ht => ⟨invFunOn_mem (hsurj u ht), invFunOn_eq (hsurj u ht)⟩
  refine ⟨δ, hδ, T, ?_, fun u hu t ht => ⟨hmaps u hu ht, ?_, hT u t ht⟩⟩
  · have hTc : ContinuousOn T (ball 0 δ ×ˢ Icc 0 1) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := 2 + 2 * K) fun p hp q hq => ?_).continuousOn
      obtain ⟨hp₁, hp₂⟩ := hT p.1 p.2 hp.2
      obtain ⟨hq₁, hq₂⟩ := hT q.1 q.2 hq.2
      have h₂ := hc p.1 hp.1 _ hp₁ _ hq₁
      have h₃ := (s (T q)).le_opNorm (p.1 - q.1)
      have h₄ := hL.dist_le_mul _ hq₁ 0 (by simp)
      rw [h₀, dist_zero_right, Real.dist_eq, sub_zero, abs_of_nonneg hq₁.1] at h₄
      have h₅ : ‖s (T q)‖ ≤ K := h₄.trans (mul_le_of_le_one_right K.2 hq₁.2)
      have h₆ : ‖p.1 - q.1‖ ≤ dist p q := (dist_eq_norm p.1 q.1).symm.le.trans (le_max_left _ _)
      have h₇ : |p.2 - q.2| ≤ dist p q := (Real.dist_eq p.2 q.2).symm.le.trans (le_max_right _ _)
      rw [map_sub, Real.norm_eq_abs] at h₃
      rw [Real.dist_eq]
      push_cast
      have h₈ : ‖s (T q)‖ * ‖p.1 - q.1‖ ≤ K * dist p q :=
        mul_le_mul h₅ h₆ (norm_nonneg _) K.2
      have h₉ : T p - T q = p.2 - q.2 - (s (T p) p.1 - s (T q) p.1) -
          (s (T q) p.1 - s (T q) q.1) := by
        linarith
      have h₁₀ := (abs_sub _ _).trans (add_le_add_left (abs_sub (p.2 - q.2)
        (s (T p) p.1 - s (T q) p.1)) |s (T q) p.1 - s (T q) q.1|)
      rw [← h₉] at h₁₀
      linarith
    let f : E × ℝ → E × ℝ := fun p => (p.1, p.2 + s p.2 p.1)
    have hf : ContDiffOn ℝ ∞ f (ball 0 δ ×ˢ Icc 0 1) := contDiffOn_fst.prodMk
      (contDiffOn_snd.add ((hs.comp contDiffOn_snd fun p hp => hp.2).clm_apply contDiffOn_fst))
    intro p hp
    have h := hf.contDiffWithinAt_of_leftInverse (n := ⊤) (g := fun p => (p.1, T p)) (y := p)
      (t := ball 0 δ ×ˢ Icc 0 1) le_top (isOpen_ball.uniqueDiffOn.prod hI)
      (continuousOn_fst.prodMk hTc) (fun p hp => ⟨hp.1, (hT p.1 p.2 hp.2).1⟩)
      (fun p hp => Prod.ext rfl (hT p.1 p.2 hp.2).2) hp ?_
    · exact contDiffAt_snd.comp_contDiffWithinAt p h
    obtain ⟨u, y⟩ := p
    have ht := (hT u y hp.2).1
    let t := T (u, y)
    let r := derivWithin s (Icc 0 1) t
    have hr : 1 + r u ≠ 0 := by
      have h₁ := r.le_opNorm u
      have h₂ : ‖r‖ ≤ K := hK t ht
      have h₃ := abs_le.1 (h₁.trans ((mul_le_mul_of_nonneg_right h₂ (norm_nonneg u)).trans
        (hKδ u hp.1)))
      linarith
    let D : E × ℝ →L[ℝ] E × ℝ := (ContinuousLinearMap.fst ℝ E ℝ).prod
      (ContinuousLinearMap.snd ℝ E ℝ + ((s t).comp (ContinuousLinearMap.fst ℝ E ℝ) +
        (((ContinuousLinearMap.toSpanSingleton ℝ r).comp (ContinuousLinearMap.snd ℝ E ℝ)).flip u)))
    have hD : HasFDerivWithinAt f D (ball 0 δ ×ˢ Icc 0 1) (u, t) := by
      have h₁ : HasDerivWithinAt s r (Icc 0 1) t :=
        ((ContDiffOn.differentiableOn hs (by simp)) t ht).hasDerivWithinAt
      have h₂ : HasFDerivWithinAt (fun p : E × ℝ => s p.2) ((ContinuousLinearMap.toSpanSingleton ℝ
          r).comp (ContinuousLinearMap.snd ℝ E ℝ)) (ball 0 δ ×ˢ Icc 0 1) (u, t) :=
        h₁.hasFDerivWithinAt.comp (u, t) hasFDerivWithinAt_snd fun p hp => hp.2
      exact hasFDerivWithinAt_fst.prodMk
        (hasFDerivWithinAt_snd.add (h₂.clm_apply hasFDerivWithinAt_fst))
    let D' : E × ℝ →L[ℝ] E × ℝ := (ContinuousLinearMap.fst ℝ E ℝ).prod
      ((1 + r u)⁻¹ • (ContinuousLinearMap.snd ℝ E ℝ - (s t).comp (ContinuousLinearMap.fst ℝ E ℝ)))
    refine ⟨.equivOfInverse D D' (fun v => ?_) fun v => ?_, ?_⟩
    · refine Prod.ext rfl ?_
      change (1 + r u)⁻¹ * (v.2 + (s t v.1 + v.2 * r u) - s t v.1) = v.2
      field_simp
      ring
    · refine Prod.ext rfl ?_
      change (1 + r u)⁻¹ * (v.2 - s t v.1) + (s t v.1 + (1 + r u)⁻¹ * (v.2 - s t v.1) * r u) = v.2
      field_simp
      ring
    · exact (hD.fderivWithin ((isOpen_ball.uniqueDiffOn.prod hI) _ ⟨hp.1, ht⟩)).symm
  · exact (hmono u hu).injOn (hT u _ (hmaps u hu ht)).1 ht (hT u _ (hmaps u hu ht)).2

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Slides are diffeomorphisms.** -/
theorem exists_diffeomorph_slide (hs : ContDiffOn ℝ ∞ s (Icc 0 1)) (h₀ : s 0 = 0) (h₁ : s 1 = 0) :
    ∃ δ > 0, ∀ {u : M → E}, ContMDiff J 𝓘(ℝ, E) ∞ u → (∀ m, ‖u m‖ < δ) →
      ∃ D : (M × I) ≃ₘ⟮J.prod (𝓡∂ 1), J.prod (𝓡∂ 1)⟯ (M × I), ∀ m t,
        (D (m, t)).1 = m ∧ ((D (m, t)).2 : ℝ) = t + s t (u m) := by
  obtain ⟨δ, hδ, T, hT, H⟩ := exists_contDiffOn_inverse hs h₀ h₁
  refine ⟨δ, hδ, fun {u} hu hm => ?_⟩
  have hm : ∀ m, u m ∈ ball (0 : E) δ := fun m => mem_ball_zero_iff.2 (hm m)
  have hv : ContMDiff (J.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ fun p : M × I => (p.2 : ℝ) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_snd
  have hu' : ContMDiff (J.prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ fun p : M × I => u p.1 := hu.comp contMDiff_fst
  have h₁ : ContMDiff (J.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ fun p : M × I => p.2 + s p.2 (u p.1) :=
    ContMDiff.add hv (ContMDiff.clm_apply
      (ContMDiffOn.comp_contMDiff (contMDiffOn_iff_contDiffOn.2 hs) hv fun p => p.2.2) hu')
  have h₂ : ContMDiff (J.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ fun p : M × I => T (u p.1, p.2) :=
    ContMDiffOn.comp_contMDiff (contMDiffOn_iff_contDiffOn.2 hT) (ContMDiff.prodMk_space hu' hv)
      fun p => ⟨hm _, p.2.2⟩
  exact ⟨{
    toFun := fun p => (p.1, projIcc 0 1 zero_le_one (p.2 + s p.2 (u p.1)))
    invFun := fun p => (p.1, projIcc 0 1 zero_le_one (T (u p.1, p.2)))
    left_inv := fun p => Prod.ext rfl <| by
      obtain ⟨h, h', -⟩ := H _ (hm p.1) p.2 p.2.2
      simp only [projIcc_of_mem _ h, h', projIcc_val]
    right_inv := fun p => Prod.ext rfl <| by
      obtain ⟨-, -, h, h'⟩ := H _ (hm p.1) p.2 p.2.2
      simp only [projIcc_of_mem _ h, h', projIcc_val]
    contMDiff_toFun := contMDiff_fst.prodMk (contMDiffOn_projIcc.comp_contMDiff h₁
      fun p => (H _ (hm p.1) p.2 p.2.2).1)
    contMDiff_invFun := contMDiff_fst.prodMk (contMDiffOn_projIcc.comp_contMDiff h₂
      fun p => (H _ (hm p.1) p.2 p.2.2).2.2.1) }, fun m t => ⟨rfl, congrArg Subtype.val
        (projIcc_of_mem zero_le_one (H _ (hm m) t t.2).1)⟩⟩

end FurtherTheory.GraphHQFT
