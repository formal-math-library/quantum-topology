/-
Sections without zeros of the fixed spaces of a family of involutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Basic

/-!
# Fixed vectors of a family of involutions

Over a star-shaped open set the fixed spaces of a smooth family of linear involutions have a smooth
section without zeros: a fixed vector at one point is moved along the rays by parallel transport.

## Main results

* `FurtherProofs.InstantonKnot.Official.exists_fixed_section_of_starConvex`: the section.
* `FurtherProofs.InstantonKnot.Official.exists_fixed_section`: convex sets.
-/

open scoped ContDiff Topology
open Set FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Sections of the fixed spaces** of a smooth family of involutions over a star-shaped open
set. -/
theorem exists_fixed_section_of_starConvex {D : Set F} (hD : IsOpen D) {x₀ : F} (hx₀ : x₀ ∈ D)
    (hc : StarConvex ℝ x₀ D) {N : F → V →L[ℝ] V} (hN : ContDiffOn ℝ ∞ N D)
    (hinv : ∀ x ∈ D, ∀ v, N x (N x v) = v) (hfix : ∀ x ∈ D, ∃ v, v ≠ 0 ∧ N x v = v) :
    ∃ s : F → V, ContDiffOn ℝ ∞ s D ∧ ∀ x ∈ D, s x ≠ 0 ∧ N x (s x) = s x := by
  obtain ⟨v₀, hv₀, hv₁⟩ := hfix x₀ hx₀
  let p : ℝ × F → F := fun q => x₀ + q.1 • (q.2 - x₀)
  have hp : ContDiff ℝ ∞ p := by fun_prop
  let W : Set (ℝ × F) := {q | q.2 ∈ D ∧ p q ∈ D}
  have hW : IsOpen W := (hD.preimage continuous_snd).inter (hD.preimage hp.continuous)
  have hray : ∀ x ∈ D, ∀ τ ∈ Icc (0 : ℝ) 1, (τ, x) ∈ W := fun x hx τ hτ =>
    ⟨hx, hc.add_smul_sub_mem hx hτ.1 hτ.2⟩
  let B : ℝ × F → V →L[ℝ] V := fun q => -((2 : ℝ)⁻¹ • (fderiv ℝ N (p q) (q.2 - x₀)).comp (N (p q)))
  have hB : ContDiffOn ℝ ∞ B W := by
    have h1 : ContDiffOn ℝ ∞ (fun q => fderiv ℝ N (p q)) W :=
      (hN.fderiv_of_isOpen (m := ∞) hD (by simp)).comp hp.contDiffOn fun q hq => hq.2
    have h2 : ContDiffOn ℝ ∞ (fun q => N (p q)) W := hN.comp hp.contDiffOn fun q hq => hq.2
    exact (((h1.clm_apply (contDiff_snd.sub contDiff_const).contDiffOn).clm_comp h2).const_smul
      (2 : ℝ)⁻¹).neg
  let Γ : ℝ × F → ℝ →L[ℝ] V →L[ℝ] V := fun q =>
    ContinuousLinearMap.smulRightL ℝ ℝ (V →L[ℝ] V) (.id ℝ ℝ) (B q)
  let j : ℝ →L[ℝ] ℝ × F := .inl ℝ ℝ F
  have hΓ : IsFlatAlong j Γ W :=
    { contDiffOn := (ContinuousLinearMap.contDiff _).comp_contDiffOn hB
      curvature_eq_zero := fun q s s' v _ => by
        have h1 : ∀ r, j r = r • j 1 := fun r => by rw [← map_smul, smul_eq_mul, mul_one]
        have h2 : ∀ (T : ℝ →L[ℝ] V →L[ℝ] V) r, T r = r • T 1 := fun T r => by
          rw [← map_smul, smul_eq_mul, mul_one]
        rw [h1 s, h1 s', map_smul, map_smul, h2 (_ • _) s, h2 (_ • _) s', h2 (Γ q) s, h2 (Γ q) s']
        simp only [smul_apply, map_smul]
        module }
  obtain ⟨f, hf, hf0⟩ := exists_isParallelAlong hΓ hW (σ := Prod.fst) (fun q s => by simp [j])
    contDiff_fst (fun q hq τ hτ => by
      have h1 : q - (1 - τ) • j q.1 = (τ * q.1, q.2) := by
        ext <;> simp [j]
        ring
      rw [h1]
      refine ⟨hq.1, ?_⟩
      have h2 := hc.add_smul_sub_mem hq.2 hτ.1 hτ.2
      rwa [show p q - x₀ = q.1 • (q.2 - x₀) by simp [p], smul_smul] at h2)
    (h := fun _ => v₀) contDiffOn_const
  refine ⟨fun x => f (1, x), hf.contDiffOn.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun x hx => hray x hx 1 (right_mem_Icc.2 zero_le_one), fun x hx => ?_⟩
  have hpath : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => (τ, x)) (j 1) τ := fun τ =>
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ x)
  have hg : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ => f (τ, x)) (-B (τ, x) (f (τ, x))) τ := by
    intro τ hτ
    have h1 := ((hf.contDiffOn.contDiffAt (hW.mem_nhds (hray x hx τ hτ))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt τ (hpath τ)
    rw [hf.fderiv_eq _ _ (hray x hx τ hτ)] at h1
    exact h1.congr_deriv (by simp [Γ])
  have hray' : MapsTo (fun τ : ℝ => (τ, x)) (Icc 0 1) W := fun τ hτ => hray x hx τ hτ
  have hBc : ContinuousOn (fun τ => B (τ, x)) (Icc 0 1) :=
    hB.continuousOn.comp (by fun_prop) hray'
  constructor
  · intro h0
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hBc
    have hsym : ∀ τ ∈ Icc (0 : ℝ) 1, 1 - τ ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
      ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have h1 := eq_zero_of_linear (A := fun τ => B (1 - τ, x)) (g := fun τ => f (1 - τ, x))
      (fun τ hτ => hK _ (hsym τ hτ)) (fun τ hτ => by
        have h2 := (hg (1 - τ) (hsym τ hτ)).scomp τ ((hasDerivAt_id τ).const_sub 1)
        rw [neg_one_smul, neg_neg] at h2
        exact h2.hasDerivWithinAt) (by simpa using h0) (right_mem_Icc.2 zero_le_one)
    rw [sub_self, hf0 _ (hray x hx 0 (left_mem_Icc.2 zero_le_one)) rfl] at h1
    exact hv₀ h1
  · let c : ℝ → F := fun τ => p (τ, x)
    have hcD : ∀ τ ∈ Icc (0 : ℝ) 1, c τ ∈ D := fun τ hτ => (hray x hx τ hτ).2
    have hcd : ∀ τ, HasDerivAt c (x - x₀) τ := fun τ =>
      (((hasDerivAt_id τ).smul_const (x - x₀)).const_add x₀).congr_deriv (one_smul _ _)
    have hNc : ∀ τ ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun τ => N (c τ)) (fderiv ℝ N (c τ) (x - x₀)) τ := fun τ hτ =>
      ((hN.contDiffAt (hD.mem_nhds (hcD τ hτ))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt τ (hcd τ)
    have hanti : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ v, fderiv ℝ N (c τ) (x - x₀) (N (c τ) v) +
        N (c τ) (fderiv ℝ N (c τ) (x - x₀) v) = 0 := fun τ hτ v => by
      have h1 := (hNc τ hτ).clm_apply ((hNc τ hτ).clm_apply (hasDerivAt_const τ v))
      have h2 : HasDerivAt (fun τ => N (c τ) (N (c τ) v)) 0 τ :=
        (hasDerivAt_const τ v).congr_of_eventuallyEq
          (((hcd τ).continuousAt.eventually (hD.mem_nhds (hcD τ hτ))).mono fun σ hσ => hinv _ hσ v)
      simpa using h1.unique h2
    have hAc : ContinuousOn (fun τ => -((2 : ℝ)⁻¹ • fderiv ℝ N (c τ) (x - x₀))) (Icc 0 1) := by
      have h1 : ContinuousOn (fun τ => fderiv ℝ N (c τ) (x - x₀)) (Icc 0 1) :=
        ((hN.continuousOn_fderiv_of_isOpen hD (by simp)).comp
          (fun τ _ => (hcd τ).continuousAt.continuousWithinAt) hcD).clm_apply continuousOn_const
      exact (h1.const_smul (2 : ℝ)⁻¹).neg
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hAc
    have h0 : N (c 0) (f (0, x)) - f (0, x) = 0 := by
      rw [hf0 _ (hray x hx 0 (left_mem_Icc.2 zero_le_one)) rfl, show c 0 = x₀ by simp [c, p], hv₁,
        sub_self]
    have h1 := eq_zero_of_linear (g := fun τ => N (c τ) (f (τ, x)) - f (τ, x)) hK
      (fun τ hτ => by
        refine (((hNc τ hτ).clm_apply (hg τ hτ)).sub (hg τ hτ)).hasDerivWithinAt.congr_deriv ?_
        have h2 := hanti τ hτ (N (c τ) (f (τ, x)))
        rw [hinv _ (hcD τ hτ)] at h2
        have h3 : -B (τ, x) (f (τ, x)) =
            (2 : ℝ)⁻¹ • fderiv ℝ N (c τ) (x - x₀) (N (c τ) (f (τ, x))) := neg_neg _
        rw [h3, map_smul, neg_apply, smul_apply, map_sub (fderiv ℝ N (c τ) (x - x₀))]
        linear_combination (norm := module) (2 : ℝ)⁻¹ • h2) h0 (right_mem_Icc.2 zero_le_one)
    rw [show c 1 = x by simp [c, p]] at h1
    exact sub_eq_zero.1 h1

/-- **Sections of the fixed spaces** of a smooth family of involutions over a convex open set. -/
theorem exists_fixed_section {D : Set F} (hD : IsOpen D) (hc : Convex ℝ D) {N : F → V →L[ℝ] V}
    (hN : ContDiffOn ℝ ∞ N D) (hinv : ∀ x ∈ D, ∀ v, N x (N x v) = v)
    (hfix : ∀ x ∈ D, ∃ v, v ≠ 0 ∧ N x v = v) :
    ∃ s : F → V, ContDiffOn ℝ ∞ s D ∧ ∀ x ∈ D, s x ≠ 0 ∧ N x (s x) = s x := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, contDiffOn_const, fun x hx => hx.elim⟩
  · exact exists_fixed_section_of_starConvex hD hx₀ (hc.starConvex hx₀) hN hinv hfix

end FurtherProofs.InstantonKnot.Official

end
