/-
The flows of a family of compactly supported fields on space.
-/
import Canon.Lemmas.Analysis.BoundedFlow
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Marking

/-!
# Flows of families of fields

A family of fields on space, compactly supported in parameter and point together, has a family of
flows, smooth in time, parameter and point, by diffeomorphisms. A curve along one of the fields
follows the flow of that field.

## Main definitions and results

* `HandleCalculus.Gamma4.IsFlowFamily`, `HandleCalculus.Gamma4.exists_flowFamily`
* `HandleCalculus.Gamma4.IsFlowFamily.eq_of_hasDerivAt`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology NNReal

namespace HandleCalculus.Gamma4

/-- `ψ s t` is the flow for the time `s` of the field `v (t, ·)`. -/
structure IsFlowFamily (v : ℝ × (ℂ × ℝ) → ℂ × ℝ) (ψ : ℝ → ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) :
    Prop where
  contDiff_field : ContDiff ℝ ∞ v
  hasCompactSupport : HasCompactSupport v
  contDiff : ContDiff ℝ ∞ fun q : ℝ × ℝ × (ℂ × ℝ) => ψ q.1 q.2.1 q.2.2
  zero_apply : ∀ t p, ψ 0 t p = p
  hasDerivAt : ∀ s t p, HasDerivAt (fun u => ψ u t p) (v (t, ψ s t p)) s
  add_apply : ∀ s s' t p, ψ (s + s') t p = ψ s t (ψ s' t p)
  symm_apply : ∀ s t p, (ψ s t).symm p = ψ (-s) t p

variable {v : ℝ × (ℂ × ℝ) → ℂ × ℝ} {ψ : ℝ → ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- Compactly supported families of fields have flows. -/
theorem exists_flowFamily (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
    ∃ ψ : ℝ → ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsFlowFamily v ψ := by
  let V : ℝ × (ℂ × ℝ) → ℝ × (ℂ × ℝ) := fun q => (0, v q)
  have hV : ContDiff ℝ ∞ V := contDiff_const.prodMk hv
  have hVc : HasCompactSupport V := by
    exact hvc.comp_left (g := fun w => ((0 : ℝ), w)) rfl
  obtain ⟨κ, hκ⟩ := hV.lipschitzWith_of_hasCompactSupport hVc (by simp)
  obtain ⟨C, hC⟩ := hVc.exists_bound_of_continuous hV.continuous
  obtain ⟨Θ, hΘ, h0, hd, hadd⟩ := SmoothFlow.exists_contDiff_flow_of_bounded hV hκ
    (C := C.toNNReal) fun q => (hC q).trans (Real.le_coe_toNNReal C)
  have hd1 : ∀ q u, HasDerivAt (fun x => (Θ x q).1) 0 u := fun q u =>
    (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℝ)).hasFDerivAt.comp_hasDerivAt u (hd u q)
  have hfst : ∀ u q, (Θ u q).1 = q.1 := fun u q => by
    rw [is_const_of_deriv_eq_zero (fun x => (hd1 q x).differentiableAt)
      (fun x => (hd1 q x).deriv) u 0, h0]
  let θ : ℝ → ℝ → ℂ × ℝ → ℂ × ℝ := fun s t p => (Θ s (t, p)).2
  have hθ : ContDiff ℝ ∞ fun q : ℝ × ℝ × (ℂ × ℝ) => θ q.1 q.2.1 q.2.2 :=
    contDiff_snd.comp hΘ
  have heq : ∀ s t p, Θ s (t, p) = (t, θ s t p) := fun s t p => Prod.ext (hfst s _) rfl
  have hθadd : ∀ s s' t p, θ (s + s') t p = θ s t (θ s' t p) := fun s s' t p => by
    change (Θ (s + s') (t, p)).2 = _
    rw [hadd, heq s']
  have hθ0 : ∀ t p, θ 0 t p = p := fun t p => by simp [θ, h0]
  have hfix : ∀ s t, ContDiff ℝ ∞ (θ s t) := fun s t =>
    hθ.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  refine ⟨fun s t => ⟨⟨θ s t, θ (-s) t, fun p => ?_, fun p => ?_⟩, (hfix s t).contMDiff,
      (hfix (-s) t).contMDiff⟩, hv, hvc, hθ, hθ0, fun s t p => ?_, hθadd, fun _ _ _ => rfl⟩
  · rw [← hθadd, neg_add_cancel, hθ0]
  · rw [← hθadd, add_neg_cancel, hθ0]
  · have h : HasDerivAt (fun u => (Θ u (t, p)).2) (v (Θ s (t, p))) s :=
      (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℝ)).hasFDerivAt.comp_hasDerivAt s (hd s (t, p))
    rwa [heq] at h

namespace IsFlowFamily

variable (h : IsFlowFamily v ψ)
include h

/-- The flows along smooth times and parameters form a path of diffeomorphisms. -/
theorem isDiffeoPath {s t : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t) :
    IsDiffeoPath fun u => ψ (s u) (t u) := by
  refine ⟨h.contDiff.comp ((hs.comp contDiff_fst).prodMk
    ((ht.comp contDiff_fst).prodMk contDiff_snd)), ?_⟩
  simp only [h.symm_apply]
  exact h.contDiff.comp ((hs.comp contDiff_fst).neg.prodMk
    ((ht.comp contDiff_fst).prodMk contDiff_snd))

/-- A curve along a field follows its flow. -/
theorem eq_of_hasDerivAt {t a b : ℝ} {γ : ℝ → ℂ × ℝ} (h0 : (0 : ℝ) ∈ Ioo a b)
    (hγ : ∀ u ∈ Ioo a b, HasDerivAt γ (v (t, γ u)) u) {u : ℝ} (hu : u ∈ Ioo a b) :
    γ u = ψ u t (γ 0) := by
  obtain ⟨κ, hκ⟩ := h.contDiff_field.lipschitzWith_of_hasCompactSupport h.hasCompactSupport
    (by simp)
  have hκt : LipschitzWith κ fun p => v (t, p) := LipschitzWith.of_dist_le_mul fun p q => by
    simpa [Prod.dist_eq] using hκ.dist_le_mul (t, p) (t, q)
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ p => v (t, p)) (s := fun _ => univ)
    (fun _ _ => hκt.lipschitzOnWith) h0 (fun w hw => ⟨hγ w hw, mem_univ _⟩)
    (fun w _ => ⟨h.hasDerivAt w t (γ 0), mem_univ _⟩) (h.zero_apply t (γ 0)).symm hu

/-- Parameters with one field have one flow. -/
theorem congr {t t' : ℝ} (he : ∀ p, v (t, p) = v (t', p)) (s : ℝ) : ψ s t = ψ s t' := by
  refine Diffeomorph.ext fun p => ?_
  have h' := h.eq_of_hasDerivAt (t := t') (γ := fun u => ψ u t p) (u := s)
    (show (0 : ℝ) ∈ Ioo (-|s| - 1) (|s| + 1) from
      ⟨by linarith [abs_nonneg s], by linarith [abs_nonneg s]⟩)
    (fun u _ => he _ ▸ h.hasDerivAt u t p)
    ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
  simpa only [h.zero_apply] using h'

/-- A flow carries its field to itself. -/
theorem fderiv_field (s t : ℝ) (p : ℂ × ℝ) :
    fderiv ℝ (ψ s t) p (v (t, p)) = v (t, ψ s t p) := by
  have h0 := h.hasDerivAt 0 t p
  rw [h.zero_apply] at h0
  have h1 : HasDerivAt (fun u => ψ s t (ψ u t p)) (fderiv ℝ (ψ s t) p (v (t, p))) 0 := by
    have hd := ((ψ s t).contDiff.differentiable (by simp) (ψ 0 t p)).hasFDerivAt
    rw [h.zero_apply] at hd
    exact HasFDerivAt.comp_hasDerivAt_of_eq _ hd h0 (h.zero_apply t p).symm
  have h2 : HasDerivAt (fun u => ψ (s + u) t p) (v (t, ψ (s + 0) t p)) 0 :=
    (h.hasDerivAt (s + 0) t p).comp_const_add s 0
  simp only [h.add_apply, h.zero_apply] at h2
  exact h1.unique h2

end IsFlowFamily

end HandleCalculus.Gamma4

end
