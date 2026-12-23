/-
Critical zeros of the sections of a slab with two saddles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Bumps
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Critical zeros of sections

A small multiple of a fixed function creates no critical zero away from those of a compact family.
A section of a slab with two saddles, changed by amounts which on each box are constant and of the
sign of the bump there, is critical at zeros only at the centres. The second differential of a
graph form at a tangency is non-degenerate with the tangency.

## Main results

* `HandleCalculus.Gamma4.eventually_no_critical_zero`
* `HandleCalculus.Gamma4.SaddlePair.eq_centre_of_critical_section`
* `HandleCalculus.Gamma4.eq_zero_of_graph_hessian`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

/-- A small multiple of a function creates no critical zero in a compact set free of them. -/
theorem eventually_no_critical_zero {G : ℝ × ℂ → ℝ} {Λ : ℂ → ℝ} (hG : ContDiff ℝ ∞ G)
    (hΛ : ContDiff ℝ ∞ Λ) {C : Set ℂ} (hC : IsCompact C)
    (h : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ v ∈ C, G (θ, v) = 0 → fderiv ℝ (fun y => G (θ, y)) v ≠ 0) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ θ ∈ Icc (0 : ℝ) 1, ∀ v ∈ C, G (θ, v) + a * Λ v = 0 →
      fderiv ℝ (fun y => G (θ, y) + a * Λ y) v ≠ 0 := by
  set D : ℝ × (ℝ × ℂ) → ℝ × (ℂ →L[ℝ] ℝ) := fun q => (G q.2 + q.1 * Λ q.2.2,
    (fderiv ℝ G q.2).comp (ContinuousLinearMap.inr ℝ ℝ ℂ) + q.1 • fderiv ℝ Λ q.2.2)
  have hD : Continuous D :=
    ((hG.continuous.comp continuous_snd).add (continuous_fst.mul
      (hΛ.continuous.comp (continuous_snd.comp continuous_snd)))).prodMk
      ((((hG.continuous_fderiv (by simp)).comp continuous_snd).clm_comp continuous_const).add
        (continuous_fst.smul ((hΛ.continuous_fderiv (by simp)).comp
          (continuous_snd.comp continuous_snd))))
  have hslice : ∀ (a θ : ℝ) (v : ℂ),
      fderiv ℝ (fun y => G (θ, y) + a * Λ y) v = (D (a, (θ, v))).2 := fun a θ v => by
    have h1 := (hG.differentiable (by simp) (θ, v)).hasFDerivAt.comp v
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) θ v)
    exact (h1.add ((hΛ.differentiable (by simp) v).hasFDerivAt.const_mul a)).fderiv
  have key : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ C, D (a, q) ≠ 0 := by
    refine (isCompact_Icc.prod hC).eventually_forall_of_forall_eventually fun q hq => ?_
    refine hD.continuousAt.eventually_ne fun h0 => ?_
    have h1 := congrArg Prod.fst h0
    simp only [D, zero_mul, add_zero, Prod.fst_zero] at h1
    refine h q.1 hq.1 q.2 hq.2 h1 ?_
    have h2 := hslice 0 q.1 q.2
    simp only [zero_mul, add_zero] at h2
    rw [h2, show ((0 : ℝ), q.1, q.2) = (0, q) from rfl, h0]
    rfl
  filter_upwards [key] with a ha θ hθ v hv h0 hd
  refine ha (θ, v) ⟨hθ, hv⟩ (Prod.ext h0 ?_)
  rw [← hslice, hd]
  rfl

/-- **The only critical zeros of a changed section** are the centres, where the changes cancel. -/
theorem SaddlePair.eq_centre_of_critical_section (X : SaddlePair) {E : ℂ → ℝ}
    (hE : ContDiff ℝ ∞ E) {e b : Fin 2 → ℝ}
    (he : ∀ i, ∀ w : ℂ, ‖w‖ < 2 → E (X.chart i w) = e i) (hsign : ∀ i, 0 ≤ e i * b i)
    (hout : ∀ v, v ∉ X.chart 0 '' closedBall 0 1 → v ∉ X.chart 1 '' closedBall 0 1 →
      X.planeFun v + E v = 0 → fderiv ℝ (fun y => X.planeFun y + E y) v ≠ 0)
    {v : ℂ} (h0 : X.sectionFun (b 0) (b 1) v + E v = 0)
    (hd : fderiv ℝ (fun y => X.sectionFun (b 0) (b 1) y + E y) v = 0) :
    ∃ i, v = X.chart i 0 ∧ e i + b i * X.factor i = 0 := by
  by_cases hv : v ∈ X.chart 0 '' closedBall 0 1 ∨ v ∈ X.chart 1 '' closedBall 0 1
  · obtain ⟨i, w, hw, rfl⟩ : ∃ i, ∃ w ∈ closedBall (0 : ℂ) 1, X.chart i w = v := by
      rcases hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;> exact ⟨_, w, hw, rfl⟩
    rw [mem_closedBall_zero_iff] at hw
    have hloc : ∀ᶠ u in 𝓝 w, X.sectionFun (b 0) (b 1) (X.chart i u) + E (X.chart i u) =
        X.factor i * (saddleForm u + e i / X.factor i + b i * saddleBump u) := by
      filter_upwards [isOpen_ball.mem_nhds (show w ∈ ball (0 : ℂ) 2 by
        rw [mem_ball_zero_iff]; linarith)] with u hu
      rw [mem_ball_zero_iff] at hu
      rw [X.sectionFun_chart b i hu.le, he i u hu]
      field_simp [(X.factor_pos i).ne']
      ring
    have hF : HasFDerivAt (fun y => X.sectionFun (b 0) (b 1) y + E y) (0 : ℂ →L[ℝ] ℝ)
        (X.chart i w) := by
      rw [← hd]
      exact ((((X.contDiff_sectionFun _ _).add hE).differentiable (by simp)) _).hasFDerivAt
    have h2 : HasFDerivAt
        (fun u => X.factor i * (saddleForm u + e i / X.factor i + b i * saddleBump u))
        (0 : ℂ →L[ℝ] ℝ) w := by
      refine ((hF.comp w ((X.chart i).contDiff.differentiable (by simp) w).hasFDerivAt).congr_fderiv
        (by simp)).congr_of_eventuallyEq ?_
      filter_upwards [hloc] with u hu using hu.symm
    have h3 := ((((contDiff_saddleForm.differentiable (by simp) w).hasFDerivAt.add_const
      (e i / X.factor i)).add ((contDiff_saddleBump.differentiable (by simp)
          w).hasFDerivAt.const_mul
      (b i))).const_mul (X.factor i)).unique h2
    rw [hloc.self_of_nhds] at h0
    obtain ⟨hw0, hcancel⟩ := eq_zero_of_critical_saddle (α := e i / X.factor i) (β := b i)
      (by rw [div_mul_eq_mul_div]; exact div_nonneg (hsign i) (X.factor_pos i).le)
      ((mul_eq_zero.1 h0).resolve_left (X.factor_pos i).ne') fun u => by
        have := DFunLike.congr_fun h3 u
        simp at this
        rw [← mul_add] at this
        exact (mul_eq_zero.1 this).resolve_left (X.factor_pos i).ne'
    refine ⟨i, by rw [hw0], ?_⟩
    field_simp [(X.factor_pos i).ne'] at hcancel
    linarith
  · push Not at hv
    exfalso
    have hev : ∀ᶠ y in 𝓝 v, X.sectionFun (b 0) (b 1) y + E y = X.planeFun y + E y := by
      have hcl : ∀ i, IsClosed (X.chart i '' closedBall 0 1) := fun i =>
        ((isCompact_closedBall _ _).image (X.chart i).contDiff.continuous).isClosed
      filter_upwards [(hcl 0).isOpen_compl.mem_nhds hv.1, (hcl 1).isOpen_compl.mem_nhds hv.2]
        with y h1 h2
      rw [X.sectionFun_of_notMem h1 h2]
    rw [hev.self_of_nhds] at h0
    rw [EventuallyEq.fderiv_eq hev] at hd
    exact hout v hv.1 hv.2 h0 hd

/-- **The second differential of a graph form** is non-degenerate at a non-degenerate tangency. -/
theorem eq_zero_of_graph_hessian {F : ℂ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {η : ℂ → ℝ}
    (hη : ContDiff ℝ ∞ η) {x : ℂ} (hgraph : ∀ᶠ v in 𝓝 x, F (v, η v) = 0)
    (hdη : fderiv ℝ η x = 0) (hhor : ∀ a : ℂ, fderiv ℝ F (x, η x) (a, 0) = 0)
    (hnd : ∀ w : ℂ × ℝ, fderiv ℝ F (x, η x) w = 0 →
      (∀ v : ℂ, fderiv ℝ (fderiv ℝ F) (x, η x) w (v, 0) = 0) → w = 0)
    {w : ℂ} (hw : fderiv ℝ (fderiv ℝ η) x w = 0) : w = 0 := by
  set p : ℂ → ℂ × ℝ := fun v => (v, η v)
  have hηd : Differentiable ℝ η := hη.differentiable (by simp)
  have hη2 : Differentiable ℝ (fderiv ℝ η) := (hη.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp)
  have hpd : ∀ v, HasFDerivAt p ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ η v)) v := fun v =>
    (hasFDerivAt_id v).prodMk (hηd v).hasFDerivAt
  suffices hH : ∀ u : ℂ, fderiv ℝ (fderiv ℝ F) (p x) (w, 0) (u, 0) = 0 by
    simpa using congrArg Prod.fst (hnd (w, 0) (hhor w) hH)
  intro u
  have hz : ∀ᶠ v in 𝓝 x, fderiv ℝ F (p v) (u, fderiv ℝ η v u) = 0 := by
    filter_upwards [hgraph.eventually_nhds] with v hv
    have h1 : HasFDerivAt (fun v => F (p v))
        ((fderiv ℝ F (p v)).comp ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ η v))) v :=
      (hF.differentiable (by simp) (p v)).hasFDerivAt.comp v (hpd v)
    simpa using DFunLike.congr_fun (h1.unique
      ((hasFDerivAt_const (0 : ℝ) v).congr_of_eventuallyEq hv)) u
  have hk : HasFDerivAt (fun v => (u, fderiv ℝ η v u))
      ((0 : ℂ →L[ℝ] ℂ).prod ((ContinuousLinearMap.apply ℝ ℝ u).comp
        (fderiv ℝ (fderiv ℝ η) x))) x :=
    (hasFDerivAt_const u x).prodMk
      ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x (hη2 x).hasFDerivAt)
  have h2 := ((((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (p
      x)).hasFDerivAt.comp
    x (hpd x)).clm_apply hk).unique
    ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hz)
  have h3 := DFunLike.congr_fun h2 w
  simp [hdη, hw] at h3
  rwa [show ((0 : ℂ), (0 : ℝ)) = 0 from rfl, map_zero, zero_add] at h3

end HandleCalculus.Gamma4

end
