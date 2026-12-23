/-
Boxes in the coordinates of a handle with a linear field.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Node
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Inverse
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# Boxes in a handle

Where a field reads `(-a, b)` in the coordinates of a handle, on the bidisc of radii `3/4` and
`1/2`, its flow is linear between points of that bidisc, and the coordinates scaled by a quarter
are a box whose side lies on the orbits of the circle of radius `5/8` thickened by a tenth.

## Main results

* `HandleCalculus.IsInverseNhds.flow_bidisc`;
* `HandleCalculus.IsInverseNhds.isFlowBox_quarter`, `flow_quarter_side`.
-/

noncomputable section

open Set Filter Function Metric Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.IsInverseNhds

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {η : ℂ × ℂ → M} {ηinv : M → ℂ × ℂ}
  {U : Set (ℂ × ℂ)}
  (h : IsInverseNhds 4 η (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) U ηinv)
  (hlin : ∀ q ∈ ball (0 : ℂ) (3 / 4) ×ˢ ball (0 : ℂ) (1 / 2),
    differential (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ηinv (η q) (X (η q)) = (-q.1, q.2))
include h hlin

/-- Between two points of the linear part of a handle the flow is the linear one. -/
theorem flow_bidisc
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    (hφ : IsFlowOf φ X) {q : ℂ × ℂ} {t : ℝ}
    (h0 : q ∈ ball (0 : ℂ) (3 / 4) ×ˢ ball (0 : ℂ) (1 / 2))
    (h1 : boxFlow t q ∈ ball (0 : ℂ) (3 / 4) ×ˢ ball (0 : ℂ) (1 / 2)) :
    φ t (η q) = η (boxFlow t q) := by
  set W : Set (ℂ × ℂ) := ball (0 : ℂ) (3 / 4) ×ˢ ball (0 : ℂ) (1 / 2)
  have hW : IsOpen W := isOpen_ball.prod isOpen_ball
  have hWK : W ⊆ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
    prod_mono ((ball_subset_ball (by norm_num)).trans ball_subset_closedBall)
      ((ball_subset_ball (by norm_num)).trans ball_subset_closedBall)
  have hc : Continuous fun s : ℝ => boxFlow s q := by simp only [boxFlow_apply]; fun_prop
  have hseg : ∀ s ∈ Icc (min 0 t) (max 0 t), boxFlow s q ∈ W := fun s hs => by
    simp only [W, boxFlow_apply, mem_prod, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
      Real.abs_exp] at h0 h1 ⊢
    constructor
    · calc Real.exp (-s) * ‖q.1‖ ≤ Real.exp (-min 0 t) * ‖q.1‖ := by gcongr; exact hs.1
        _ < 3 / 4 := by rcases min_choice 0 t with e | e <;> rw [e] <;> simp [h0.1, h1.1]
    · calc Real.exp s * ‖q.2‖ ≤ Real.exp (max 0 t) * ‖q.2‖ := by gcongr; exact hs.2
        _ < 1 / 2 := by
          rcases max_choice 0 t with e | e
          · rw [e, Real.exp_zero, one_mul]; exact h0.2
          · rw [e]; exact h1.2
  obtain ⟨δ, hδ, hsub⟩ :=
    (isCompact_Icc (a := min 0 t) (b := max 0 t)).exists_thickening_subset_open
      (hW.preimage hc) hseg
  have hIoo : ∀ s ∈ Ioo (min 0 t - δ) (max 0 t + δ), boxFlow s q ∈ W := fun s hs => by
    refine hsub (mem_thickening_iff.2
      ⟨max (min 0 t) (min s (max 0 t)), ⟨le_max_left _ _, max_le min_le_max (min_le_right _ _)⟩,
        ?_⟩)
    rw [Real.dist_eq, abs_lt]
    rcases le_total s (max 0 t) with e | e
    · rw [min_eq_left e]
      rcases le_total (min 0 t) s with e' | e'
      · rw [max_eq_right e']; constructor <;> linarith
      · rw [max_eq_left e']; constructor <;> linarith [hs.1]
    · rw [min_eq_right e, max_eq_right min_le_max]
      constructor <;> linarith [hs.2]
  have hcurve : ∀ s ∈ Ioo (min 0 t - δ) (max 0 t + δ),
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) (fun s => η (boxFlow s q)) s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (η (boxFlow s q)))) := fun s hs => by
    have hWs := hIoo s hs
    have hU := h.subset (hWK hWs)
    have hd : HasDerivAt (fun s => boxFlow s q) (-(boxFlow s q).1, (boxFlow s q).2) s := by
      simp only [boxFlow_apply]
      have e1 := (hasDerivAt_neg s).exp.smul_const q.1
      have e2 := (Real.hasDerivAt_exp s).smul_const q.2
      simpa using e1.prodMk e2
    set B := boxFlow s q
    set P : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) η B
    obtain ⟨v, hv⟩ : ∃ v, P v = X (η B) := (h.bijective_mfderiv B hU).2 _
    have hv' : v = (-B.1, B.2) := by
      rw [← hlin B hWs, ← hv]
      exact (h.mfderiv_inv_apply hU v).symm
    refine ((h.mdifferentiableAt hU).hasMFDerivAt.comp s
      hd.hasFDerivAt.hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.ext fun a : ℝ => ?_)
    change P (a • (-B.1, B.2)) = a • X (η B)
    rw [map_smul, ← hv', hv]
  have h0mem : (0 : ℝ) ∈ Ioo (min 0 t - δ) (max 0 t + δ) :=
    ⟨by linarith [min_le_left (0 : ℝ) t], by linarith [le_max_left (0 : ℝ) t]⟩
  refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0mem (hX.of_le (by simp))
    ((hφ.isIntegralCurve _).isMIntegralCurveOn _)
    (fun s hs => (hcurve s hs).hasMFDerivWithinAt) ?_
    ⟨by linarith [min_le_right (0 : ℝ) t], by linarith [le_max_right (0 : ℝ) t]⟩
  simp [hφ.map_zero]

/-- The coordinates of the handle scaled by a quarter are a box. -/
theorem isFlowBox_quarter
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    (hφ : IsFlowOf φ X) : IsFlowBox φ fun q : ℂ × ℂ => η ((1 / 4 : ℝ) • q) := by
  have hm : ∀ q ∈ (boxDomain : Set (ℂ × ℂ)),
      (1 / 4 : ℝ) • q ∈ ball (0 : ℂ) (3 / 4) ×ˢ ball (0 : ℂ) (1 / 2) := fun q hq => by
    simp only [mem_prod, mem_ball_zero_iff, Prod.smul_fst, Prod.smul_snd, norm_smul]
    constructor <;> norm_num <;> linarith [hq.1, hq.2]
  have hsub : ball (0 : ℂ) (3 / 4) ×ˢ ball (0 : ℂ) (1 / 2) ⊆
      closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
    prod_mono ((ball_subset_ball (by norm_num)).trans ball_subset_closedBall)
      ((ball_subset_ball (by norm_num)).trans ball_subset_closedBall)
  refine ⟨fun q hq => ?_, fun q hq q' hq' e => ?_, fun q hq t ht => ?_⟩
  · exact ((ContinuousLinearEquiv.smulLeft
      (Units.mk0 (1 / 4 : ℝ) (by norm_num)) : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ).toDiffeomorph.isLocalDiffeomorph
        q).comp (K := 𝓡 4) (P := M) (g := η)
      (hg := h.isLocalDiffeomorphAt _ (interior_maximal hsub (isOpen_ball.prod isOpen_ball)
        (hm q hq)))
  · exact smul_right_injective (ℂ × ℂ) (show (1 / 4 : ℝ) ≠ 0 by norm_num)
      (h.injOn (h.subset (hsub (hm q hq))) (h.subset (hsub (hm q' hq'))) e)
  · show φ t (η ((1 / 4 : ℝ) • q)) = η ((1 / 4 : ℝ) • boxFlow t q)
    rw [flow_bidisc h hlin hX hφ (hm q hq) (by rw [map_smul]; exact hm _ ht), map_smul]

/-- The side of the box lies on the orbits of a thickened circle of radius `5/8`. -/
theorem flow_quarter_side
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    (hφ : IsFlowOf φ X) {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    φ (Real.log (5 / 2)) (η ((5 / 8 : ℝ) • a, (1 / 10 : ℝ) • b)) = η ((1 / 4 : ℝ) • (a, b)) := by
  have e : boxFlow (Real.log (5 / 2)) (((5 / 8 : ℝ) • a, (1 / 10 : ℝ) • b) : ℂ × ℂ) =
      (1 / 4 : ℝ) • (a, b) := by
    simp only [boxFlow_apply, Real.exp_neg, Real.exp_log (show (0 : ℝ) < 5 / 2 by norm_num),
      smul_smul, Prod.smul_mk]
    norm_num
  refine (flow_bidisc h hlin hX hφ ⟨?_, ?_⟩ ?_).trans (congrArg η e)
  · rw [mem_ball_zero_iff, norm_smul]; norm_num; linarith
  · rw [mem_ball_zero_iff, norm_smul]; norm_num; linarith [norm_nonneg b]
  · rw [e]
    constructor <;> rw [mem_ball_zero_iff] <;> simp <;> linarith

end HandleCalculus.IsInverseNhds

end
