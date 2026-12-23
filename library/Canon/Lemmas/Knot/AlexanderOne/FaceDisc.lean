/-
A thickened disc of the 4-ball with prescribed coordinates near its boundary circle.
-/
import Canon.Lemmas.Knot.AlexanderOne.FramedDisc
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Discs with prescribed collar

A thickened disc on a knot is radial over the knot near the boundary circle, with fibres the
lines along two fields.  Coordinates `f (t, v)` around the knot with the same
differential at `v = 0` replace these lines there: near the core the change is of second order
in `v`, so the core and the regularity along it stay.

## Main results

* `Knot.AlexanderOne.exists_disc_with_collar`: the disc with the collar given by `f`.
-/

open scoped ContDiff Topology
open Set Real Function Filter Metric

noncomputable section

namespace Knot.AlexanderOne

variable {f : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
  {c u w : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The point moved from the line coordinates towards the coordinates `f`, the amount changing
from `0` at radius `α` to `1` at radius `β`. -/
def collarBlend (f : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (c u w : ℝ → EuclideanSpace ℝ (Fin 3)) (α β : ℝ)
    (q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  (c q.2.1 + q.2.2 0 • u q.2.1 + q.2.2 1 • w q.2.1) +
    ramp α β q.1 • (f q.2 - (c q.2.1 + q.2.2 0 • u q.2.1 + q.2.2 1 • w q.2.1))

/-- The blend is smooth. -/
theorem contDiff_collarBlend (hf : ContDiff ℝ ∞ f) (hc : ContDiff ℝ ∞ c) (hu : ContDiff ℝ ∞ u)
    (hw : ContDiff ℝ ∞ w) (α β : ℝ) : ContDiff ℝ ∞ (collarBlend f c u w α β) := by
  have ht : ContDiff ℝ ∞ fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => q.2.1 :=
    contDiff_fst.comp contDiff_snd
  have hv : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => q.2.2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hlin := ((hc.comp ht).add ((hv 0).smul (hu.comp ht))).add ((hv 1).smul (hw.comp ht))
  exact hlin.add (((contDiff_ramp α β).comp contDiff_fst).smul
    ((hf.comp contDiff_snd).sub hlin))

/-- Along the core the differential of the blend is that of the line coordinates. -/
theorem hasFDerivAt_collarBlend (hf : ContDiff ℝ ∞ f) (hc : ContDiff ℝ ∞ c)
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (hf0 : ∀ t, f (t, 0) = c t)
    (hfd : ∀ t x, fderiv ℝ (fun v => f (t, v)) 0 x = x 0 • u t + x 1 • w t)
    (α β r t : ℝ) :
    ∃ L : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (collarBlend f c u w α β) L (r, t, 0) ∧
      ∀ x, L x = x.2.1 • deriv c t + x.2.2 0 • u t + x.2.2 1 • w t := by
  let P : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  let T : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)
  let V : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)
  set x₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) := (r, t, 0)
  have hd : ∀ {g : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ g →
      HasFDerivAt (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => g q.2.1)
        (((1 : ℝ →L[ℝ] ℝ).smulRight (deriv g t)).comp T) x₀ := fun hg =>
    HasFDerivAt.comp x₀ (g := _) (((hg.differentiable (by simp)) t).hasDerivAt.hasFDerivAt)
      (T.hasFDerivAt (x := x₀))
  have hline := ((hd hc).add ((((P 0).comp V).hasFDerivAt (x := x₀)).smul (hd hu))).add
    ((((P 1).comp V).hasFDerivAt (x := x₀)).smul (hd hw))
  -- the differential of the coordinates
  have hf' : HasFDerivAt f (fderiv ℝ f (t, 0)) (t, 0) :=
    ((hf.differentiable (by simp)) _).hasFDerivAt
  have hF : HasFDerivAt (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => f q.2)
      ((fderiv ℝ f (t, 0)).comp (ContinuousLinearMap.snd ℝ ℝ _)) x₀ :=
    hf'.comp x₀ (ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 2))).hasFDerivAt
  have hsplit : ∀ a x, fderiv ℝ f (t, 0) (a, x) = a • deriv c t + (x 0 • u t + x 1 • w t) := by
    intro a x
    have h1 := (hf'.comp t (hasFDerivAt_prodMk_left t (0 : EuclideanSpace ℝ (Fin 2)))).unique
      ((show f ∘ (fun s => (s, 0)) = c from funext hf0) ▸
        ((hc.differentiable (by simp)) t).hasDerivAt.hasFDerivAt)
    have h2 := (hf'.comp (0 : EuclideanSpace ℝ (Fin 2))
      (hasFDerivAt_prodMk_right t (0 : EuclideanSpace ℝ (Fin 2)))).fderiv
    have h1' := congrArg (fun L => L a) h1
    have h2' := congrArg (fun L => L x) h2
    simp only [Function.comp_def, hfd] at h2'
    simp [show (f ∘ fun s => (s, (0 : EuclideanSpace ℝ (Fin 2)))) = c from funext hf0] at h1' h2'
    rw [show ((a, x) : ℝ × EuclideanSpace ℝ (Fin 2)) = (a, 0) + (0, x) by simp, map_add, h1',
      ← h2']
  have hdiff := hF.sub hline
  have hramp : HasFDerivAt (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => ramp α β q.1) _ x₀ :=
    HasFDerivAt.comp x₀ (g := ramp α β)
      (((contDiff_ramp α β).differentiable (by simp)) r).hasFDerivAt
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 2))).hasFDerivAt
  refine ⟨_, hline.add (hramp.smul hdiff), fun x => ?_⟩
  obtain ⟨a, b, x⟩ := x
  simp [x₀, P, T, V, hsplit, hf0]
  exact Or.inr (by module)

/-- **Discs with a given collar.**  A smooth map of the plane and a fibre with bijective
differential on the core, which maps the open disc into the ball of radius `R` and near the
boundary is radial over `c` with the lines along `u` and `w`, can be changed near the boundary,
keeping the core, to one that is radial there over coordinates `f` with the same differential at
`v = 0`, and is regular and inside for all small `v`. -/
theorem exists_disc_with_collar
    {G : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)}
    (hG : ContDiff ℝ ∞ G) (hc : ContDiff ℝ ∞ c) (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (hcp : Periodic c (2 * π)) (hup : Periodic u (2 * π)) (hwp : Periodic w (2 * π))
    (hind : ∀ t, LinearIndependent ℝ ![deriv c t, u t, w t])
    (hf : ContDiff ℝ ∞ f) (hfp : ∀ v, Periodic (fun t => f (t, v)) (2 * π))
    (hf0 : ∀ t, f (t, 0) = c t)
    (hfd : ∀ t x, fderiv ℝ (fun v => f (t, v)) 0 x = x 0 • u t + x 1 • w t)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hbij : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, Bijective (fderiv ℝ G (p, 0)))
    (hin : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖G (p, 0)‖ < R)
    (hcol : ∀ r, 1 - δ < r → ∀ t v,
      G (polarPoint r t, v) = depthPoint (c t + v 0 • u t + v 1 • w t, R - 1 + r)) :
    ∃ (H : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4))
      (δ' ε : ℝ), 0 < δ' ∧ δ' < 1 ∧ 0 < ε ∧ ContDiff ℝ ∞ H ∧
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ v, ‖v‖ < ε →
        Bijective (fderiv ℝ H (p, v))) ∧
      (∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ v, ‖v‖ < ε → ‖H (p, v)‖ < R) ∧
      (∀ r, 1 - δ' < r → ∀ t v, H (polarPoint r t, v) = (R - 1 + r) •
        (stereoInv (f (t, v)) : EuclideanSpace ℝ (Fin 4))) ∧
      ∀ p, H (p, 0) = G (p, 0) := by
  obtain ⟨d, hd, hdδ, hdR⟩ : ∃ d, 0 < d ∧ d ≤ δ ∧ d ≤ R :=
    ⟨min δ R, lt_min hδ hR, min_le_left _ _, min_le_right _ _⟩
  let F : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) := fun q =>
    depthPoint (collarBlend f c u w (1 - d / 2) (1 - d / 4) q, R - 1 + q.1)
  have hFs : ContDiff ℝ ∞ F := contDiff_depthPoint.comp
    ((contDiff_collarBlend hf hc hu hw _ _).prodMk (by fun_prop))
  have hFp : ∀ r v, Periodic (fun t => F (r, t, v)) (2 * π) := fun r v t => by
    simp only [F, collarBlend, hcp t, hup t, hwp t, hfp v t]
  have hlow : ∀ p : EuclideanSpace ℝ (Fin 2), 1 - δ < ‖p‖ → ‖p‖ ≤ 1 - d / 2 → ∀ v,
      polarMap F (p, v) = G (p, v) := fun p hp hp' v => by
    have hp0 : 0 < ‖p‖ := by linarith
    obtain ⟨t, ht⟩ : ∃ t, p = polarPoint ‖p‖ t := ⟨_, (polarPoint_norm_arg p).symm⟩
    rw [ht, polarMap_polarPoint hFp hp0, hcol _ hp]
    simp [F, collarBlend, ramp_of_le (show 1 - d / 2 < 1 - d / 4 by linarith) hp']
  classical
  let H : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) :=
    fun q => if ‖q.1‖ ≤ 1 - 3 * d / 4 then G q else polarMap F q
  have hHin : ∀ q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ‖q.1‖ ≤ 1 - d / 2 → H q = G q := fun q hq => by
    by_cases h : ‖q.1‖ ≤ 1 - 3 * d / 4
    · exact if_pos h
    · exact (if_neg h).trans (hlow q.1 (by linarith [not_le.1 h]) hq q.2)
  have hout : ∀ q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      1 - 3 * d / 4 < ‖q.1‖ → H =ᶠ[𝓝 q] polarMap F := fun q hq => by
    filter_upwards [(isOpen_lt continuous_const continuous_fst.norm).mem_nhds hq] with q' hq'
    exact if_neg (not_le.2 hq')
  have hinev : ∀ q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ‖q.1‖ < 1 - d / 2 → H =ᶠ[𝓝 q] G := fun q hq => by
    filter_upwards [(isOpen_lt continuous_fst.norm continuous_const).mem_nhds hq] with q' hq'
    exact hHin q' hq'.le
  have hHs : ContDiff ℝ ∞ H := contDiff_iff_contDiffAt.2 fun q => by
    rcases lt_or_ge ‖q.1‖ (1 - d / 2) with h | h
    · exact hG.contDiffAt.congr_of_eventuallyEq (hinev q h)
    · refine (contDiffAt_polarMap hFs hFp fun h0 => ?_).congr_of_eventuallyEq
        (hout q (by linarith))
      rw [h0, norm_zero] at h
      linarith
  -- the differential along the core
  have hbij0 : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Injective (fderiv ℝ H (p, 0)) := fun p hp => by
    rcases lt_or_ge ‖p‖ (1 - d / 2) with h | h
    · rw [(hinev (p, 0) h).fderiv_eq]
      exact (hbij p hp).1
    have hr : 0 < R - 1 + ‖p‖ := by linarith
    set t := (toComplex p).arg
    have hp' : p = polarPoint ‖p‖ t := (polarPoint_norm_arg p).symm
    obtain ⟨L, hL, hLv⟩ := hasFDerivAt_collarBlend hf hc hu hw hf0 hfd (1 - d / 2)
      (1 - d / 4) ‖p‖ t
    have hFd : HasFDerivAt F _ (‖p‖, t, 0) :=
      ((contDiff_depthPoint.differentiable (by simp)) _).hasFDerivAt.comp (‖p‖, t, 0)
        (hL.prodMk (((ContinuousLinearMap.fst ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 2))).hasFDerivAt
          (x := (‖p‖, t, 0))).const_add (R - 1)))
    rw [(hout (p, 0) (by linarith)).fderiv_eq, hp']
    refine (bijective_fderiv_polarMap hFs hFp (by simp) (by linarith) ?_).1
    rw [hFd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have hx' := injective_fderiv_depthPoint (q := (_, R - 1 + ‖p‖)) hr
      (hx.trans (map_zero _).symm)
    obtain ⟨a, b, v⟩ := x
    simp [hLv] at hx'
    obtain ⟨hx', rfl⟩ := hx'
    have hli := Fintype.linearIndependent_iff.1 (hind t) ![b, v 0, v 1] (by
      simpa [Fin.sum_univ_three] using hx')
    have hv : v = 0 := PiLp.ext fun i => by
      fin_cases i
      · simpa using hli 1
      · simpa using hli 2
    simpa [hv] using hli 0
  have hev : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, Injective (fderiv ℝ H (p, v))) ∧
      ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 - d / 2), ‖G (p, v)‖ < R := by
    refine (IsCompact.eventually_forall_of_forall_eventually (isCompact_closedBall _ _)
      fun p hp => ?_).and (IsCompact.eventually_forall_of_forall_eventually
        (isCompact_closedBall _ _) fun p hp => ?_)
    · have hc : Continuous fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
          fderiv ℝ H (z.2, z.1) :=
        (hHs.continuous_fderiv (by simp)).comp (continuous_snd.prodMk continuous_fst)
      exact (hc.continuousAt (x := (0, p))).preimage_mem_nhds
        (ContinuousLinearMap.isOpen_injective.mem_nhds (hbij0 p hp))
    · have hc : Continuous fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
          ‖G (z.2, z.1)‖ :=
        (hG.continuous.comp (continuous_snd.prodMk continuous_fst)).norm
      exact (hc.continuousAt (x := (0, p))).eventually_mem (Iio_mem_nhds
        (show ‖G (p, 0)‖ < R from hin p (mem_ball_zero_iff.2
          ((mem_closedBall_zero_iff.1 hp).trans_lt (by linarith)))))
  obtain ⟨ε, hε, hεv⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨H, d / 4, ε, by linarith, by linarith, hε, hHs, fun p hp v hv => ?_,
    fun p hp v hv => ?_, fun r hr t v => ?_, fun p => ?_⟩
  · have h := (hεv (by rwa [dist_zero_right])).1 p hp
    exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ H (p, v) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 4))) (by simp)).1 h⟩
  · rw [mem_ball_zero_iff] at hp
    rcases le_or_gt ‖p‖ (1 - d / 2) with h | h
    · rw [hHin (p, v) h]
      exact (hεv (by rwa [dist_zero_right])).2 p (mem_closedBall_zero_iff.2 h)
    · rw [(hout (p, v) (by linarith)).eq_of_nhds]
      show ‖depthPoint (_, R - 1 + ‖p‖)‖ < R
      rw [norm_depthPoint (show (0 : ℝ) ≤ (_, R - 1 + ‖p‖).2 by simp; linarith)]
      simp only
      linarith
  · rw [(hout _ (by rw [norm_polarPoint (by linarith)]; linarith)).eq_of_nhds,
      polarMap_polarPoint hFp (by linarith)]
    simp [F, collarBlend, depthPoint, ramp_of_ge (show 1 - d / 2 < 1 - d / 4 by linarith) hr.le]
  · rcases le_total ‖p‖ (1 - d / 2) with h | h
    · exact hHin (p, 0) h
    have hp := (polarPoint_norm_arg p).symm
    rw [(hout (p, 0) (by linarith)).eq_of_nhds, hp, polarMap_polarPoint hFp (by linarith),
      hcol _ (by linarith)]
    simp [F, collarBlend, hf0]

end Knot.AlexanderOne
