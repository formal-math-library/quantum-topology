/-
Diffeomorphisms of four-space supported in a ball are isotopies away from a small ball.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Diffeomorphisms of a ball as isotopies

A diffeomorphism of the space that moves points of a compact subset of the open unit ball only is,
outside any given small ball, the last stage of an isotopy supported in the open unit ball: its
support is shrunk into the small ball, the diffeomorphism is undone there, and the support is
stretched again.

## Main results

* `FurtherNotions.LinkedBalls.exists_supportedFamily_eq_off_ball`: the isotopy.
-/

open scoped ContDiff Topology
open Set Function Metric Filter Manifold

noncomputable section

namespace FurtherNotions.LinkedBalls

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A diffeomorphism with compact support in the open unit ball agrees, off a given small ball,
with the last stage of an isotopy supported in the open unit ball. -/
theorem exists_supportedFamily_eq_off_ball {F : E → E} (hF : ContDiff ℝ ∞ F) (hinj : Injective F)
    (hd : ∀ x, Bijective (fderiv ℝ F x)) {C : Set E} (hC : IsCompact C) (hCb : C ⊆ ball 0 1)
    (hid : ∀ x ∉ C, F x = x) {p : E} {δ : ℝ} (hδ : 0 < δ) (hp : closedBall p δ ⊆ ball 0 1) :
    ∃ Φ : ℝ → E → E, IsSupportedFamily (ball 0 1) Φ ∧ ∀ x ∉ closedBall p δ, Φ 1 x = F x := by
  obtain ⟨r, hr, hCr⟩ := exists_lt_subset_ball hC.isClosed hCb
  -- the ball around the support is moved into the small ball
  let f : ℝ → E → E := fun s y => (1 - s) • y + s • (p + δ • y)
  have hf : ContDiff ℝ ∞ (uncurry f) := by
    refine ((contDiff_const.sub contDiff_fst).smul contDiff_snd).add
      (contDiff_fst.smul (contDiff_const.add (contDiff_const.smul contDiff_snd)))
  have hfe : ∀ s, f s = fun y => (1 - s + s * δ) • y + s • p := fun s => funext fun y => by
    simp only [f]
    module
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s + s * δ ≠ 0 := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | h0
    · norm_num
    · exact (add_pos_of_nonneg_of_pos (sub_nonneg.2 hs.2) (mul_pos h0 hδ)).ne'
  obtain ⟨Ψ, τ, hΨ, -, -, -, hτ1, -, hag⟩ := exists_supportedFamily_extending
    (isCompact_closedBall (0 : E) r) isOpen_univ (subset_univ _) hf.contDiffOn
    (fun y _ => by simp [f]) (isOpen_ball (x := (0 : E)) (ε := 1)) isOpen_empty
    (fun s y hy => hy.1.elim)
    (fun s hs y _ z _ e => by
      simp only [hfe, add_left_inj] at e
      exact smul_right_injective E (hne s hs) e)
    (fun s hs y _ => by
      have h : HasFDerivAt (f s) ((1 - s + s * δ) • ContinuousLinearMap.id ℝ E) y := by
        rw [hfe]
        exact ((hasFDerivAt_id y).const_smul (1 - s + s * δ)).add_const _
      rw [h.fderiv]
      exact ⟨smul_right_injective E (hne s hs), fun v => ⟨(1 - s + s * δ)⁻¹ • v, by
        simp [smul_smul, hne s hs]⟩⟩)
    (fun s hs y hy => Or.inl ((convex_ball (0 : E) 1)
      (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hy).trans_lt hr))
      (hp (mem_closedBall.2 (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
        exact mul_le_of_le_one_right hδ.le ((mem_closedBall_zero_iff.1 hy).trans hr.le))))
      (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)))
  have hΨ1 : ∀ y ∈ C, Ψ 1 y ∈ closedBall p δ := fun y hy => by
    have hyr : ‖y‖ < r := mem_ball_zero_iff.1 (hCr hy)
    rw [(hag.self_of_nhdsSet y (mem_closedBall_zero_iff.2 hyr.le)) 1, hτ1]
    simp only [f, sub_self, zero_smul, zero_add, one_smul, mem_closedBall, dist_eq_norm,
      add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
    exact mul_le_of_le_one_right hδ.le (hyr.trans hr).le
  -- the stretching, conjugated by the diffeomorphism
  have hball : F '' ball 0 1 ⊆ ball (0 : E) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra h
    exact h (by rwa [hinj (hid (F x) fun hc => h (hCb hc))])
  obtain ⟨R, hR, hRF⟩ := hΨ.exists_conj isOpen_ball hF.contDiffOn hinj.injOn fun x _ => hd x
  obtain ⟨Λ, hΛ, hΛΨ⟩ := hΨ.exists_inverse
  refine ⟨fun t x => R t (Λ t x), (hR.mono hball).comp hΛ, fun x hx => ?_⟩
  have hz : Λ 1 x ∉ C := fun h => hx (by simpa only [(hΛΨ 1 x).2] using hΨ1 _ h)
  by_cases hb : Λ 1 x ∈ ball (0 : E) 1
  · have h := hRF 1 _ hb
    rwa [hid _ hz, (hΛΨ 1 x).2] at h
  · have hxb : x ∉ ball (0 : E) 1 := fun h => hb ((hΛ.mem_iff 1 x).2 h)
    show R 1 (Λ 1 x) = F x
    rw [hΛ.eq_of_notMem 1 hxb, (hR.mono hball).eq_of_notMem 1 hxb, hid x fun h => hxb (hCb h)]

end FurtherNotions.LinkedBalls

end
