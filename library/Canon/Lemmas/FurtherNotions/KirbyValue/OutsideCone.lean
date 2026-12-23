/-
Pictures at two cuts that differ at one foot agree away from this foot.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.ShellStep
import Canon.Lemmas.FurtherNotions.KirbyValue.ShrunkCoupon

/-!
# Pictures at two cuts outside a cone

The front boundary of a relative handlebody is cut along two systems of spheres that differ at one
foot of a 1-handle, and between the two spheres the framed link lies in a cone.  Outside this cone
both pictures have the same ribbons, when the coupon inside the larger sphere is shrunk along its
legs.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsShellStep.exists_isShrunkPoint`,
  `FurtherNotions.RelativeHandlebody.OneHandlebody.IsShellStep.exists_isPicturePoint`.
-/

open Set Function Metric Topology TopologicalSpace Skein Filter RibbonGraphB CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

namespace OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {n : ℕ} {g : Fin n → ℝ × ℝ → V.region.Front}
  {ρ ρ' : AttachingMap → Bool → ℝ} {φ : AttachingMap} {e top : Bool} {a b r₀ : ℝ} {Q : Set Space}

namespace IsShellStep

/-- The points of the first picture outside the cone are points of the second one. -/
theorem exists_isShrunkPoint (h : V.IsShellStep g ρ ρ' φ e top a b) (hup : IsUprightFoot φ e r₀)
    (hQ : ∀ v τ ν, ‖v‖ ∈ Icc (ρ φ e) b → V.region.IsFrame (φ e) g v τ ν → φ e v ∈ Q)
    {p τ ν : Space} (hp : V.IsPicturePoint ρ g p τ ν) (hpQ : p ∉ Q) :
    ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k : ℝ,
      V.IsShrunkPoint ρ' ρ g p (x • τ) (y • ν + k • τ) := by
  have key : V.IsShrunkPoint ρ' ρ g p τ ν → ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k : ℝ,
      V.IsShrunkPoint ρ' ρ g p (x • τ) (y • ν + k • τ) := fun h =>
    ⟨1, one_pos, 1, one_pos, 0, by simpa using h⟩
  cases hp with
  | floor hi hz hz' => exact key (.floor hi hz hz')
  | ceiling hi hz hz' => exact key (.ceiling hi hz hz')
  | outside hf hp =>
    by_cases hin : ∃ v, ‖v‖ < ρ' φ e ∧ φ e v = p
    · obtain ⟨v, hv, rfl⟩ := hin
      have hv2 : v ∈ closedBall (0 : Space) 2 := mem_closedBall_zero_iff.2 (hv.le.trans h.lt_two.le)
      obtain ⟨τ', ν', hf', rfl, rfl⟩ := (Region.isFrame_apply_iff h.mem hv2).1 hf
      have hc : ρ φ e ≤ ‖v‖ := not_lt.1 fun h' =>
        hp φ h.mem e (mem_image_of_mem _ (mem_ball_zero_iff.2 h'))
      have hb : b < ‖v‖ := not_le.1 fun h' => hpQ (hQ v τ' ν' ⟨hc, h'⟩ hf')
      have hv0 : 0 < ‖v‖ := h.pos.trans_le hc
      have hρ' : 0 < ρ' φ e := hv0.trans hv
      have hn : ‖(ρ' φ e / ‖v‖) • v‖ = ρ' φ e := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv0.ne']
      obtain ⟨x, hx, y, hy, k, hf''⟩ := (h.isRadialZone_snd v τ' ν' ⟨hb.le, hv.le⟩ hf').2
        (ρ' φ e / ‖v‖) (by positivity) (by rw [hn]; exact ⟨h.snd_lt.le, le_rfl⟩)
      have h1 := IsShrunkPoint.radial (ρ' := ρ) h.mem hf'' hn (a := ‖v‖ / ρ' φ e)
        (by rwa [div_mul_cancel₀ _ hρ'.ne']) ((div_le_one hρ').2 hv.le)
      rw [smul_smul, div_mul_div_cancel₀ hρ'.ne', div_self hv0.ne', one_smul] at h1
      refine ⟨x, hx, y, hy, k, ?_⟩
      have e1 : ∀ u, fderiv ℝ (φ e) ((ρ' φ e / ‖v‖) • v) u = fderiv ℝ (φ e) v u := fun u => by
        rw [hup.fderiv_apply (by rw [hn]; exact h.lt_two), hup.fderiv_apply (hv.trans h.lt_two)]
      rwa [e1, e1, map_smul, map_add, map_smul, map_smul] at h1
    · refine key (.outside hf fun ψ hψ d => ?_)
      by_cases hd : (ψ, d) = (φ, e)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hd
        rintro ⟨v, hv, rfl⟩
        exact hin ⟨v, mem_ball_zero_iff.1 hv, rfl⟩
      · rw [h.eq ψ hψ d hd]
        exact hp ψ hψ d

/-- The points of the second picture outside the cone are points of the first one. -/
theorem exists_isPicturePoint (h : V.IsShellStep g ρ ρ' φ e top a b) (hup : IsUprightFoot φ e r₀)
    (hρ : V.IsCut ρ)
    (hQ : ∀ v τ ν, ‖v‖ ∈ Icc b (ρ' φ e) → V.region.IsFrame (φ e) g v τ ν →
      ∀ x > (0 : ℝ), ‖x • v‖ ∈ Icc (ρ φ e) b → φ e (x • v) ∈ Q)
    {p τ ν : Space} (hp : V.IsShrunkPoint ρ' ρ g p τ ν) (hpQ : p ∉ Q) :
    ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k : ℝ,
      V.IsPicturePoint ρ g p (x • τ) (y • ν + k • τ) := by
  have key : V.IsPicturePoint ρ g p τ ν → ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k : ℝ,
      V.IsPicturePoint ρ g p (x • τ) (y • ν + k • τ) := fun h =>
    ⟨1, one_pos, 1, one_pos, 0, by simpa using h⟩
  -- points outside the first sphere lie in no ball
  have hout : ∀ ψ ∈ V.region.feet, ∀ d v, ‖v‖ ≤ 2 → ρ ψ d ≤ ‖v‖ →
      ∀ χ ∈ V.region.feet, ∀ c, ψ d v ∉ χ c '' ball 0 (ρ χ c) := by
    rintro ψ hψ d v hv2 hv χ hχ c ⟨w, hw, e'⟩
    have hw := mem_ball_zero_iff.1 hw
    obtain ⟨rfl, rfl, rfl⟩ := V.region.isFeet.injective χ hχ ψ hψ c d w
      (mem_closedBall_zero_iff.2 (hw.trans (hρ.mem χ hχ c).2).le) v
      (mem_closedBall_zero_iff.2 hv2) e'
    exact hv.not_gt hw
  cases hp with
  | floor hi hz hz' => exact key (.floor hi hz hz')
  | ceiling hi hz hz' => exact key (.ceiling hi hz hz')
  | outside hf hp =>
    refine key (.outside hf fun ψ hψ d => ?_)
    by_cases hd : (ψ, d) = (φ, e)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hd
      exact fun h' => hp ψ hψ d (image_mono (ball_subset_ball
        (h.lt_fst.trans (h.lt.trans h.snd_lt)).le) h')
    · rw [← h.eq ψ hψ d hd]
      exact hp ψ hψ d
  | @radial ψ hψ d v τ ν hf hv c hc hc' =>
    by_cases hd : (ψ, d) = (φ, e)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hd
      have hρ' : 0 < ρ' ψ d := h.pos.trans (h.lt_fst.trans (h.lt.trans h.snd_lt))
      have hc0 : 0 < c := pos_of_mul_pos_left (h.pos.trans_le hc) hρ'.le
      have hn : ‖c • v‖ = c * ρ' ψ d := by rw [norm_smul, Real.norm_of_nonneg hc0.le, hv]
      have hle : ‖c • v‖ ≤ ρ' ψ d := by
        rw [hn]
        exact mul_le_of_le_one_left hρ'.le hc'
      have hv' : ‖v‖ ∈ Icc b (ρ' ψ d) := by
        rw [hv]
        exact ⟨h.snd_lt.le, le_rfl⟩
      have hb : b < ‖c • v‖ := not_le.1 fun h' =>
        hpQ (hQ v τ ν hv' hf c hc0 ⟨by rwa [hn], h'⟩)
      obtain ⟨x, hx, y, hy, k, hf'⟩ := (h.isRadialZone_snd v τ ν hv' hf).2 c hc0 ⟨hb.le, hle⟩
      have e1 : ∀ u, fderiv ℝ (ψ d) v u = fderiv ℝ (ψ d) (c • v) u := fun u => by
        rw [hup.fderiv_apply (by rw [hv]; exact h.lt_two),
          hup.fderiv_apply (hle.trans_lt h.lt_two)]
      refine ⟨x, hx, y, hy, k, .outside ((Region.isFrame_apply_iff hψ (mem_closedBall_zero_iff.2
        (hle.trans h.lt_two.le))).2 ⟨_, _, hf', ?_, ?_⟩)
        (hout ψ hψ d _ (hle.trans h.lt_two.le) (by rwa [hn]))⟩
      · rw [e1, map_smul]
      · rw [e1, e1, map_add, map_smul, map_smul]
    · rw [h.eq ψ hψ d hd] at hc hv
      have hr := hρ.mem ψ hψ d
      have h0 : 0 < ρ ψ d := by linarith [hr.1]
      obtain rfl : c = 1 := hc'.antisymm (le_of_mul_le_mul_right (by linarith) h0)
      rw [one_smul] at hpQ ⊢
      have hv2 : ‖v‖ ≤ 2 := by
        rw [hv]
        exact hr.2.le
      refine ⟨1, one_pos, 1, one_pos, 0, ?_⟩
      rw [one_smul, one_smul, zero_smul, add_zero]
      exact .outside ((Region.isFrame_apply_iff hψ (mem_closedBall_zero_iff.2 hv2)).2
        ⟨_, _, hf, rfl, rfl⟩) (hout ψ hψ d v hv2 hv.ge)

end IsShellStep

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
