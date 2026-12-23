/-
The numbers of legs of the coupons of a framed link that follows the legs of the standard form.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.StandingFans
import Canon.Lemmas.FurtherNotions.KirbyValue.FrameMap
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.LegTangle

/-!
# The legs of the coupons

The cores that follow the legs of the standard form cross the spheres round the feet of the
1-handles where the legs do.  So they determine the numbers of legs of the coupons in the picture.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.FollowsLegs.legCount_floor`,
  `FurtherNotions.RelativeHandlebody.Region.FollowsLegs.legCount_standing`,
  `FurtherNotions.RelativeHandlebody.Region.FollowsLegs.legCount_ceiling`
-/

open Set Function Metric Topology Skein RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {s m t n : ℕ} {k : ℕ → ℕ} {h w : ℝ} {hh : 2 < h}
  {b : Fin n → ℝ × ℝ → (standingBase s m t hh).region.Front}

/-- The cores cross the spheres round the foot of a 1-handle on its strands. -/
theorem Region.FollowsLegs.exists_isFrame_iff
    (hL : (standingBase s m t hh).region.FollowsLegs s m t k h w b)
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (b i)) (h4 : 4 ≤ h) (e : Stand s m t) (d : Bool)
    {v : Space} (hv : ‖v‖ ∈ Ioo (1 / 2 : ℝ) 2) : (∃ τ ν, (standingBase s m t hh).region.IsFrame
      (standardFoot e.number (e.level h) d) b v τ ν) ↔
        ∃ j : Fin (e.count k), v = cableRay e.side ((Strand.shift ⟨e, j⟩, 0), Real.logb 2 ‖v‖) := by
  have hv2 : v ∈ closedBall (0 : Space) 2 := mem_closedBall_zero_iff.2 hv.2.le
  constructor
  · rintro ⟨τ, ν, hF⟩
    obtain ⟨τ', ν', hF'⟩ : ∃ τ' ν', (standingBase s m t hh).region.IsFrame id b
        (standardFoot e.number (e.level h) d v) τ' ν' :=
      ⟨_, _, Region.IsFrame.apply (a := id) hF (contDiff_standardFoot _ _ _)⟩
    have hp2 := standardFoot_apply_two e.number (e.level h) d v
    obtain ⟨p, hpv⟩ : ∃ p, standardFoot e.number (e.level h) d v = p := ⟨_, rfl⟩
    rw [hpv] at hF' hp2
    have h1 := hL.of_isFrame p _ _ hF'
    have hp : p ∈ (standingBase s m t hh).region.outside := by
      obtain ⟨i, y, κ, -, hκ, rfl, -⟩ := hF'
      exact hκ.self_of_nhds.1
    have h2 := abs_le.1 (abs_apply_le hv2 2)
    have h3 : !₂[p 0, p 1, p 2] = p := by
      ext j
      fin_cases j <;> rfl
    have hlevel : e.level h = 0 ∨ e.level h = 1 / 2 ∨ e.level h = h := by
      obtain i | i | i := e
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    have hleg : p ∈ lowerLegs s m k 0 ∪ upperLegs t h 0 := by
      rcases h1 with ⟨h5, h6, -⟩ | ⟨h5, h6, -⟩ | ⟨-, -, -, h5, h6⟩
      · rw [min_eq_left (by rcases hlevel with h7 | h7 | h7 <;> linarith), h3] at h6
        exact Or.inl h6
      · rw [max_eq_left (by rcases hlevel with h7 | h7 | h7 <;> linarith), h3] at h6
        exact Or.inr h6
      · rcases hlevel with h7 | h7 | h7 <;> linarith
    obtain ⟨σ, d', hσ⟩ := mem_legs_union_iff.1 hleg
    obtain ⟨y, u, hy, hu, hu', h5⟩ := exists_standCable_eq hh hp hσ
    obtain rfl := abs_nonpos_iff.1 hy
    obtain ⟨h6, rfl⟩ := standCable_mem hh (σ.mem_cableDomain 0 hu hu') _
      (mem_feet_iff.2 ⟨e, rfl⟩) d v hv2 (hpv.trans h5)
    obtain ⟨e', j⟩ := σ
    obtain rfl : e = e' := by
      obtain ⟨h7, h8⟩ : _ ∧ e.level h = e'.level h := standardFoot_inj h6
      exact Stand.eq_of_number_eq hh h7 (by rw [h8, sub_self]; norm_num)
    have h7 : v = cableRay e.side ((Strand.shift ⟨e, j⟩, 0), u) :=
      standardFoot_injective _ _ d (hpv.trans h5)
    have h8 : u < 1 := (norm_cableRay_lt_two_iff e.sq_side hu).1 (h7 ▸ hv.2)
    refine ⟨j, ?_⟩
    rw [h7, norm_cableRay_of_le e.sq_side h8.le, Real.logb_rpow two_pos (by norm_num)]
  · rintro ⟨j, hj⟩
    have h0 : 0 < ‖v‖ := by linarith [hv.1]
    set u := Real.logb 2 ‖v‖ with hu
    have h1 : -1 < u := (Real.lt_logb_iff_rpow_lt one_lt_two h0).2 <| by
      rw [Real.rpow_neg_one, ← one_div]
      exact hv.1
    have h2 : u < 1 := (Real.logb_lt_iff_lt_rpow one_lt_two h0).2 <| by
      rw [Real.rpow_one]
      exact hv.2
    have h3 := (e.depth_mem).1
    have hp := (isCable_stand hh e).mem_outside d _
      (Strand.mem_cableDomain ⟨e, j⟩ 0 h1 (by linarith))
    have hleg := standCable_mem_strandLeg (h := h) (ε := 0) ⟨e, j⟩ d (y := 0) (by simp) h1
      (by linarith)
    obtain ⟨i, y, h5⟩ := hL.exists_core _ hp (mem_legs_union_iff.2 ⟨_, d, hleg⟩)
    obtain ⟨κ, hκ, hκ'⟩ := Region.exists_lift (hb i) h5
    refine ⟨_, _, i, y, footCoord e.number (e.level h) d ∘ κ,
      (contDiff_footCoord _ _ _).contDiffAt.comp _ hκ'.self_of_nhds.1, hκ'.mono fun q hq => ?_,
      standardFoot_injective e.number (e.level h) d ?_, rfl, rfl⟩
    · rw [comp_apply, standardFoot_footCoord]
      exact hq.2
    · rw [comp_apply, standardFoot_footCoord, hκ, hj]

/-- The strands of a 1-handle cross the sphere on the side of its legs. -/
theorem Region.FollowsLegs.ncard_legs
    (hL : (standingBase s m t hh).region.FollowsLegs s m t k h w b)
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (b i)) (h4 : 4 ≤ h) {c : ℝ}
    (hc : c ∈ Ioo (1 / 2 : ℝ) 2) (e : Stand s m t) (d top : Bool) :
    ((standingBase s m t hh).legs (cutRadius fun _ => c) b (standardFoot e.number (e.level h)) d
      top).ncard = if outward top = e.side then e.count k else 0 := by
  have hr := cutRadius_mem (c := fun _ => c) (φ := standardFoot e.number (e.level h)) hc d
  set r := cutRadius (fun _ => c) (standardFoot e.number (e.level h)) d
  have hr0 : 0 < r := by linarith [hr.1]
  have h0 : -1 < Real.logb 2 r := (Real.lt_logb_iff_rpow_lt one_lt_two hr0).2 <| by
    rw [Real.rpow_neg_one, ← one_div]
    exact hr.1
  have h1 : Real.logb 2 r < 1 := (Real.logb_lt_iff_lt_rpow one_lt_two hr0).2 <| by
    rw [Real.rpow_one]
    exact hr.2
  let f : Fin (e.count k) → Space := fun j =>
    cableRay e.side ((Strand.shift ⟨e, j⟩, 0), Real.logb 2 r)
  have hf : Injective f := fun i j hij => by
    have h1 := injective_cableRay e.sq_side h0 hij
    exact Fin.ext (offset_injective (congrArg (fun q => q.1.1) h1))
  have hfr : ∀ j, ‖f j‖ = r := fun j => by
    rw [norm_cableRay_of_le e.sq_side h1.le, Real.rpow_logb two_pos (by norm_num) hr0]
  have h2 : ∀ j, 0 < e.side * f j 2 := fun j => by
    have h3 := cableHeight_pos (q := ((Strand.shift ⟨e, j⟩, 0), Real.logb 2 r)) h0
    have h4 : e.side * f j 2 = 8 * (e.side ^ 2 *
        cableHeight ((Strand.shift ⟨e, j⟩, 0), Real.logb 2 r)) := by
      show e.side * (8 * (e.side * _)) = _
      ring
    rw [h4, e.sq_side]
    linarith
  have h3 : ∀ v, v ∈ (standingBase s m t hh).legs (cutRadius fun _ => c) b
      (standardFoot e.number (e.level h)) d top ↔ 0 < outward top * v 2 ∧ v ∈ range f := fun v => by
    constructor
    · rintro ⟨h5, h6, h7⟩
      obtain ⟨j, hj⟩ := (hL.exists_isFrame_iff hb h4 e d (h5 ▸ hr)).1 h7
      rw [h5] at hj
      exact ⟨h6, j, hj.symm⟩
    · rintro ⟨h6, j, rfl⟩
      refine ⟨hfr j, h6, (hL.exists_isFrame_iff hb h4 e d (by rw [hfr]; exact hr)).2 ⟨j, ?_⟩⟩
      rw [hfr]
  split_ifs with h5
  · have h6 : (standingBase s m t hh).legs (cutRadius fun _ => c) b
        (standardFoot e.number (e.level h)) d top = range f := by
      ext v
      rw [h3, and_iff_right_of_imp]
      rintro ⟨j, rfl⟩
      rw [h5]
      exact h2 j
    rw [h6, ← image_univ, ncard_image_of_injective _ hf, ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  · have h6 : (standingBase s m t hh).legs (cutRadius fun _ => c) b
        (standardFoot e.number (e.level h)) d top = ∅ := by
      refine eq_empty_of_forall_notMem fun v hv => h5 ?_
      obtain ⟨h6, j, rfl⟩ := (h3 v).1 hv
      have h7 := h2 j
      obtain i | i | i := e <;> cases top <;> simp only [Stand.side, outward] at h6 h7 ⊢ <;>
        simp at h6 h7 ⊢ <;> linarith
    rw [h6, ncard_empty]

variable (hL : (standingBase s m t hh).region.FollowsLegs s m t k h w b)
  (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (b i)) (h4 : 4 ≤ h) {c : ℝ} (hc : c ∈ Ioo (1 / 2 : ℝ) 2)
  {i : ℕ} (d top : Bool)

include hL hb h4 hc

/-- The coupons on the floor have one leg at each base. -/
theorem Region.FollowsLegs.legCount_floor (hi : i < s) :
    (standingBase s m t hh).legCount (cutRadius fun _ => c) b (standardFoot i 0) d top = 1 := by
  have h1 : ((standingBase s m t hh).legs (cutRadius fun _ => c) b (standardFoot i 0) d top).ncard =
      if outward top = 1 then 1 else 0 := hL.ncard_legs hb h4 hc (.inl ⟨i, hi⟩) d top
  have h2 : standardFoot i 0 ∈ standardFeet s 0 := ⟨i, hi, rfl⟩
  have h3 : standardFoot i 0 ∉ standardFeet t (standingBase s m t hh).height := fun ⟨j, _, h3⟩ => by
    have h5 : 0 = h := (standardFoot_inj h3).2
    linarith
  rw [OneHandlebody.legCount, h1]
  cases top
  · norm_num [outward, h2]
  · simp [outward, h3]

/-- The coupons of the standing handles have no legs below them. -/
theorem Region.FollowsLegs.legCount_standing (hi : i < m) :
    (standingBase s m t hh).legCount (cutRadius fun _ => c) b (standardFoot (s + i) (1 / 2)) d top =
      if top then k i else 0 := by
  have h1 : ((standingBase s m t hh).legs (cutRadius fun _ => c) b (standardFoot (s + i) (1 / 2)) d
      top).ncard = if outward top = 1 then k i else 0 :=
    hL.ncard_legs hb h4 hc (.inr (.inl ⟨i, hi⟩)) d top
  have h2 : standardFoot (s + i) (1 / 2) ∉ standardFeet s 0 := fun ⟨j, _, h3⟩ => by
    linarith [(standardFoot_inj h3).2]
  have h3 : standardFoot (s + i) (1 / 2) ∉ standardFeet t (standingBase s m t hh).height :=
    fun ⟨j, _, h3⟩ => by
      have h5 : 1 / 2 = h := (standardFoot_inj h3).2
      linarith
  rw [OneHandlebody.legCount, h1]
  cases top
  · simpa [outward, show (-1 : ℝ) ≠ 1 by norm_num] using h2
  · simpa [outward] using h3

/-- The coupons on the ceiling have one leg at each base. -/
theorem Region.FollowsLegs.legCount_ceiling (hi : i < t) :
    (standingBase s m t hh).legCount (cutRadius fun _ => c) b (standardFoot i h) d top = 1 := by
  have h1 : ((standingBase s m t hh).legs (cutRadius fun _ => c) b (standardFoot i h) d top).ncard =
      if outward top = -1 then 1 else 0 := hL.ncard_legs hb h4 hc (.inr (.inr ⟨i, hi⟩)) d top
  have h2 : standardFoot i h ∈ standardFeet t (standingBase s m t hh).height := ⟨i, hi, rfl⟩
  have h3 : standardFoot i h ∉ standardFeet s 0 := fun ⟨j, _, h3⟩ => by
    linarith [(standardFoot_inj h3).2]
  rw [OneHandlebody.legCount, h1]
  cases top
  · norm_num [outward, h3]
  · simp [outward, show (1 : ℝ) ≠ -1 by norm_num, h2]

end FurtherNotions.RelativeHandlebody

end
