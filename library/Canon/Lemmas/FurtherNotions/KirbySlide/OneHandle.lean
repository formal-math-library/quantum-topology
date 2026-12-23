/-
The framed link is moved off a 1-handle after a cancelling pair is added.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.FootFans
import Canon.Lemmas.FurtherNotions.KirbySlide.PluggedBox
import Canon.Lemmas.FurtherNotions.KirbySlide.PluggedHandlebody
import Canon.Lemmas.FurtherNotions.KirbySlide.SlideOff
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.TransportMoves

/-!
# Moving the framed link off a 1-handle

Let `χ` be a standard 1-handle through which the framed link of a relative 2-handlebody runs as a
fan of strips.  After a small cancelling pair of a 1-handle `φ` and a 2-handle over `φ` and `χ` is
added, all other components of the link slide over this 2-handle, off the handle `χ`.

## Main definition

* `FurtherNotions.RelativeHandlebody.Region.IsFan`: a fan of strips near the feet of a 1-handle.

## Main result

* `FurtherNotions.RelativeHandlebody.Handlebody.exists_disjoint_balls`
-/

open Set Function Metric Topology Skein FurtherNotions.KirbySlide
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {s t i n k : ℕ} {Z σ w : ℝ}

/-- Near the feet of the handle `φ` the set `A` is drawn as a fan of strips with the slopes `D`,
upwards for `σ = 1` and downwards for `σ = -1`. -/
def Region.IsFan (R : Region) (φ : AttachingMap) (A : Set R.Front) (σ : ℝ) (D : Finset ℝ) (w : ℝ) :
    Prop :=
  ∀ (b : Bool) (v : Space), 1 / 2 < ‖v‖ → ‖v‖ < 7 / 2 → φ b v ∈ R.outside →
    (φ b v ∈ R.trace A ↔ 0 < σ * v 2 ∧ |v 1| ≤ w * (σ * v 2) ∧ ∃ d ∈ D, v 0 = d * (σ * v 2))

open Classical in
/-- Bands that run straight through the tube of a handle form a fan. -/
theorem Region.isFan_of_runsStraight {R : Region} {φ : AttachingMap} {a : Fin k → ℝ}
    {b : Fin n → ℝ × ℝ → R.Front} (h : KirbyFullness.RunsStraight R φ b σ a w (7 / 2))
    (hw : 0 < w) : R.IsFan φ (bandSet b) σ (Finset.univ.image a) w := by
  intro e v h1 h2 h3
  simp only [Finset.exists_mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, i, s, t, ht, e1⟩
    obtain ⟨h4, h5, h6⟩ := (h e v h1 h2 h3 t ht).1 ⟨i, s, e1⟩
    refine ⟨h4, ?_, h6⟩
    rw [h5, abs_neg, mul_right_comm, abs_mul, abs_of_pos (mul_pos hw h4)]
    exact mul_le_of_le_one_right (mul_pos hw h4).le ht
  · rintro ⟨h4, h5, h6⟩
    have h7 := mul_pos hw h4
    have ht : |-(v 1 / (w * (σ * v 2)))| ≤ 1 := by
      rw [abs_neg, abs_div, abs_of_pos h7]
      exact div_le_one_of_le₀ h5 h7.le
    obtain ⟨i, s, e1⟩ := (h e v h1 h2 h3 _ ht).2 ⟨h4, by
      rw [mul_neg, neg_mul, neg_neg, mul_right_comm, mul_div_cancel₀ _ h7.ne'], h6⟩
    exact ⟨h3, i, s, _, ht, e1⟩

/-- The first two coordinates of the points of a ray. -/
theorem radialPoint_apply (hσ : σ ^ 2 = 1) (q : (ℝ × ℝ) × ℝ) :
    radialPoint σ q 0 = q.1.1 * (σ * radialPoint σ q 2) ∧
      radialPoint σ q 1 = q.1.2 * (σ * radialPoint σ q 2) := by
  have h0 : σ * radialPoint σ q 2 ≠ 0 := by
    rw [mul_radialPoint_apply_two hσ]
    exact (div_pos (by positivity) (slant_pos _)).ne'
  have h := radialCoord_radialPoint hσ q
  exact ⟨(div_eq_iff h0).1 (congrArg (fun q => q.1.1) h),
    (div_eq_iff h0).1 (congrArg (fun q => q.1.2) h)⟩

/-- The points identified with points of rays over the feet of a standard handle lie on the same
rays. -/
theorem Region.exists_eq_radialPoint {R : Region} (hσ : σ ^ 2 = 1)
    (hR : standardFoot i Z ∈ R.feet) {b c : Bool} {v : Space} (hv : v ∈ closedBall (0 : Space) 2)
    {q : (ℝ × ℝ) × ℝ} (hq : ‖radialPoint σ q‖ < 4)
    (h : R.Rel (standardFoot i Z b v) (standardFoot i Z c (radialPoint σ q))) :
    ∃ u, v = radialPoint σ (q.1, u) := by
  obtain e | ⟨ψ, hψ, c', w, hw, e, e'⟩ := h
  · obtain ⟨-, rfl⟩ := eq_of_standardFoot_apply_zero ((abs_apply_le hv 0).trans (by norm_num))
      ((PiLp.norm_apply_le _ 0).trans_lt hq) (congrArg (fun p : Space => p 0) e)
    exact ⟨q.2, standardFoot_injective _ _ _ e⟩
  · obtain ⟨rfl, rfl, rfl⟩ := R.isFeet.injective _ hR ψ hψ b c' v hv w
      (mem_closedBall_of_mem_shell hw) e
    obtain ⟨-, rfl⟩ := eq_of_standardFoot_apply_zero ((abs_apply_le (mem_closedBall_of_mem_shell
      (invert_mem_shell hw)) 0).trans (by norm_num)) ((PiLp.norm_apply_le _ 0).trans_lt hq)
      (congrArg (fun p : Space => p 0) e'.symm)
    refine ⟨-q.2, ?_⟩
    rw [← invert_radialPoint hσ, standardFoot_injective _ _ _ e', invert_invert]

/-- The points identified with points near the feet of the given handle lie there, too. -/
theorem Region.IsPlugged.exists_eq_of_rel {R : Region} {d T ε e ρ : ℝ}
    (h : R.IsPlugged i Z σ d T ε e) (hρ : 2 < ρ) (hρ' : ρ ≤ 4)
    (hplug : ∀ u ∈ closedBall (0 : Space) 2, ‖plug σ d T ε e u‖ < ρ) {b : Bool} {v : Space}
    (hv : 0 < σ * v 2) (hv' : ‖v‖ < ρ) {p : Space} (hp : R.Rel p (standardFoot i Z b v)) :
    ∃ (c : Bool) (u : Space), ‖u‖ < ρ ∧ standardFoot i Z c u = p := by
  have hv4 := hv'.trans_le hρ'
  obtain rfl | ⟨ψ, hψ, c, u, hu, rfl, e1⟩ := hp
  · exact ⟨b, v, hv', rfl⟩
  · obtain rfl | rfl := h.eq_or_eq b v hv hv4 ψ hψ (!c) (invert u)
      (mem_closedBall_of_mem_shell (invert_mem_shell hu)) e1.symm
    · exact ⟨c, u, (mem_closedBall_zero_iff.1 (mem_closedBall_of_mem_shell hu)).trans_lt hρ, rfl⟩
    · exact ⟨c, _, hplug u (mem_closedBall_of_mem_shell hu), rfl⟩

/-- A framed link together with a disjoint closed band. -/
theorem exists_coe_eq_union {R : Region} (C : FramedLink (𝓡 3) R.Front) {K : ℝ × ℝ → R.Front}
    (hK : IsBandFamily (𝓡 3) fun _ : Fin 1 => K)
    (hd : Disjoint (C : Set R.Front) (bandSet fun _ : Fin 1 => K)) :
    ∃ L : FramedLink (𝓡 3) R.Front,
      (L : Set R.Front) = (C : Set R.Front) ∪ bandSet fun _ : Fin 1 => K := by
  obtain ⟨n, b, hb, e⟩ := C.exists_bands
  have e : (C : Set R.Front) = bandSet b := e
  exact ⟨⟨_, n + 1, _, hb.append hK (e ▸ hd), rfl⟩, (bandSet_append b _).trans (by rw [e])⟩

namespace Handlebody

/-- **The framed link is moved off a 1-handle.**  A cancelling pair of a 1-handle `φ` and a band `K`
that runs once through the standard handle is added, and the other components of the link slide off
the standard handle.  All this takes place near its feet. -/
theorem exists_disjoint_balls (W : Handlebody s t) (hσ : σ ^ 2 = 1)
    (hf : W.region.IsFreeOver i Z σ) {D : Finset ℝ} (hw : 0 < w)
    (hW : W.region.IsFan (standardFoot i Z) W.link σ D w) :
    ∃ (φ : AttachingMap) (V₁ : OneHandlebody s t) (L₁ L₂ C : FramedLink (𝓡 3) V₁.region.Front)
      (K : ℝ × ℝ → V₁.region.Front), φ ∉ W.handles ∧ V₁.height = W.height ∧
      V₁.handles = insert φ W.handles ∧ W.IsCancellingPair ⟨V₁, L₁⟩ ∧ IsLinkEquivalent L₁ L₂ ∧
      IsBandFamily (𝓡 3) (fun _ : Fin 1 => K) ∧ RunsOnce V₁.region (standardFoot i Z) K ∧
      (L₂ : Set V₁.region.Front) = (C : Set V₁.region.Front) ∪ (bandSet fun _ : Fin 1 => K) ∧
      Disjoint (C : Set V₁.region.Front) (bandSet fun _ : Fin 1 => K) ∧
      Disjoint (V₁.region.trace C) (balls {standardFoot i Z}) ∧
      balls {φ} ⊆ {p | ∃ b v, ‖v‖ < 7 / 2 ∧ standardFoot i Z b v = p} ∧
      V₁.region.trace (bandSet fun _ : Fin 1 => K) ⊆
        {p | ∃ b v, ‖v‖ < 7 / 2 ∧ standardFoot i Z b v = p} ∧
      ∀ p, p ∉ {p | ∃ b v, ‖v‖ < 7 / 2 ∧ standardFoot i Z b v = p} →
        (p ∈ V₁.region.trace C ↔ p ∈ W.trace) := by
  obtain ⟨d, hd⟩ := D.exists_notMem
  have e1 : (2 : ℝ) ^ (5 / 4 : ℝ) < 2 ^ (3 / 2 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
  have e2 : (2 : ℝ) ^ (7 / 4 : ℝ) < 7 / 2 := by
    refine (Real.rpow_lt_rpow_iff (z := 4) (by positivity) (by norm_num) (by norm_num)).1 ?_
    rw [← Real.rpow_mul two_pos.le]
    norm_num
  have e3 : (2 : ℝ) ^ (3 / 2 : ℝ) < 2 ^ (7 / 4 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
  have hd' : ∀ q : (ℝ × ℝ) × ℝ, q.1.1 = d → ∀ x ∈ D,
      radialPoint σ q 0 ≠ x * (σ * radialPoint σ q 2) := fun q hq x hx h => by
    have h1 : (radialCoord σ (radialPoint σ q)).1.1 = x := by
      rw [radialCoord, h, mul_div_cancel_right₀]
      rw [mul_radialPoint_apply_two hσ]
      exact (div_pos (by positivity) (slant_pos _)).ne'
    rw [radialCoord_radialPoint hσ, hq] at h1
    exact hd (h1 ▸ hx)
  have hN : {v : Space | (∀ x ∈ D, v 0 ≠ x * (σ * v 2)) ∧ 2 ^ (5 / 4 : ℝ) < ‖v‖ ∧ ‖v‖ < 7 / 2} ∈
      𝓝 (radialPoint σ ((d, 0), 3 / 2)) := by
    have ho : IsOpen {v : Space | ∀ x ∈ D, v 0 ≠ x * (σ * v 2)} := by
      have e4 : {v : Space | ∀ x ∈ D, v 0 ≠ x * (σ * v 2)} =
          ⋂ x ∈ D, {v : Space | v 0 ≠ x * (σ * v 2)} := by
        ext v
        simp
      rw [e4]
      exact isOpen_biInter_finset fun x _ => isOpen_ne_fun (by fun_prop) (by fun_prop)
    refine (ho.inter ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))).mem_nhds ⟨hd' _ rfl, ?_, ?_⟩
    · simpa [norm_radialPoint hσ] using e1
    · simpa [norm_radialPoint hσ] using e3.trans e2
  obtain ⟨ε, e, V₁, hε, h, hφ, hh, hV, hplug⟩ := W.exists_isPlugged hσ hf d (T := 3 / 2)
    (by norm_num) (by norm_num) hN (ε₀ := 1 / 4) (by norm_num)
  have hε0 := h.pos
  have hlink : ∀ (b : Bool) (v : Space), 1 / 2 < ‖v‖ → ‖v‖ < 7 / 2 →
      standardFoot i Z b v ∈ W.region.outside → (standardFoot i Z b v ∈ W.trace ↔
        0 < σ * v 2 ∧ |v 1| ≤ w * (σ * v 2) ∧ ∃ d ∈ D, v 0 = d * (σ * v 2)) := hW
  -- the link is off the new handle
  have hdφ : Disjoint W.trace (balls {plugFoot i Z σ d (3 / 2) ε e}) := by
    rw [disjoint_left]
    rintro _ hp ⟨_, rfl, b, v, hv, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hplug v hv
    obtain ⟨-, -, x, hxD, hx'⟩ := (hlink b _ (h2.trans' (by
      calc (1 / 2 : ℝ) < 2 ^ (0 : ℝ) := by norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num))) h3 hp.1).1 hp
    exact h1 x hxD hx'
  obtain ⟨hf1, hf2⟩ := notMem_feet hφ hh hV
  obtain ⟨C, hC⟩ := Region.exists_trace_eq hf1 (hf2 ▸ V₁.isFeet) rfl subset_rfl (subset_insert _ _)
    (R₂ := V₁.region) (congrArg slab hh) (hf2 ▸ subset_insert _ _) hf2.le W.link hdφ
  have hC : V₁.region.trace C = W.trace := hC
  have hout : ∀ p ∈ V₁.region.outside, p ∈ W.region.outside := fun p hp =>
    Region.outside_le (R := V₁.region) (R₀ := W.region) (K := {plugFoot i Z σ d (3 / 2) ε e})
      (congrArg slab hh) (hf2.trans (by rw [union_singleton])) hp
  -- the cable of the given handle
  have hc := h.isCable (h' := 5 / 4) (by norm_num) (by norm_num) fun v hv => (hplug v hv).2.1.le
  let x₀ : V₁.region.Front := V₁.region.toFront ⟨_, hc.mem_outside false ((d, 0), 0) (by simp)⟩
  let K₀ := V₁.region.gluedBand x₀ (plugStrip i Z σ d (3 / 2) ε)
  have hK₀ : Disjoint (C : Set V₁.region.Front) (bandSet fun _ : Fin 1 => K₀) := by
    rw [h.isStripPair.bandSet_gluedBand, disjoint_left]
    rintro _ hx ⟨b, r, hr, t, -, rfl⟩
    have hp := h.isStripPair.mem_outside b r ⟨by linarith [hr.1], by linarith [hr.2]⟩ t
    rw [← Region.mem_trace_iff_point (A := (C : Set V₁.region.Front)) hp, hC, plugStrip,
      hlink b _ _ _ (hout _ hp)] at hx
    · obtain ⟨-, -, x, hxD, hx'⟩ := hx
      exact hd' _ rfl x hxD hx'
    · rw [norm_radialPoint hσ]
      calc (1 / 2 : ℝ) < 2 ^ (0 : ℝ) := by norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hr.1])
    · rw [norm_radialPoint hσ]
      calc (2 : ℝ) ^ (2 * (3 / 2) * r) ≤ 2 ^ (7 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hr.2])
        _ < _ := e2
  have hthin : (thinBand 1 fun _ : Fin 1 => K₀) = fun _ => K₀ := by
    ext j ⟨x, y⟩
    rw [thinBand_apply, one_mul]
  obtain ⟨L₁, hL₁⟩ := exists_coe_eq_union C h.isStripPair.isBandFamily hK₀
  obtain ⟨k₁, hk₁, hk₁', hk₁s⟩ := h.exists_runsOnce_plugFoot one_pos le_rfl x₀
  have hk₁s : (bandSet fun _ : Fin 1 => k₁) = bandSet fun _ : Fin 1 => K₀ :=
    hk₁s.trans (congrArg bandSet hthin)
  have hpair : W.IsCancellingPair ⟨V₁, L₁⟩ := by
    refine ⟨_, hφ, hh, hV, hdφ, k₁, hk₁, hk₁', ?_, ?_⟩
    · rw [hk₁s, ← hC]
      exact Region.disjoint_trace_iff.2 hK₀
    · rw [hk₁s, ← hC, ← Region.trace_union, ← hL₁]
      rfl
  -- the link is moved off the given handle
  let r : ℝ := max w (ε / 2) + 1
  have hr₁ : w < r := (le_max_left _ _).trans_lt (lt_add_one _)
  have hr₂ : ε / 2 < r := (le_max_right _ _).trans_lt (lt_add_one _)
  have hr₃ : 1 < r := lt_add_of_pos_left 1 (hw.trans_le (le_max_left _ _))
  have hbox : ∀ p ∈ box univ r (5 / 4), V₁.region.cableChart x₀
      (fun b q => standardFoot i Z b (radialPoint σ q)) p ∈ C ↔ p.1.1 ∈ D ∧ |p.1.2| ≤ w := by
    intro p hp
    obtain ⟨b, hb'⟩ := hc.exists_eq_cableTurn (Region.box_subset _ _ _ hp)
    have h1 := hc.mem_outside b _ hb'
    have h2 := radialPoint_apply hσ (Region.cableTurn b p)
    have h3 : 0 < σ * radialPoint σ (Region.cableTurn b p) 2 := h.mul_radialPoint_pos _
    have h4 : (Region.cableTurn b p).1 = p.1 := by cases b <;> rfl
    have h5 := hc.cableChart_cableTurn x₀ b hb'
    rw [Region.cableTurn_cableTurn] at h5
    rw [h5, ← SetLike.mem_coe, ← Region.mem_trace_iff_point h1, hC, hlink b _ ?_ ?_ (hout _ h1),
      h2.1, h2.2, h4, abs_mul, abs_of_pos h3, mul_le_mul_iff_left₀ h3]
    · constructor
      · rintro ⟨-, h6, x, hx, h7⟩
        exact ⟨mul_right_cancel₀ h3.ne' h7 ▸ hx, h6⟩
      · rintro ⟨h7, h6⟩
        exact ⟨h3, h6, _, h7, rfl⟩
    · rw [norm_radialPoint hσ]
      calc (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
        _ < _ := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hb'.2.1
    · rw [norm_radialPoint hσ]
      exact ((Real.rpow_lt_rpow_of_exponent_lt one_lt_two hb'.2.2).trans e1).trans (e3.trans e2)
  obtain ⟨C', L', m, hm, hm', hE, hL', hCK, hCb, hoff⟩ := exists_slideOff
    (hc.isBox x₀ isOpen_univ ordConnected_univ) (h.isThrough x₀ hc (by norm_num) (mem_univ d) hr₂)
    (subset_univ _) hd hw hr₁ (show (9 / 8 : ℝ) < 5 / 4 by norm_num) hbox hK₀ hL₁
  obtain ⟨k₂, hk₂, hk₂', hk₂s⟩ := h.exists_runsOnce_standardFoot hm hm' x₀
  have hX : ∀ p (hp : p ∈ V₁.region.outside),
      p ∉ {p | ∃ b v, ‖v‖ < 7 / 2 ∧ standardFoot i Z b v = p} →
      V₁.region.toFront ⟨p, hp⟩ ∉ (V₁.region.cableChart x₀
        (fun b q => standardFoot i Z b (radialPoint σ q)) '' box univ r (5 / 4)) ∪
        bandSet fun _ : Fin 1 => K₀ := by
    intro p hp hp'
    have key : ∀ (c : Bool) (q : (ℝ × ℝ) × ℝ), q.2 ≤ 3 / 2 →
        standardFoot i Z c (radialPoint σ q) ∈ V₁.region.outside → V₁.region.point x₀
          (standardFoot i Z c (radialPoint σ q)) ≠ V₁.region.toFront ⟨p, hp⟩ := by
      intro c q h1 h2 h3
      rw [← Region.point_of_mem (x₀ := x₀) hp, eq_comm, Region.point_eq_point_iff hp h2] at h3
      refine hp' (h.exists_eq_of_rel (by norm_num) (by norm_num) (fun u hu => (hplug u hu).2.2)
        (h.mul_radialPoint_pos q) ?_ h3)
      rw [norm_radialPoint hσ]
      exact (Real.rpow_le_rpow_of_exponent_le one_le_two h1).trans_lt (e3.trans e2)
    rintro (⟨q, hq, e⟩ | hK)
    · obtain ⟨c, hc'⟩ := hc.exists_eq_cableTurn (Region.box_subset _ _ _ hq)
      have h5 := hc.cableChart_cableTurn x₀ c hc'
      rw [Region.cableTurn_cableTurn, e] at h5
      exact key c _ (by linarith [hc'.2.2]) (hc.mem_outside c _ hc') h5.symm
    · rw [h.isStripPair.bandSet_gluedBand] at hK
      obtain ⟨c, r', hr', y, -, e⟩ := hK
      exact key c _ (by linarith [hr'.2]) (h.isStripPair.mem_outside c r' ⟨by linarith [hr'.1], by
        linarith [hr'.2]⟩ y) e
  refine ⟨_, V₁, L₁, L', C', k₂, hφ, hh, hV, hpair, hE, hk₂, hk₂', ?_, ?_, ?_, ?_, ?_,
    fun p hp => ?_⟩
  · rw [hk₂s]
    exact hL'
  · rw [hk₂s]
    exact hCK
  rotate_left
  · rintro _ ⟨_, rfl, b, v, hv, rfl⟩
    exact ⟨b, _, (hplug v hv).2.2, rfl⟩
  · rintro p ⟨h1, h2⟩
    by_contra hp
    rw [hk₂s] at h2
    obtain ⟨j, x, y, hy, e⟩ := h2
    refine hX p h1 hp (Or.inr ⟨j, x, m * y, ?_, by rw [← e, thinBand_apply]⟩)
    rw [abs_mul, abs_of_pos hm]
    exact mul_le_one₀ hm' (abs_nonneg _) hy
  · rw [← hC]
    have hoff' := fun h1 => hoff (V₁.region.toFront ⟨p, h1⟩) (fun h => hX p h1 hp (Or.inl h))
      fun h => hX p h1 hp (Or.inr h)
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (hoff' h1).1 h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (hoff' h1).2 h2⟩⟩
  rw [disjoint_left]
  rintro _ ⟨hp, hx⟩ ⟨_, rfl, b, v, hv, rfl⟩
  have hv₁ : 1 / 2 < ‖v‖ := by
    by_contra hv'
    exact hp.2 (mem_biUnion h.mem_feet (mem_iUnion.2 ⟨b, v,
      mem_closedBall_zero_iff.2 (not_lt.1 hv'), rfl⟩))
  have hv₂ : ‖v‖ ≤ 2 := mem_closedBall_zero_iff.1 hv
  have key : ∀ q : (ℝ × ℝ) × ℝ, v = radialPoint σ q → |q.1.2| < r → False := by
    rintro q rfl hq
    rw [norm_radialPoint hσ] at hv₁ hv₂
    have h1 : -1 < q.2 := (Real.rpow_lt_rpow_left_iff one_lt_two).1 (by
      rwa [Real.rpow_neg_one, ← one_div])
    have h2 : q.2 ≤ 1 := (Real.rpow_le_rpow_left_iff one_lt_two).1 (by rwa [Real.rpow_one])
    have h3 := hc.cableChart_cableTurn x₀ b (q := q) ⟨mem_univ _, h1, by linarith⟩
    rw [Region.point_of_mem hp] at h3
    refine hCb (Region.cableTurn b q) ⟨⟨mem_univ _, ?_⟩, ?_⟩ (h3 ▸ hx)
    · cases b <;> exact abs_lt.1 hq
    · cases b
      · exact ⟨by show -(9 / 8) < q.2; linarith, by show q.2 < 9 / 8; linarith⟩
      · exact ⟨by show -(9 / 8) < -q.2; linarith, by show -q.2 < 9 / 8; linarith⟩
  have key' : ∀ (c : Bool) (q : (ℝ × ℝ) × ℝ), ‖radialPoint σ q‖ < 4 →
      standardFoot i Z c (radialPoint σ q) ∈ V₁.region.outside → V₁.region.point x₀
        (standardFoot i Z c (radialPoint σ q)) = V₁.region.toFront ⟨standardFoot i Z b v, hp⟩ →
      |q.1.2| < r → False := fun c q h1 h2 h3 h4 => by
    rw [← Region.point_of_mem (x₀ := x₀) hp, eq_comm, Region.point_eq_point_iff hp h2] at h3
    obtain ⟨u, hu⟩ := Region.exists_eq_radialPoint hσ h.mem_feet hv h1 h3
    exact key _ hu h4
  by_cases hK : V₁.region.toFront ⟨standardFoot i Z b v, hp⟩ ∈ (V₁.region.cableChart x₀
      (fun b q => standardFoot i Z b (radialPoint σ q)) '' box univ r (5 / 4)) ∪
      bandSet fun _ : Fin 1 => K₀
  · obtain ⟨p, hp', e⟩ | hK := hK
    · obtain ⟨c, hc'⟩ := hc.exists_eq_cableTurn (Region.box_subset _ _ _ hp')
      have h5 := hc.cableChart_cableTurn x₀ c hc'
      rw [Region.cableTurn_cableTurn, e] at h5
      refine key' c _ ?_ (hc.mem_outside c _ hc') h5.symm ?_
      · exact h.norm_radialPoint_lt (by linarith [hc'.2.2])
      · have : (Region.cableTurn c p).1 = p.1 := by cases c <;> rfl
        rw [this]
        exact abs_lt.2 hp'.1.2
    · rw [h.isStripPair.bandSet_gluedBand] at hK
      obtain ⟨c, r', hr', y, -, e⟩ := hK
      refine key' c _ ?_ (h.isStripPair.mem_outside c r' ⟨by linarith [hr'.1], by
        linarith [hr'.2]⟩ y) e ?_
      · exact h.norm_radialPoint_lt (by linarith [hr'.2])
      · have h5 := abs_widthClamp_div_lt y
        rw [abs_mul, abs_of_pos hε0]
        nlinarith
  · have h5 : standardFoot i Z b v ∈ V₁.region.trace C := ⟨hp, (hoff _ (fun h => hK (Or.inl h))
      fun h => hK (Or.inr h)).1 hx⟩
    rw [hC, hlink b v hv₁ (by linarith) (hout _ hp)] at h5
    obtain ⟨h6, h7, -⟩ := h5
    refine key _ (radialPoint_radialCoord hσ h6).symm ?_
    rw [radialCoord, abs_div, abs_of_pos h6]
    exact ((div_le_iff₀ h6).2 h7).trans_lt hr₁

end Handlebody

end FurtherNotions.RelativeHandlebody

end
