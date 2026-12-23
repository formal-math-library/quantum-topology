/-
Two vertical strands that run through a 1-handle, one from below and one from above.
-/
import Canon.Lemmas.FurtherNotions.KirbyStack.RowFrames
import Canon.Lemmas.FurtherNotions.KirbyStack.RowRays
import Canon.Lemmas.FurtherNotions.KirbyValue.Ends
import Canon.Lemmas.FurtherNotions.KirbyValue.InsideCone
import Canon.Lemmas.FurtherNotions.KirbyValue.ShellLegs

/-!
# One-handles that two strands cross

In the picture of a stack of two handlebodies, one strand enters each 1-handle of the seam from
below and one from above.

## Main definitions

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsCrossed`: two vertical strands run through an
  upright 1-handle.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.HasFrames`: the frames of these strands.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.HasFrames.inter_ball_eq`: the picture of the strands.
-/

open Set Function Filter Metric Topology RibbonGraphB Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

namespace OneHandlebody

variable {s t n : ℕ} {V : OneHandlebody s t} {g g' : Fin n → ℝ × ℝ → V.region.Front}
  {φ : AttachingMap} {e : Bool} {r₀ : ℝ} {C : Type*} {X : C} {ρ : AttachingMap → Bool → ℝ}

/-- The ribbons of the picture in the ball of an upright 1-handle. -/
theorem frameFigure_inter_ball (hφ : φ ∈ V.handles) (hup : IsUprightFoot φ e r₀) :
    {z | z ∈ frameFigure V.height X (V.IsPicturePoint (cutRadius fun _ => 1) g) ∧
      z.1 ∈ toCube V.height '' (φ e '' ball 0 2)} =
    frameFigure V.height X fun p τ ν => ∃ v τ' ν', ‖v‖ ∈ Ico (1 : ℝ) 2 ∧
      V.region.IsFrame (φ e) g v τ' ν' ∧ p = φ e v ∧ τ = mirror e τ' ∧ ν = mirror e ν' := by
  have hφ' := V.mem_feet hφ
  refine Subset.antisymm ?_ fun z hz => ⟨?_, ?_⟩
  · rintro z ⟨hz, _, ⟨v, hv, rfl⟩, hvz⟩
    refine mem_frameFigure hz fun p τ ν hp hpz => ?_
    obtain rfl : p = φ e v := V.injective_toCube (hpz.trans hvz.symm)
    rw [mem_ball_zero_iff] at hv
    have hv2 : v ∈ closedBall (0 : Space) 2 := mem_closedBall_zero_iff.2 hv.le
    have h1 : φ e v 2 ∈ Ioo 0 V.height := V.mem_slab φ hφ e v hv2
    obtain ⟨hf, h2⟩ | ⟨⟨z, hz, i, -, c, h⟩ | ⟨z, hz, i, -, c, h⟩, -⟩ := isPicturePoint_one_iff.1 hp
    · obtain ⟨τ', ν', hf', rfl, rfl⟩ := (Region.isFrame_apply_iff hφ' hv2).1 hf
      rw [hup.fderiv_apply hv, hup.fderiv_apply hv]
      refine ⟨r₀⁻¹, inv_pos.2 hup.1, r₀⁻¹, inv_pos.2 hup.1, 0, v, τ', ν', ⟨?_, hv⟩, hf', rfl, ?_,
        ?_⟩
      · exact not_lt.1 fun h3 => h2 φ hφ' e ⟨v, mem_ball_zero_iff.2 h3, rfl⟩
      · rw [inv_smul_smul₀ hup.1.ne']
      · rw [inv_smul_smul₀ hup.1.ne', zero_smul, add_zero]
    · rw [h, standardFoot_zero_two] at h1
      linarith [h1.1, hz.2]
    · rw [h, standardFoot_zero_two] at h1
      linarith [h1.2, hz.1]
  · refine mem_frameFigure hz ?_
    rintro _ _ _ ⟨v, τ, ν, hv, hf, rfl, rfl, rfl⟩ -
    have hv2 : v ∈ closedBall (0 : Space) 2 := mem_closedBall_zero_iff.2 hv.2.le
    refine ⟨r₀, hup.1, r₀, hup.1, 0, isPicturePoint_one_iff.2 (Or.inl ⟨?_, ?_⟩)⟩
    · rw [zero_smul, add_zero, ← hup.fderiv_apply hv.2, ← hup.fderiv_apply hv.2]
      exact (Region.isFrame_apply_iff hφ' hv2).2 ⟨_, _, hf, rfl, rfl⟩
    · rintro ψ hψ c ⟨w, hw, h⟩
      rw [mem_ball_zero_iff] at hw
      obtain ⟨-, -, rfl⟩ := V.region.isFeet.injective ψ hψ φ hφ' c e w
        (mem_closedBall_zero_iff.2 (by linarith)) v hv2 h
      exact hv.1.not_gt hw
  · obtain ⟨_, _, _, ⟨v, τ, ν, hv, hf, rfl, rfl, rfl⟩, a, ha, b, hb, k, rfl⟩ := hz
    exact ⟨_, ⟨v, mem_ball_zero_iff.2 hv.2, rfl⟩, rfl⟩

variable (V g φ) in
/-- The 1-handle `φ` is upright, and two vertical strands of the family of bands `g` run through it,
one from below and one from above. -/
structure IsCrossed : Prop where
  mem : φ ∈ V.handles
  isUpright : IsUpright φ
  of_isFrame : ∀ e v τ ν, ‖v‖ < 2 → V.region.IsFrame (φ e) g v τ ν → v 0 = 0 ∧ v 1 = 0 ∧ v 2 ≠ 0 ∧
    (∃ a : ℝ, τ = a • v) ∧ ∃ b > (0 : ℝ), ∃ a : ℝ, ν = a • v - EuclideanSpace.single 1 b
  exists_isFrame : ∀ e top, ∀ x ∈ Ico (1 : ℝ) 2, ∃ τ ν,
    V.region.IsFrame (φ e) g (EuclideanSpace.single 2 (outward top * x)) τ ν

/-- A family of bands with the same frames near the feet of a crossed 1-handle crosses it, too. -/
theorem IsCrossed.congr (h : V.IsCrossed g φ) (hg' : ∀ e, ∀ v ∈ closedBall (0 : Space) 2, ∀ τ ν,
    (V.region.IsFrame (φ e) g' v τ ν ↔ V.region.IsFrame (φ e) g v τ ν)) : V.IsCrossed g' φ where
  mem := h.mem
  isUpright := h.isUpright
  of_isFrame e v τ ν hv hf :=
    h.of_isFrame e v τ ν hv ((hg' e v (mem_closedBall_zero_iff.2 hv.le) τ ν).1 hf)
  exists_isFrame e top x hx := by
    obtain ⟨τ, ν, hf⟩ := h.exists_isFrame e top x hx
    refine ⟨τ, ν, (hg' e _ ?_ τ ν).2 hf⟩
    rw [mem_closedBall_zero_iff, PiLp.norm_single, Real.norm_eq_abs, abs_outward_mul,
      abs_of_pos (by linarith [hx.1])]
    exact hx.2.le

/-- A number that is not zero has an outward multiple that is not zero. -/
theorem outward_mul_ne_zero (top : Bool) {x : ℝ} (hx : x ≠ 0) : outward top * x ≠ 0 := by
  cases top <;> simpa [outward] using hx

/-- A vector whose first two coordinates are zero is vertical. -/
theorem eq_single_two {v : Space} (h0 : v 0 = 0) (h1 : v 1 = 0) :
    v = EuclideanSpace.single 2 (v 2) := by
  ext i
  fin_cases i <;> simp [h0, h1]

/-- The legs of a coupon depend on the bands in the ball of the foot. -/
theorem legs_congr (hg' : ∀ v ∈ closedBall (0 : Space) 2, ∀ τ ν,
    (V.region.IsFrame (φ e) g' v τ ν ↔ V.region.IsFrame (φ e) g v τ ν)) (top : Bool) :
    V.legs (cutRadius fun _ => 1) g' φ e top = V.legs (cutRadius fun _ => 1) g φ e top := by
  ext v
  refine and_congr_right fun hv => and_congr_right fun _ => exists₂_congr fun τ ν => hg' v ?_ τ ν
  rw [mem_closedBall_zero_iff, hv, cutRadius_one]
  exact one_le_two

/-- All legs of the coupons of a 1-handle of `V` come from the bands. -/
theorem legCount_of_mem_handles (hφ : φ ∈ V.handles) (top : Bool) :
    V.legCount ρ g φ e top = (V.legs ρ g φ e top).ncard := by
  have h1 : φ false 0 2 ∈ Ioo 0 V.height :=
    V.mem_slab φ hφ false 0 (mem_closedBall_self zero_le_two)
  rw [legCount, if_neg, add_zero]
  cases top
  · rintro ⟨i, -, rfl⟩
    rw [standardFoot_zero_two] at h1
    exact h1.1.false
  · rintro ⟨i, -, rfl⟩
    rw [standardFoot_zero_two] at h1
    exact h1.2.false

/-- The coupons of a crossed 1-handle have one leg below and one leg above. -/
theorem IsCrossed.legCount_eq (h : V.IsCrossed g φ) (top : Bool) :
    V.legCount (cutRadius fun _ => 1) g φ e top = 1 := by
  have ho : outward top * outward top = 1 := by cases top <;> simp [outward]
  have h1 : V.legs (cutRadius fun _ => 1) g φ e top = {EuclideanSpace.single 2 (outward top)} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨?_, ?_, ?_⟩)
    · rintro v ⟨hv, hv', τ, ν, hf⟩
      rw [cutRadius_one] at hv
      obtain ⟨h0, h1, -⟩ := h.of_isFrame e v τ ν (by linarith) hf
      have h2 := eq_single_two h0 h1
      rw [h2, PiLp.norm_single, Real.norm_eq_abs, ← abs_outward_mul top, abs_of_pos hv'] at hv
      rw [mem_singleton_iff, h2]
      congr 1
      linear_combination outward top * hv - v 2 * ho
    · rw [cutRadius_one, PiLp.norm_single]
      cases top <;> simp [outward]
    · rw [PiLp.single_apply, if_pos rfl, ho]
      exact one_pos
    · obtain ⟨τ, ν, hf⟩ := h.exists_isFrame e top 1 ⟨le_rfl, one_lt_two⟩
      rw [mul_one] at hf
      exact ⟨τ, ν, hf⟩
  rw [legCount_of_mem_handles h.mem, h1, ncard_singleton]

/-- The strands have a direction. -/
theorem IsCrossed.exists_direction (h : V.IsCrossed g φ) (hg : IsBandGerm (𝓡 3) g) (e top : Bool) :
    ∃ d : Bool, ∀ x ∈ Ico (1 : ℝ) 2, ∀ τ ν,
      V.region.IsFrame (φ e) g (EuclideanSpace.single 2 (outward top * x)) τ ν →
        ∃ a > (0 : ℝ), τ = EuclideanSpace.single 2 (a * outward d) := by
  have hφ := V.mem_feet h.mem
  have ho : ∀ d : Bool, outward d * outward d = 1 := fun d => by cases d <;> simp [outward]
  let w : ℝ → Space := fun x => EuclideanSpace.single 2 (outward top * x)
  have hw : ∀ {x : ℝ}, x ∈ Ioo (0 : ℝ) 2 → ‖w x‖ < 2 := fun {x} hx => by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_outward_mul, abs_of_pos hx.1]
    exact hx.2
  let U : Bool → Set ℝ := fun d => {x | x ∈ Ioo (0 : ℝ) 2 ∧ ∃ a > (0 : ℝ), ∃ ν,
    V.region.IsFrame (φ e) g (w x) (EuclideanSpace.single 2 (a * outward d)) ν}
  have hU : ∀ d, IsOpen (U d) := fun d => by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro x ⟨hx, a, ha, ν, hf⟩
    have hx0 := hx.1.ne'
    have h1 : (EuclideanSpace.single 2 (a * outward d) : Space) =
        (a * outward d * outward top / x) • w x := by
      ext i
      fin_cases i <;> simp [w]
      field_simp
      linear_combination -outward d * ho top
    rw [h1] at hf
    have h2 := eventually_isFrame_smul hg hφ isOpen_ball (fun v hv => mem_ball_zero_iff.1 hv)
      (fun v hv τ ν hf => by
        obtain ⟨h2, h3, h4, h5, -⟩ := h.of_isFrame e v τ ν (mem_ball_zero_iff.1 hv) hf
        exact ⟨h3, by rwa [h2, abs_zero, abs_pos], h5⟩) (mem_ball_zero_iff.2 (hw hx))
      (σ := outward d * outward top) (by
        have : outward d * outward top * (a * outward d * outward top / x) = a / x := by
          field_simp
          linear_combination ho d * outward top ^ 2 + ho top
        rw [this]
        exact div_pos ha hx.1) hf
    have h3 : Tendsto (fun y => y / x) (𝓝 x) (𝓝 1) := by
      simpa [hx0] using (continuous_id.div_const x).tendsto x
    filter_upwards [h3.eventually h2, Ioo_mem_nhds hx.1 hx.2] with y hy hy'
    obtain ⟨c, ν', hc, hf'⟩ := hy
    refine ⟨hy', outward d * outward top * c * x, mul_pos hc hx.1, ν', ?_⟩
    convert hf' using 1
    · ext i
      fin_cases i <;> simp [w]
      field_simp
    · ext i
      fin_cases i <;> simp [w]
      linear_combination c * x * outward top * ho d
  have hdisj : Disjoint (U true) (U false) := by
    refine disjoint_left.2 ?_
    rintro x ⟨hx, a, ha, ν, hf⟩ ⟨-, a', ha', ν', hf'⟩
    have h1 := congrArg (fun v : Space => v 2) (hf.unique hg hφ (hw hx) hf').1
    simp [outward] at h1
    linarith
  have hcov : Ico (1 : ℝ) 2 ⊆ U true ∪ U false := fun x hx => by
    have hx' : x ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hx.1], hx.2⟩
    obtain ⟨τ, ν, hf⟩ := h.exists_isFrame e top x hx
    obtain ⟨-, -, -, ⟨a, rfl⟩, -⟩ := h.of_isFrame e _ τ ν (hw hx') hf
    have h2 : a • w x = EuclideanSpace.single 2 (a * (outward top * x)) := by
      ext i
      fin_cases i <;> simp [w]
    have h1 : a * (outward top * x) ≠ 0 := fun h1 => hf.ne_zero hg hφ (h2.trans (by
      rw [h1]
      simp))
    rw [show a • (EuclideanSpace.single 2 (outward top * x) : Space) = _ from h2] at hf
    obtain h1 | h1 := h1.lt_or_gt
    · refine Or.inr ⟨hx', -(a * (outward top * x)), neg_pos.2 h1, ν, ?_⟩
      rwa [show outward false = -1 from if_neg Bool.false_ne_true, neg_mul_neg, mul_one]
    · refine Or.inl ⟨hx', a * (outward top * x), h1, ν, ?_⟩
      rwa [show outward true = 1 from if_pos rfl, mul_one]
  have key : ∀ d, Ico (1 : ℝ) 2 ⊆ U d → ∀ x ∈ Ico (1 : ℝ) 2, ∀ τ ν,
      V.region.IsFrame (φ e) g (EuclideanSpace.single 2 (outward top * x)) τ ν →
        ∃ a > (0 : ℝ), τ = EuclideanSpace.single 2 (a * outward d) := fun d hd x hx τ ν hf => by
    obtain ⟨hx', a, ha, ν', hf'⟩ := hd hx
    exact ⟨a, ha, (hf.unique hg hφ (hw hx') hf').1⟩
  obtain h1 | h1 := isPreconnected_Ico.subset_or_subset (hU true) (hU false) hdisj hcov
  exacts [⟨true, key _ h1⟩, ⟨false, key _ h1⟩]

variable (V g φ e) in
/-- Outside the unit sphere of the foot `e` of the 1-handle `φ` the bands `g` have two vertical
strands, with the directions `d`. -/
def HasFrames (d : Bool → Bool) : Prop :=
  (∀ v τ ν, ‖v‖ ∈ Ico (1 : ℝ) 2 → V.region.IsFrame (φ e) g v τ ν →
    ∃ top, ∃ x ∈ Ico (1 : ℝ) 2, ∃ c > (0 : ℝ), ∃ b > (0 : ℝ), ∃ a : ℝ,
      v = EuclideanSpace.single 2 (outward top * x) ∧
      τ = EuclideanSpace.single 2 (c * outward (d top)) ∧
      ν = EuclideanSpace.single 2 a - EuclideanSpace.single 1 b) ∧
  ∀ top, ∀ x ∈ Ico (1 : ℝ) 2, ∃ c > (0 : ℝ), ∃ b > (0 : ℝ), ∃ a : ℝ,
    V.region.IsFrame (φ e) g (EuclideanSpace.single 2 (outward top * x))
      (EuclideanSpace.single 2 (c * outward (d top)))
      (EuclideanSpace.single 2 a - EuclideanSpace.single 1 b)

/-- The frames of the two strands outside the spheres of radius `1`. -/
theorem IsCrossed.exists_hasFrames (h : V.IsCrossed g φ) (hg : IsBandGerm (𝓡 3) g) :
    ∃ d : Bool → Bool → Bool, ∀ e, V.HasFrames g φ e (d e) := by
  choose d hd using h.exists_direction hg
  have key : ∀ e top, ∀ x ∈ Ico (1 : ℝ) 2, ∀ τ ν,
      V.region.IsFrame (φ e) g (EuclideanSpace.single 2 (outward top * x)) τ ν →
        ∃ c > (0 : ℝ), ∃ b > (0 : ℝ), ∃ a : ℝ, τ = EuclideanSpace.single 2 (c * outward (d e top)) ∧
          ν = EuclideanSpace.single 2 a - EuclideanSpace.single 1 b := fun e top x hx τ ν hf => by
    obtain ⟨c, hc, hτ⟩ := hd e top x hx τ ν hf
    obtain ⟨-, -, -, -, b, hb, a, hν⟩ := h.of_isFrame e _ τ ν (by
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_outward_mul, abs_of_pos (by linarith [hx.1])]
      exact hx.2) hf
    refine ⟨c, hc, b, hb, a * (outward top * x), hτ, hν.trans ?_⟩
    congr 1
    ext i
    fin_cases i <;> simp
  refine ⟨d, fun e => ⟨fun v τ ν hv hf => ?_, fun top x hx => ?_⟩⟩
  · obtain ⟨h0, h1, h2, -⟩ := h.of_isFrame e v τ ν hv.2 hf
    obtain ⟨top, x, hx, hxv⟩ : ∃ top, ∃ x > 0, v 2 = outward top * x := by
      obtain h2 | h2 := h2.lt_or_gt
      · exact ⟨false, -v 2, by linarith, by simp [outward]⟩
      · exact ⟨true, v 2, h2, by simp [outward]⟩
    obtain rfl : v = EuclideanSpace.single 2 (outward top * x) := by
      rw [← hxv]
      exact eq_single_two h0 h1
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_outward_mul, abs_of_pos hx] at hv
    obtain ⟨c, hc, b, hb, a, h3⟩ := key e top x hv τ ν hf
    exact ⟨top, x, hv, c, hc, b, hb, a, rfl, h3⟩
  · obtain ⟨τ, ν, hf⟩ := h.exists_isFrame e top x hx
    obtain ⟨c, hc, b, hb, a, rfl, rfl⟩ := key e top x hx τ ν hf
    exact ⟨c, hc, b, hb, a, hf⟩

/-- Near an upright foot the picture of the bands consists of two vertical strands outside the unit
sphere of the foot. -/
theorem HasFrames.inter_ball_eq {d : Bool → Bool} (h : V.HasFrames g φ e d) (hφ : φ ∈ V.handles)
    (hup : IsUprightFoot φ e r₀) :
    {z | z ∈ frameFigure V.height X (V.IsPicturePoint (cutRadius fun _ => 1) g) ∧
      z.1 ∈ toCube V.height '' (φ e '' ball 0 2)} =
    frameFigure V.height X fun p τ ν => ∃ top : Bool, ∃ x ∈ Ico (1 : ℝ) 2,
        p = φ e (EuclideanSpace.single 2 (outward top * x)) ∧
        τ = EuclideanSpace.single 2 (outward (d top)) ∧ ν = EuclideanSpace.single 1 (-1) := by
  rw [frameFigure_inter_ball hφ hup]
  have ho : ∀ d : Bool, outward d * outward d = 1 := fun d => by cases d <;> simp [outward]
  refine Subset.antisymm (frameFigure_subset ?_) (frameFigure_subset ?_)
  · rintro _ _ _ ⟨v, τ, ν, hv, hf, rfl, rfl, rfl⟩
    obtain ⟨top, x, hx, c, hc, b, hb, a, rfl, rfl, rfl⟩ := h.1 v τ ν hv hf
    refine ⟨c⁻¹, inv_pos.2 hc, b⁻¹, inv_pos.2 hb, -(a * outward (d top) / (b * c)), top, x, hx, rfl,
      ?_, ?_⟩
    · rw [mirror_single_two]
      ext i
      fin_cases i <;> simp [hc.ne']
    · rw [mirror_sub, mirror_single_two, mirror_single_two, mirror_single_one]
      ext i
      fin_cases i <;> simp [hb.ne']
      field_simp
      linear_combination -a * ho (d top)
  · rintro _ _ _ ⟨top, x, hx, rfl, rfl, rfl⟩
    obtain ⟨c, hc, b, hb, a, hf⟩ := h.2 top x hx
    refine ⟨c, hc, b, hb, a * outward (d top), _, _, _, ?_, hf, rfl, ?_, ?_⟩
    · rwa [PiLp.norm_single, Real.norm_eq_abs, abs_outward_mul, abs_of_pos (by linarith [hx.1])]
    · rw [mirror_single_two]
      ext i
      fin_cases i <;> simp
    · rw [mirror_sub, mirror_single_two, mirror_single_one]
      ext i
      fin_cases i <;> simp
      linear_combination a * ho (d top)

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
