/-
The picture of a framed link inside the cube of a foot.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.ConeCube
import Canon.Lemmas.FurtherNotions.KirbyValue.CouponsInside
import Canon.Lemmas.FurtherNotions.KirbyValue.FootPlaces
import Canon.Lemmas.FurtherNotions.KirbyValue.ShellLegs
import Canon.Lemmas.FurtherNotions.KirbyValue.ShrunkCoupon

/-!
# Pictures inside the cube of a foot

The front boundary of a relative handlebody is cut along two systems of spheres that differ at one
foot of a 1-handle.  Inside the cube of this foot the picture at the first cut consists of the
radial legs of the coupon and of the cores in the shell.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.outerLeg_inside_iff`: the leg to the bottom or to the
  top of the cube.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsShellStep.frameFigure_inside`: the whole picture.
-/

open Set Function Metric RibbonGraphB
open scoped ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The direction of the centre of the bottom or the top of the box is vertical. -/
theorem smul_boxDirection_half (top : Bool) (r : ℝ) :
    r • boxDirection top (1 / 2, 1 / 2) = EuclideanSpace.single 2 (r * outward top) := by
  have h : √((4 * (1 / 2) - 2) ^ 2 + (2 - 4 * (1 / 2)) ^ 2 + 1 : ℝ) = 1 := by norm_num
  rw [boxDirection, h, inv_one, one_smul]
  ext i
  fin_cases i
  · show r * (4 * (1 / 2) - 2) = (0 : ℝ)
    norm_num
  · show r * (2 - 4 * (1 / 2)) = (0 : ℝ)
    norm_num
  · rfl

/-- The reflection fixes the vertical vectors. -/
theorem mirror_single_two (e : Bool) (r : ℝ) :
    mirror e (EuclideanSpace.single 2 r) = EuclideanSpace.single 2 r := by
  ext i
  cases e <;> fin_cases i <;> simp [mirror]

/-- The reflection keeps the absolute value of the first coordinate. -/
theorem abs_mirror_zero (e : Bool) (v : Space) : |mirror e v 0| = |v 0| := by
  cases e <;> simp [mirror]

/-- Frames with the same directions and the same sides give the same ribbons. -/
theorem mem_frameFigure_of_sameRibbon {C : Type*} {h : ℝ} {X : C}
    {S S' : Space → Space → Space → Prop} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ frameFigure h X S) (H : ∀ p τ ν, S p τ ν → toCube h p = z.1 →
      ∃ τ' ν', SameRibbon τ ν τ' ν' ∧ S' p τ' ν') : z ∈ frameFigure h X S' :=
  mem_frameFigure hz fun p τ ν hp hpz => by
    obtain ⟨_, _, ⟨a, ha, b, hb, k, rfl, rfl⟩, hS⟩ := H p τ ν hp hpz
    exact ⟨a, ha, b, hb, k, hS⟩

namespace OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {n : ℕ} {g : Fin n → ℝ × ℝ → V.region.Front}
  {ρ ρ' : AttachingMap → Bool → ℝ} {φ : AttachingMap} {e top : Bool} {c a b r₀ : ℝ}
  {k l : ℝ → ℝ} {C : Type*} {X : C} {p τ ν : Space}

/-- **The outer leg inside the cube of a foot.** -/
theorem outerLeg_inside_iff (hρ : ∀ φ ∈ V.region.feet, ∀ e, 0 < ρ φ e) (hφ : φ ∈ V.region.feet)
    (hup : IsUprightFoot φ e r₀) (hf : IsFootProfile top c a b k l) (hb : b ≤ 2)
    (hab : a ≤ b)
    (hout : ∀ x : OuterLeg s t, ((V.legFoot x).1.1, (V.legFoot x).2) = (φ, e) → x.1.1 = !top) :
    (∃ (x : OuterLeg s t) (z : ℝ), outward x.1.1 * z ∈
        Icc (ρ (V.legFoot x).1 (V.legFoot x).2 / 8) 1 ∧ p = V.outerPoint x z ∧
          τ = EuclideanSpace.single 2 1 ∧ ν = EuclideanSpace.single 1 (-1)) ∧
      toCube V.height p ∈ footCube V.height (φ e 0) r₀ k l '' Icc 0 1 ↔
    IsRadialLeg φ e (!top) (V.outerPlaces φ e) (Icc (ρ φ e) (outward (!top) * l (level !top)))
      p τ ν := by
  have ho := outward_mul_self (!top)
  -- the points of a leg over its place
  have hpt : ∀ r : ℝ, mirror e (r • boxDirection (!top) (1 / 2, 1 / 2)) =
      EuclideanSpace.single 2 (outward (!top) * r) := fun r => by
    rw [smul_boxDirection_half, mirror_single_two, mul_comm]
  have hv : (outward true * outward (!top)) • boxDirection (!top) (1 / 2, 1 / 2) =
      EuclideanSpace.single 2 1 := by
    rw [smul_boxDirection_half, mul_assoc, ho, mul_one]
    rfl
  rw [hup.toCube_mem_footCube_iff V.height_pos hf hb]
  constructor
  · rintro ⟨⟨x, z, hz, rfl, rfl, rfl⟩, v, hv', hvb, hvc⟩
    have hpos : 0 < outward x.1.1 * z := by
      linarith [hz.1, hρ _ (V.legFoot x).1.2 (V.legFoot x).2]
    obtain ⟨h1, h2, h3, -, -⟩ := eq_of_outerPoint_eq x hpos hφ
      (mem_closedBall_zero_iff.2 (hvb.trans hb)) hv'
    have hx : x.1.1 = !top := hout x (by rw [h1, h2])
    rw [← h1, ← h2, hx] at hz
    rw [hx] at hpos
    have e1 : (8 * z : ℝ) = outward (!top) * (8 * (outward (!top) * z)) := by
      linear_combination -8 * z * ho
    rw [e1] at h3
    rw [h3, mirror_single_two, hf.single_mem_image_iff (by linarith)] at hvc
    exact ⟨(1 / 2, true), ⟨rfl, x, by rw [h1, h2]⟩, 8 * (outward (!top) * z),
      ⟨by linarith [hz.1], hvc⟩, by rw [hpt, ← h3, hv'], hv.symm, rfl⟩
  · rintro ⟨_, ⟨rfl, x, hx⟩, r, hr, rfl, rfl, rfl⟩
    have hr0 := (hρ φ hφ e).trans_le hr.1
    obtain ⟨h1, h2⟩ := Prod.mk.inj hx
    have h3 := hout x hx
    have h4 := hf.mem
    have h5 : ‖mirror e (r • boxDirection (!top) (1 / 2, 1 / 2))‖ = r := by
      rw [norm_mirror, norm_smul, norm_boxDirection, mul_one, Real.norm_of_nonneg hr0.le]
    refine ⟨⟨x, outward (!top) * r / 8, ?_, ?_, hv, rfl⟩, _, rfl, ?_, ?_⟩
    · rw [h1, h2, h3, mul_div_assoc', ← mul_assoc, ho, one_mul]
      constructor <;> linarith [hr.1, hr.2, h4.2]
    · rw [← one_mul (outward (!top) * r / 8), outerPoint_mul, one_smul, h1, h2, hpt]
      congr 2
      ring
    · rw [h5]
      linarith [hr.2, h4.2]
    · rw [hpt, mirror_single_two, hf.single_mem_image_iff hr0.le]
      exact hr.2

/-- A leg in the coordinates of an upright foot, read in space. -/
theorem _root_.FurtherNotions.RelativeHandlebody.IsLegFrame.sameRibbon {x : ℝ × Bool}
    (hup : IsUprightFoot φ e r₀) {v : Space} (hv : ‖v‖ < 2) (h : IsLegFrame e top x τ ν) :
    SameRibbon ((outward x.2 * outward top) • boxDirection top (1 / 2, x.1))
      (EuclideanSpace.single 1 (-1)) (fderiv ℝ (φ e) v τ) (fderiv ℝ (φ e) v ν) := by
  obtain ⟨⟨k, hk, h1⟩, b, hb, k', h2⟩ := h
  have ho : (outward x.2 * outward top) * (outward x.2 * outward top) = 1 := by
    rw [mul_mul_mul_comm, outward_mul_self, outward_mul_self, one_mul]
  refine ⟨r₀ * k, mul_pos hup.1 hk, r₀ * b, mul_pos hup.1 hb,
    r₀ * k' * (outward x.2 * outward top), ?_, ?_⟩
  · rw [hup.fderiv_apply hv, h1]
    module
  · rw [hup.fderiv_apply hv, h2, smul_smul _ (_ * _), mul_assoc (r₀ * k'), ho]
    ext i
    fin_cases i <;> simp <;> ring

/-- **The picture inside the cube of a foot.** -/
theorem IsShellStep.frameFigure_inside (h : V.IsShellStep g ρ ρ' φ e top a b) (hρ : V.IsCut ρ)
    (hup : IsUprightFoot φ e r₀) (hf : IsFootProfile top (ρ φ e) a b k l)
    (hout : ∀ x : OuterLeg s t, ((V.legFoot x).1.1, (V.legFoot x).2) = (φ, e) → x.1.1 = !top) :
    {z | z ∈ frameFigure V.height X (V.IsPicturePoint ρ g) ∧
      z.1 ∈ footCube V.height (φ e 0) r₀ k l '' Icc 0 1} =
    frameFigure V.height X fun p τ ν =>
      (∃ d, IsRadialLeg φ e d (V.footPlaces g φ e top a d)
        (Icc (ρ φ e) (if d = top then a else outward (!top) * l (level !top))) p τ ν) ∨
      V.region.IsFrame id g p τ ν ∧ p ∈ footShell φ e top a b '' Icc 0 1 := by
  have hb2 : b < 2 := h.snd_lt.trans h.lt_two
  have ha0 : 0 < a := h.pos.trans h.lt_fst
  have hρ0 : ∀ φ ∈ V.region.feet, ∀ e, 0 < ρ φ e := fun φ hφ e => by
    linarith [(hρ.mem φ hφ e).1]
  have hleg := fun p τ ν => outerLeg_inside_iff (p := p) (τ := τ) (ν := ν) hρ0 h.mem hup hf hb2.le
    h.lt.le hout
  have hcube := fun p => hup.toCube_mem_footCube_iff V.height_pos hf hb2.le (p := p)
  ext z
  constructor
  · rintro ⟨hz, hzc⟩
    refine mem_frameFigure_of_sameRibbon hz fun p τ ν hp hpz => ?_
    rw [← hpz] at hzc
    obtain ⟨hf', hp⟩ | hp := isPicturePoint_iff.1 hp
    · obtain ⟨v, rfl, hvb, -⟩ := (hcube p).1 hzc
      have hv2 := mem_closedBall_zero_iff.2 (hvb.trans hb2.le)
      have hcv : ρ φ e ≤ ‖v‖ := not_lt.1 fun h' =>
        hp φ h.mem e (mem_image_of_mem _ (mem_ball_zero_iff.2 h'))
      obtain ⟨τ', ν', hf'', rfl, rfl⟩ := (Region.isFrame_apply_iff h.mem hv2).1 hf'
      have hcone := h.lt_cone v τ' ν' ⟨hcv, hvb.trans h.snd_lt.le⟩ hf''
      rcases le_or_gt ‖v‖ a with hva | hva
      · obtain ⟨x, hx, hxv, hxf⟩ := h.isRadialZone_fst.exists_legPlace (top := top) ⟨hcv, hva⟩
          ⟨h.lt_fst.le, le_rfl⟩ ha0 hf'' (by linarith [norm_nonneg v])
        refine ⟨_, _, (hxf.sameRibbon hup (hvb.trans_lt hb2)).symm, Or.inl ⟨top, x, ?_, ‖v‖, ?_,
          by rw [← hxv], rfl, rfl⟩⟩
        · rwa [footPlaces, if_pos rfl]
        · rw [if_pos rfl]
          exact ⟨hcv, hva⟩
      · have h1 := fun i => (PiLp.norm_apply_le (mirror e v) i).trans
          ((norm_mirror e v).trans_le hcone.le)
        obtain ⟨q, hq, h2⟩ : mirror e v ∈ shellBox top a b '' Icc 0 1 := by
          rw [image_shellBox top ha0 h.lt]
          exact ⟨h1 0, h1 1, by rw [norm_mirror]; exact ⟨hva.le, hvb⟩⟩
        exact ⟨_, _, .refl _ _, Or.inr ⟨hf', q, hq, by rw [footShell, h2, mirror_mirror]⟩⟩
    · refine ⟨_, _, .refl _ _, Or.inl ⟨!top, ?_⟩⟩
      rw [footPlaces, if_neg (by simp), if_neg (by simp)]
      exact (hleg p τ ν).1 ⟨hp, hzc⟩
  · intro hz
    have H : ∀ p τ ν, ((∃ d, IsRadialLeg φ e d (V.footPlaces g φ e top a d)
        (Icc (ρ φ e) (if d = top then a else outward (!top) * l (level !top))) p τ ν) ∨
      V.region.IsFrame id g p τ ν ∧ p ∈ footShell φ e top a b '' Icc 0 1) →
        toCube V.height p ∈ footCube V.height (φ e 0) r₀ k l '' Icc 0 1 ∧
          ∃ τ' ν', SameRibbon τ ν τ' ν' ∧ V.IsPicturePoint ρ g p τ' ν' := by
      rintro p τ ν (⟨d, hd⟩ | ⟨hf', hp⟩)
      · by_cases hdt : d = top
        · subst hdt
          rw [footPlaces, if_pos rfl, if_pos rfl] at hd
          obtain ⟨x, hx, r, hr, rfl, rfl, rfl⟩ := hd
          have hr0 : 0 < r := h.pos.trans_le hr.1
          have hr2 : r < 2 := (hr.2.trans h.lt.le).trans_lt hb2
          obtain ⟨τ', ν', h1, h2⟩ := h.isRadialZone_fst.exists_isFrame ⟨h.lt_fst.le, le_rfl⟩ ha0 hr
            hr0 hx
          set u := boxDirection d (1 / 2, x.1)
          have hn : ‖mirror e (r • u)‖ = r := by
            rw [norm_mirror, norm_smul, norm_boxDirection, mul_one, Real.norm_of_nonneg hr0.le]
          obtain ⟨⟨h3, h4, -, -⟩, -⟩ := h.isRadialZone_fst _ _ _ (by rwa [hn]) h1
          have hcone := h.lt_cone _ _ _ (by
            rw [hn]
            exact ⟨hr.1, (hr.2.trans h.lt.le).trans h.snd_lt.le⟩) h1
          have hv2 : mirror e (r • u) ∈ closedBall (0 : Space) 2 := by
            rw [mem_closedBall_zero_iff, hn]
            exact hr2.le
          refine ⟨(hcube _).2 ⟨_, rfl, ?_, ?_⟩, _, _, h2.sameRibbon hup (by rwa [hn]), .outside
            ((Region.isFrame_apply_iff h.mem hv2).2 ⟨_, _, h1, rfl, rfl⟩)
              (apply_notMem_balls hρ h.mem hv2 (by rw [hn]; exact hr.1))⟩
          · rw [hn]
            exact hr.2.trans h.lt.le
          · rw [mirror_mirror]
            refine hf.exists_coneChart_eq h3 ?_ ?_ (by rwa [← norm_mirror e, hn])
            · rwa [← abs_mirror_zero e]
            · have h5 : 0 < outward d * mirror e (r • u) 2 := by linarith
              exact h5
        · obtain rfl := Bool.eq_not.2 hdt
          rw [footPlaces, if_neg hdt, if_neg hdt] at hd
          obtain ⟨h1, h2⟩ := (hleg p τ ν).2 hd
          exact ⟨h2, τ, ν, .refl _ _, isPicturePoint_iff.2 (Or.inr h1)⟩
      · obtain ⟨q, hq, rfl⟩ := hp
        have h1 : shellBox top a b q ∈ shellBox top a b '' Icc 0 1 := mem_image_of_mem _ hq
        rw [image_shellBox top ha0 h.lt] at h1
        have hn := norm_mirror e (shellBox top a b q)
        refine ⟨(hcube _).2 ⟨_, rfl, hn.trans_le h1.2.2.2, ?_⟩, τ, ν, .refl _ _, .outside hf'
          (apply_notMem_balls hρ h.mem (mem_closedBall_zero_iff.2
            (hn.trans_le (h1.2.2.2.trans hb2.le))) (hn.ge.trans' (h.lt_fst.le.trans h1.2.2.1)))⟩
        rw [mirror_mirror]
        exact hf.mem_image_of_mem_shell ha0 h.lt h1.1 h1.2.1 h1.2.2
    refine ⟨mem_frameFigure_of_sameRibbon hz fun p τ ν hp _ => (H p τ ν hp).2, ?_⟩
    · obtain ⟨p, τ, ν, hp, a, -, b, -, k, rfl⟩ := hz
      exact (H p τ ν hp).1

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
