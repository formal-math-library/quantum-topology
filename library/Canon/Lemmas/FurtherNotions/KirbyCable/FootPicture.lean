/-
The picture of a framed link in the cube of a foot.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.Inside
import Canon.Lemmas.FurtherNotions.KirbyValue.LegObjects
import Canon.Lemmas.FurtherNotions.KirbyValue.Swallow

/-!
# The picture in the cube of a foot

Near the spheres of the cut a straight framed link is radial.  In the cube of a foot its picture
consists of the coupon of the foot with radial legs.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsShellStep.frameFigure_inside_of_isRadialZone`: the
  ribbons in the cube of a foot.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsStraightUp.exists_inside_picture`: the picture in
  the cubes of all feet.
-/

open CategoryTheory Set Function Metric RibbonGraphB

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {n : ℕ} {g : Fin n → ℝ × ℝ → V.region.Front}
  {ρ ρ' : AttachingMap → Bool → ℝ} {φ : AttachingMap} {e top : Bool} {a b c r₀ : ℝ}
  {k l : ℝ → ℝ} {C : Type*} {X : C}

/-- The cores near the page at which the bands are straight lie in cones. -/
theorem IsStraightUp.lt_cone (hg : V.IsStraightUp g c) (hφ : φ ∈ V.region.feet) {J : Set ℝ}
    (hz : V.IsRadialZone g φ e J) (hc : cutRadius (fun _ => c) φ e ∈ J) {v τ ν : Space}
    (hv : ‖v‖ ∈ J) (hf : V.region.IsFrame (φ e) g v τ ν) :
    ‖v‖ < 2 * (outward (V.legSide φ) * v 2) := by
  have hr := hg.1.isCut.mem φ hφ e
  obtain ⟨⟨h1, h2, -⟩, h3⟩ := hz v τ ν hv hf
  have hv2 : v 2 ≠ 0 := abs_pos.1 ((abs_nonneg _).trans_lt h2)
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 fun h => hv2 (by simp [h])
  have h4 : 0 < outward (V.legSide φ) * v 2 := by
    by_cases h : φ ∈ standardFeet s 0 ∪ V.handles
    · rw [legSide_eq_true_iff.2 h, outward, if_pos rfl, one_mul]
      by_contra hn
      have hr0 : 0 < cutRadius (fun _ => c) φ e / ‖v‖ := div_pos (by linarith [hr.1]) hv0
      have hrv : ‖(cutRadius (fun _ => c) φ e / ‖v‖) • v‖ = cutRadius (fun _ => c) φ e := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le, div_mul_cancel₀ _ hv0.ne']
      obtain ⟨x, -, y, -, k, h5⟩ := h3 _ hr0 (by rwa [hrv])
      refine (hg.2 φ h e).subset ⟨hrv, ?_, _, _, h5⟩
      show 0 < -1 * (_ * v 2)
      nlinarith [lt_of_le_of_ne (not_lt.1 hn) hv2]
    · rw [Bool.eq_false_iff.2 fun h' => h (legSide_eq_true_iff.1 h')]
      obtain ⟨i, -, rfl⟩ := hφ.resolve_left h
      obtain ⟨j, x, k, -, hk, rfl, -⟩ := hf
      have h5 : standardFoot i V.height e (k (x, 0)) 2 < V.height := hk.self_of_nhds.1.1.2
      rw [standardFoot_apply_two] at h5
      show 0 < -1 * _
      linarith
  have h5 := EuclideanSpace.real_norm_sq_eq v
  rw [Fin.sum_univ_three, h1] at h5
  have h6 : (outward (V.legSide φ) * v 2) ^ 2 = v 2 ^ 2 := by
    cases V.legSide φ <;> simp [outward]
  refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
  rw [h5, mul_pow, h6]
  linarith [sq_lt_sq.2 h2, sq_nonneg (v 0)]

/-- Straight bands are radial between the sphere of the cut and a sphere near it. -/
theorem IsStraightUp.exists_isShellStep (hg : V.IsStraightUp g c) : ∃ δ > 0, ∀ φ ∈ V.region.feet,
    ∀ e a b, cutRadius (fun _ => c) φ e < a → a < b → b < cutRadius (fun _ => c) φ e + δ →
      V.IsRadialZone g φ e (Icc (cutRadius (fun _ => c) φ e) b) ∧
        ∃ ρ', V.IsShellStep g (cutRadius fun _ => c) ρ' φ e (V.legSide φ) a b := by
  classical
  obtain ⟨δ, hδ, hz⟩ := hg.1.exists_isRadialZone
  rcases V.region.feet.eq_empty_or_nonempty with h0 | ⟨ψ, hψ⟩
  · exact ⟨1, one_pos, fun φ hφ => by simp [h0] at hφ⟩
  have hc := fun e => (hg.1.isCut.mem ψ hψ e).2
  refine ⟨min δ (min (2 - c) (2 - c⁻¹)), lt_min hδ (lt_min (sub_pos.2 (hc false))
    (sub_pos.2 (hc true))), fun φ hφ e a b ha hab hb => ?_⟩
  obtain ⟨r, hbr, hr⟩ := exists_between hb
  have hr2 : r < 2 := by
    have h1 := hr.trans_le (add_le_add_right (min_le_right _ _) _)
    cases e
    · exact (h1.trans_le (add_le_add_right (min_le_left _ _) _)).trans_eq (add_sub_cancel _ _)
    · exact (h1.trans_le (add_le_add_right (min_le_right _ _) _)).trans_eq (add_sub_cancel _ _)
  have hzr : V.IsRadialZone g φ e (Icc (cutRadius (fun _ => c) φ e) r) :=
    (hz φ hφ e).mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2, min_le_left δ (min (2 - c)
      (2 - c⁻¹))]⟩
  refine ⟨hzr.mono (Icc_subset_Icc_right hbr.le), fun ψ d => if (ψ, d) = (φ, e) then r else
    cutRadius (fun _ => c) ψ d, hφ, by linarith [(hg.1.isCut.mem φ hφ e).1], ha, hab, ?_, ?_,
    fun ψ _ d hd => if_neg hd, hzr.mono (Icc_subset_Icc_right (hab.le.trans hbr.le)), ?_,
    fun v τ ν hv hf => hg.lt_cone hφ hzr ⟨le_rfl, ?_⟩ ?_ hf⟩
  · rwa [if_pos rfl]
  · rwa [if_pos rfl]
  · rw [if_pos rfl]
    exact hzr.mono (Icc_subset_Icc_left (ha.le.trans hab.le))
  · exact (ha.trans (hab.trans hbr)).le
  · rwa [if_pos rfl] at hv

/-- **A radial link in the cube of a foot** consists of radial legs. -/
theorem IsShellStep.frameFigure_inside_of_isRadialZone (h : V.IsShellStep g ρ ρ' φ e top a b)
    (hz : V.IsRadialZone g φ e (Icc (ρ φ e) b)) (hρ : V.IsCut ρ) (hup : IsUprightFoot φ e r₀)
    (hf : IsFootProfile top (ρ φ e) a b k l)
    (hout : ∀ x : OuterLeg s t, ((V.legFoot x).1.1, (V.legFoot x).2) = (φ, e) → x.1.1 = !top) :
    {z | z ∈ frameFigure V.height X (V.IsPicturePoint ρ g) ∧
      z.1 ∈ footCube V.height (φ e 0) r₀ k l '' Icc 0 1} =
    frameFigure V.height X fun p τ ν => ∃ d, IsRadialLeg φ e d (V.footPlaces g φ e top b d)
      (Icc (ρ φ e) (if d = top then b else outward (!top) * l (level !top))) p τ ν := by
  have hb2 : b < 2 := h.snd_lt.trans h.lt_two
  have hb0 : 0 < b := h.pos.trans (h.lt_fst.trans h.lt)
  have hbz : b ∈ Icc (ρ φ e) b := ⟨(h.lt_fst.trans h.lt).le, le_rfl⟩
  have hρ0 : ∀ φ ∈ V.region.feet, ∀ e, 0 < ρ φ e := fun φ hφ e => by
    linarith [(hρ.mem φ hφ e).1]
  have hleg := fun p τ ν => outerLeg_inside_iff (p := p) (τ := τ) (ν := ν) hρ0 h.mem hup hf hb2.le
    h.lt.le hout
  ext z
  constructor
  · rintro ⟨hz', hzc⟩
    refine mem_frameFigure_of_sameRibbon hz' fun p τ ν hp hpz => ?_
    rw [← hpz] at hzc
    obtain ⟨hf', hp⟩ | hp := isPicturePoint_iff.1 hp
    · obtain ⟨v, rfl, hvb, -⟩ := (hup.toCube_mem_footCube_iff V.height_pos hf hb2.le).1 hzc
      have hcv : ρ φ e ≤ ‖v‖ := not_lt.1 fun h' =>
        hp φ h.mem e (mem_image_of_mem _ (mem_ball_zero_iff.2 h'))
      obtain ⟨τ', ν', hf'', rfl, rfl⟩ := (Region.isFrame_apply_iff h.mem
        (mem_closedBall_zero_iff.2 (hvb.trans hb2.le))).1 hf'
      have hcone := h.lt_cone v τ' ν' ⟨hcv, hvb.trans h.snd_lt.le⟩ hf''
      obtain ⟨x, hx, hxv, hxf⟩ := hz.exists_legPlace (top := top) ⟨hcv, hvb⟩ hbz hb0 hf''
        (by linarith [norm_nonneg v])
      refine ⟨_, _, (hxf.sameRibbon hup (hvb.trans_lt hb2)).symm, top, x, ?_, ‖v‖, ?_,
        by rw [← hxv], rfl, rfl⟩
      · rwa [footPlaces, if_pos rfl]
      · rw [if_pos rfl]
        exact ⟨hcv, hvb⟩
    · refine ⟨_, _, .refl _ _, !top, ?_⟩
      rw [footPlaces, if_neg (by simp), if_neg (by simp)]
      exact (hleg p τ ν).1 ⟨hp, hzc⟩
  · intro hz'
    have H : ∀ p τ ν, (∃ d, IsRadialLeg φ e d (V.footPlaces g φ e top b d) (Icc (ρ φ e)
        (if d = top then b else outward (!top) * l (level !top))) p τ ν) →
        toCube V.height p ∈ footCube V.height (φ e 0) r₀ k l '' Icc 0 1 ∧
          ∃ τ' ν', SameRibbon τ ν τ' ν' ∧ V.IsPicturePoint ρ g p τ' ν' := by
      rintro p τ ν ⟨d, hd⟩
      by_cases hdt : d = top
      · subst hdt
        rw [footPlaces, if_pos rfl, if_pos rfl] at hd
        obtain ⟨x, hx, r, hr, rfl, rfl, rfl⟩ := hd
        have hr0 : 0 < r := h.pos.trans_le hr.1
        have hr2 : r < 2 := hr.2.trans_lt hb2
        obtain ⟨τ', ν', h1, h2⟩ := hz.exists_isFrame hbz hb0 hr hr0 hx
        have hn : ‖mirror e (r • boxDirection d (1 / 2, x.1))‖ = r := by
          rw [norm_mirror, norm_smul, norm_boxDirection, mul_one, Real.norm_of_nonneg hr0.le]
        obtain ⟨⟨h3, h4, -, -⟩, -⟩ := hz _ _ _ (by rwa [hn]) h1
        have hcone := h.lt_cone _ _ _ (by
          rw [hn]
          exact ⟨hr.1, hr.2.trans h.snd_lt.le⟩) h1
        have hv2 : mirror e (r • boxDirection d (1 / 2, x.1)) ∈ closedBall (0 : Space) 2 := by
          rw [mem_closedBall_zero_iff, hn]
          exact hr2.le
        exact ⟨h.toCube_mem_footCube hup hf h3 h4 (by linarith) (by rwa [hn]), _, _,
          h2.sameRibbon hup (by rwa [hn]), .outside
            ((Region.isFrame_apply_iff h.mem hv2).2 ⟨_, _, h1, rfl, rfl⟩)
            (apply_notMem_balls hρ h.mem hv2 (by rw [hn]; exact hr.1))⟩
      · obtain rfl := Bool.eq_not.2 hdt
        rw [footPlaces, if_neg hdt, if_neg hdt] at hd
        obtain ⟨h1, h2⟩ := (hleg p τ ν).2 hd
        exact ⟨h2, τ, ν, .refl _ _, isPicturePoint_iff.2 (Or.inr h1)⟩
    refine ⟨mem_frameFigure_of_sameRibbon hz' fun p τ ν hp _ => (H p τ ν hp).2, ?_⟩
    obtain ⟨p, τ, ν, hp, a, -, b, -, k, rfl⟩ := hz'
    exact (H p τ ν hp).1

variable [Category* C]

/-- **The picture in the cube of a foot** is the coupon with radial legs. -/
theorem IsStraightUp.exists_inside_picture (hg : V.IsStraightUp g c) :
    ∃ δ > 0, ∀ φ ∈ V.region.feet, ∀ e r₀,
      IsUprightFoot φ e r₀ → ∀ a b, cutRadius (fun _ => c) φ e < a → a < b →
        b < cutRadius (fun _ => c) φ e + δ → ∀ k l,
      IsFootProfile (V.legSide φ) (cutRadius (fun _ => c) φ e) a b k l →
        ∀ (X : C) (u : AttachingMap → Bool → Arrow C) (P : Boundary C),
      P.pts = (fun x => ((1 / 2, x.1), (1, 0), X, x.2)) '' V.legPlaces g φ e (V.legSide φ) b →
        KirbyCable.inside (footCube V.height (φ e 0) r₀ k l '' Icc 0 1)
          (V.picture (cutRadius fun _ => c) g X u) =
        footFigure V.height (φ e 0) r₀ (cutRadius (fun _ => c) φ e)
          (fun d => if d = V.legSide φ then b else outward (!V.legSide φ) * l (level !V.legSide φ))
          (if V.legSide φ then V.outerBoundary φ e X else P)
          (if V.legSide φ then P else V.outerBoundary φ e X) (u φ e) := by
  obtain ⟨δ, hδ, hs⟩ := hg.exists_isShellStep
  refine ⟨δ, hδ, fun φ hφ e r₀ hup a b ha hab hb k l hf X u P hP => ?_⟩
  obtain ⟨hz, ρ', h⟩ := hs φ hφ e a b ha hab hb
  have hb2 : b < 2 := h.snd_lt.trans h.lt_two
  have hr := hg.1.isCut.mem φ hφ e
  have hm := hf.mem
  obtain ⟨top, htop⟩ : ∃ top, V.legSide φ = top := ⟨_, rfl⟩
  rw [htop] at h hf hP hm ⊢
  have hout : ∀ x : OuterLeg s t, ((V.legFoot x).1.1, (V.legFoot x).2) = (φ, e) →
      x.1.1 = !top := fun x hx => by
    rw [← htop, ← (Prod.mk.inj hx).1, legSide_legFoot, Bool.not_not]
  have hPX : P.IsCentred ∧ ∀ x ∈ P.pts, x.2.2.1 = X := by
    rw [Boundary.IsCentred, hP]
    exact ⟨by rintro _ ⟨x, -, rfl⟩; exact ⟨rfl, rfl⟩, by rintro _ ⟨x, -, rfl⟩; rfl⟩
  have hA := V.isCentred_outerBoundary φ e X
  have hAX := fun x hx => (of_mem_outerBoundary (V := V) (φ := φ) (e := e) (X := X) x hx).1
  have e1 : ∀ d, endPlaces X (if d then (if top then P else V.outerBoundary φ e X) else
      if top then V.outerBoundary φ e X else P) = V.footPlaces g φ e top b d := fun d => by
    cases top <;> cases d
    exacts [endPlaces_eq hP, endPlaces_eq rfl, endPlaces_eq rfl, endPlaces_eq hP]
  rw [footFigure_eq hup (X := X) (by cases top; exacts [hPX.1, hA])
    (by cases top; exacts [hA, hPX.1]) (fun d => by
      cases top <;> cases d
      exacts [hPX.2, hAX, hAX, hPX.2]) ⟨by linarith [hr.1], hr.2.le⟩ fun d => by
        split_ifs <;> linarith [hm.2]]
  simp only [e1]
  exact Prod.ext (h.frameFigure_inside_of_isRadialZone hz hg.1.isCut hup hf hout)
    (coupons_inter_nonempty hg.1.isCut hφ hb2.le (hup.footCube_subset V.height_pos hf hb2.le)
      ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
      (hup.centre_mem_footCube V.height_pos hf hb2.le h.pos.le))

end FurtherNotions.RelativeHandlebody.OneHandlebody

end
