/-
The picture with a small coupon in the cube of the foot.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.InsideCone

/-!
# The legs of a small coupon

The coupon in a foot of a 1-handle is contracted along its legs.  In the cube of the foot the
picture consists then of radial legs.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsShellStep.frameFigure_shrunk_inside`: the ribbons
  of the picture in the cube of the foot.
-/

open Set Function Metric RibbonGraphB

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {n : ℕ} {g : Fin n → ℝ × ℝ → V.region.Front}
  {ρ ρ' : AttachingMap → Bool → ℝ} {φ : AttachingMap} {e top : Bool} {r₀ a b : ℝ}
  {k l : ℝ → ℝ} {C : Type*} {X : C} {v : Space}

/-- The radial legs outside the first sphere are drawn in the cube of the foot. -/
theorem IsShellStep.toCube_mem_footCube (h : V.IsShellStep g ρ ρ' φ e top a b)
    (hup : IsUprightFoot φ e r₀) (hf : IsFootProfile top (ρ φ e) a b k l) (h1 : v 1 = 0)
    (h0 : |v 0| < |v 2|) (h2 : 0 < outward top * v 2) (hv : ‖v‖ ∈ Icc (ρ φ e) b) :
    toCube V.height (φ e v) ∈ footCube V.height (φ e 0) r₀ k l '' Icc 0 1 := by
  have ha := h.pos.trans h.lt_fst
  refine (hup.toCube_mem_footCube_iff V.height_pos hf (h.snd_lt.trans h.lt_two).le).2
    ⟨v, rfl, hv.2, ?_⟩
  have m0 := abs_mirror_zero e v
  have m1 : mirror e v 1 = v 1 := rfl
  have m2 : mirror e v 2 = v 2 := rfl
  rcases le_total ‖v‖ a with h3 | h3
  · exact hf.exists_coneChart_eq (by rw [m1, h1]) (by rwa [m0, m2]) (by rwa [m2])
      (by rw [norm_mirror]; exact ⟨hv.1, h3⟩)
  · have h4 : |v 2| = outward top * v 2 := by
      rw [← abs_of_pos h2, abs_mul]
      cases top <;> simp [outward]
    refine hf.mem_image_of_mem_shell ha h.lt ?_ ?_ (by rw [norm_mirror]; exact ⟨h3, hv.2⟩)
    · rw [m0, m2]
      linarith
    · rw [m1, m2, h1, abs_zero]
      linarith

/-- **The picture with a small coupon in the cube of the foot** consists of radial legs. -/
theorem IsShellStep.frameFigure_shrunk_inside (h : V.IsShellStep g ρ ρ' φ e top a b)
    (hρ : V.IsCut ρ') (hup : IsUprightFoot φ e r₀) (hf : IsFootProfile top (ρ φ e) a b k l)
    (hout : ∀ x : OuterLeg s t, ((V.legFoot x).1.1, (V.legFoot x).2) = (φ, e) → x.1.1 = !top) :
    {z | z ∈ frameFigure V.height X (V.IsShrunkPoint ρ' ρ g) ∧
      z.1 ∈ footCube V.height (φ e 0) r₀ k l '' Icc 0 1} =
    frameFigure V.height X fun p τ ν =>
      ∃ d, IsRadialLeg φ e d (V.footPlaces g φ e top b d)
        (Icc (ρ φ e) (if d = top then b else outward (!top) * l (level !top))) p τ ν := by
  have hb0 : 0 < b := h.pos.trans (h.lt_fst.trans h.lt)
  have hb2 : b ≤ 2 := (h.snd_lt.trans h.lt_two).le
  have hρ0 : ∀ ψ ∈ V.region.feet, ∀ d, 0 < ρ ψ d := fun ψ hψ d => by
    by_cases hd : (ψ, d) = (φ, e)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hd
      exact h.pos
    · rw [← h.eq ψ hψ d hd]
      linarith [(hρ.mem ψ hψ d).1]
  have hbz : b ∈ Icc b (ρ' φ e) := ⟨le_rfl, h.snd_lt.le⟩
  have hρz : ρ' φ e ∈ Icc b (ρ' φ e) := ⟨h.snd_lt.le, le_rfl⟩
  have hrz : ρ' φ e ∈ Icc (ρ φ e) (ρ' φ e) :=
    ⟨(h.lt_fst.trans (h.lt.trans h.snd_lt)).le, le_rfl⟩
  have hne : (!top) ≠ top := by simp
  have hleg := fun p τ ν => outerLeg_inside_iff (p := p) (τ := τ) (ν := ν) hρ0 h.mem hup hf hb2
    h.lt.le hout
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro z ⟨hz, hzK⟩
    refine mem_frameFigure_of_sameRibbon hz fun p τ ν hp hpz => ?_
    rw [← hpz] at hzK
    have hout : ∀ (x : OuterLeg s t) (z : ℝ), outward x.1.1 * z ∈
        Icc (ρ (V.legFoot x).1 (V.legFoot x).2 / 8) 1 → p = V.outerPoint x z →
        ∃ τ' ν', SameRibbon (EuclideanSpace.single 2 1) (EuclideanSpace.single 1 (-1)) τ' ν' ∧
          ∃ d, IsRadialLeg φ e d (V.footPlaces g φ e top b d) (Icc (ρ φ e)
            (if d = top then b else outward (!top) * l (level !top))) p τ' ν' := by
      intro x z hz hxz
      refine ⟨_, _, .refl _ _, !top, ?_⟩
      rw [footPlaces, if_neg hne, if_neg hne]
      exact (hleg _ _ _).1 ⟨⟨x, z, hz, hxz, rfl, rfl⟩, hzK⟩
    cases hp with
    | outside h1 h2 =>
      obtain ⟨v, hvp, hv, -⟩ := (hup.toCube_mem_footCube_iff V.height_pos hf hb2).1 hzK
      exact (h2 φ h.mem e ⟨v, mem_ball_zero_iff.2 (hv.trans_lt h.snd_lt), hvp⟩).elim
    | @radial ψ hψ d w τ ν hw hwn c hc hc' =>
      obtain ⟨v, hvp, hv, -⟩ := (hup.toCube_mem_footCube_iff V.height_pos hf hb2).1 hzK
      have hr := hρ.mem ψ hψ d
      have hc0 : 0 < c := pos_of_mul_pos_left ((hρ0 ψ hψ d).trans_le hc) (by linarith [hr.1])
      have hcw : ‖c • w‖ = c * ρ' ψ d := by rw [norm_smul, Real.norm_of_nonneg hc0.le, hwn]
      obtain ⟨rfl, rfl, rfl⟩ := V.region.isFeet.injective φ h.mem ψ hψ e d v
        (mem_closedBall_zero_iff.2 (hv.trans hb2)) (c • w)
        (mem_closedBall_zero_iff.2 (by rw [hcw]; nlinarith [hr.1, hr.2])) hvp
      have h1 := h.lt_cone w τ ν (by rwa [hwn]) hw
      obtain ⟨x, hx, hwx, hleg⟩ := h.isRadialZone_snd.exists_legPlace (top := top)
        (by rwa [hwn]) hbz hb0 hw (by linarith [norm_nonneg w])
      refine ⟨_, _, (hleg.sameRibbon hup (by rw [hwn]; exact h.lt_two)).symm, top, x, ?_,
        c * ρ' φ e, ?_, ?_, rfl, rfl⟩
      · rwa [footPlaces, if_pos rfl]
      · rw [if_pos rfl]
        exact ⟨hc, hcw ▸ hv⟩
      · rw [mul_smul, ← hwn, mirror_smul, ← hwx]
    | @floor i hi d z hz hz' =>
      refine hout ⟨(false, i, d), hi⟩ z ?_ rfl
      simp [outward, legFoot]
      constructor <;> linarith
    | @ceiling i hi d z hz hz' =>
      refine hout ⟨(true, i, d), hi⟩ z ?_ rfl
      simp [outward, legFoot]
      constructor <;> linarith
  · have key : ∀ p τ ν, (∃ d, IsRadialLeg φ e d (V.footPlaces g φ e top b d) (Icc (ρ φ e)
        (if d = top then b else outward (!top) * l (level !top))) p τ ν) →
        toCube V.height p ∈ footCube V.height (φ e 0) r₀ k l '' Icc 0 1 ∧
          ∃ τ' ν', SameRibbon τ ν τ' ν' ∧ V.IsShrunkPoint ρ' ρ g p τ' ν' := by
      rintro p τ ν ⟨d, hd⟩
      by_cases hdt : d = top
      · subst hdt
        rw [footPlaces, if_pos rfl, if_pos rfl] at hd
        obtain ⟨x, hx, r, hr, rfl, rfl, rfl⟩ := hd
        have hρ0' : 0 < ρ' φ e := hb0.trans h.snd_lt
        have hr0 : 0 < r := h.pos.trans_le hr.1
        obtain ⟨τ, ν, hfr, hleg⟩ := h.isRadialZone_snd.exists_isFrame hbz hb0 hρz hρ0' hx
        set w := mirror e (ρ' φ e • boxDirection d (1 / 2, x.1)) with hw
        have hwn : ‖w‖ = ρ' φ e := by
          rw [hw, norm_mirror, norm_smul, norm_boxDirection, mul_one, Real.norm_of_nonneg hρ0'.le]
        have hrw : (r / ρ' φ e) • w = mirror e (r • boxDirection d (1 / 2, x.1)) := by
          rw [hw, ← mirror_smul, smul_smul, div_mul_cancel₀ _ hρ0'.ne']
        have hc : 0 < r / ρ' φ e := div_pos hr0 hρ0'
        obtain ⟨⟨h1, h2, -⟩, -⟩ := h.isRadialZone_snd w τ ν (by rwa [hwn]) hfr
        have h3 := h.lt_cone w τ ν (by rwa [hwn]) hfr
        rw [← hrw]
        refine ⟨h.toCube_mem_footCube hup hf ?_ ?_ ?_ ?_, _, _,
          hleg.sameRibbon hup (by rw [hwn]; exact h.lt_two), .radial h.mem hfr hwn ?_ ?_⟩
        · rw [PiLp.smul_apply, h1, smul_zero]
        · rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul]
          exact mul_lt_mul_of_pos_left h2 (abs_pos.2 hc.ne')
        · rw [PiLp.smul_apply, smul_eq_mul, mul_left_comm]
          exact mul_pos hc (by linarith [norm_nonneg w])
        · rwa [hrw, norm_mirror, norm_smul, norm_boxDirection, mul_one, Real.norm_of_nonneg hr0.le]
        · rw [div_mul_cancel₀ _ hρ0'.ne']
          exact hr.1
        · exact (div_le_one hρ0').2 (hr.2.trans h.snd_lt.le)
      · obtain rfl : d = !top := Bool.eq_not_of_ne hdt
        rw [footPlaces, if_neg hne, if_neg hne] at hd
        obtain ⟨⟨x, z, hz, rfl, rfl, rfl⟩, h1⟩ := (hleg p τ ν).2 hd
        exact ⟨h1, _, _, .refl _ _, isShrunkPoint_outerPoint x hz⟩
    refine ⟨mem_frameFigure_of_sameRibbon hz fun p τ ν hp _ => (key p τ ν hp).2, ?_⟩
    obtain ⟨p, τ, ν, hp, -, -, -, -, -, rfl⟩ := hz
    exact (key p τ ν hp).1

end FurtherNotions.RelativeHandlebody.OneHandlebody

end
