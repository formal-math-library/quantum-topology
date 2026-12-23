/-
Germs of homeomorphisms of the plane that preserve both axes.
-/
import Canon.Lemmas.Jordan.LineGerm

/-!
# Extending a germ that preserves both axes

An injective continuous map of a closed disc about the origin that keeps the signs of the real
and imaginary parts extends to a homeomorphism of the plane with the same property that moves no
point off a given larger disc containing the image.  The extension that keeps the real line
(`Jordan.exists_homeomorph_extend_lineGerm`) sends some crosscut of each half annulus to a piece
of the imaginary axis, and this crosscut is first carried onto the imaginary segment by a
homeomorphism that does not move the points off the half annulus.

## Main results

* `Jordan.exists_homeomorph_extend_crossGerm`: the extension.
-/

open Set Metric Topology
open scoped ComplexConjugate

namespace Jordan

/-- The polar coordinates of the upper half annulus with radii `r` and `R`, on the unit square. -/
private noncomputable def polar (r R : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (((Real.log r + w.re * (Real.log R - Real.log r) : ℝ) : ℂ) +
    ((Real.pi * w.im : ℝ) : ℂ) * Complex.I)

private theorem norm_polar (r R : ℝ) (w : ℂ) :
    ‖polar r R w‖ = Real.exp (Real.log r + w.re * (Real.log R - Real.log r)) := by
  rw [polar, Complex.norm_exp]
  simp

private theorem polar_im (r R : ℝ) (w : ℂ) :
    (polar r R w).im = ‖polar r R w‖ * Real.sin (Real.pi * w.im) := by
  rw [norm_polar, polar, Complex.exp_im]
  simp

/-- The upper half annulus is cut from `r * I` to `R * I` by every arc inside it. -/
private theorem exists_cut_halfAnnulus {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ J J₁ J₂ : Set ℂ, (∀ z ∈ inside J, r < ‖z‖ ∧ ‖z‖ < R ∧ 0 < z.im) ∧
      ∀ L : Set ℂ, IsArc L ((r : ℂ) * Complex.I) ((R : ℂ) * Complex.I) →
        (∀ z ∈ L, z ≠ (r : ℂ) * Complex.I → z ≠ (R : ℂ) * Complex.I →
          r < ‖z‖ ∧ ‖z‖ < R ∧ 0 < z.im) →
        IsCut J J₁ J₂ L ((r : ℂ) * Complex.I) ((R : ℂ) * Complex.I) := by
  have hd : 0 < Real.log R - Real.log r := sub_pos.2 (Real.log_lt_log hr hrR)
  have hJ₀ := isJordanCurve_frontier_unitSquare
  have hin₀ := inside_frontier_unitSquare
  have hcell : cell (frontier unitSquare) = unitSquare := inside_union_frontier_unitSquare
  have hi : InjOn (polar r R) unitSquare := fun a ha b hb h => by
    simp only [unitSquare, mem_ofPred_eq] at ha hb
    have h' := congrArg (fun z : ℂ => ‖z‖) h
    simp only [norm_polar, Real.exp_eq_exp, add_right_inj, mul_eq_mul_right_iff, hd.ne',
      or_false] at h'
    have harg : ∀ w : ℂ, 0 ≤ w.im → w.im ≤ 1 → (polar r R w).arg = Real.pi * w.im := by
      intro w h0 h1
      rw [polar, Complex.arg_exp]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
      exact (toIocMod_eq_self _).2
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have h'' := congrArg Complex.arg h
    rw [harg a ha.2.2.1 ha.2.2.2, harg b hb.2.2.1 hb.2.2.2] at h''
    exact Complex.ext h' (mul_left_cancel₀ Real.pi_pos.ne' h'')
  have hc : Continuous (polar r R) := by unfold polar; fun_prop
  obtain ⟨hJ, himg⟩ := image_cell_eq hJ₀ hc.continuousOn (by rw [hcell]; exact hi)
  set J := polar r R '' frontier unitSquare with hJdef
  have hmem : ∀ w : ℂ, w ∈ interior unitSquare →
      r < ‖polar r R w‖ ∧ ‖polar r R w‖ < R ∧ 0 < (polar r R w).im := by
    intro w hw
    rw [interior_unitSquare] at hw
    obtain ⟨h1, h2, h3, h4⟩ := hw
    have hn : r < ‖polar r R w‖ := by
      rw [norm_polar]
      exact (Real.log_lt_iff_lt_exp hr).1 (by nlinarith)
    refine ⟨hn, ?_, ?_⟩
    · rw [norm_polar]
      exact (Real.lt_log_iff_exp_lt (hr.trans hrR)).1 (by nlinarith)
    · rw [polar_im]
      exact mul_pos (hr.trans hn)
        (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))
  have hsub : ∀ z ∈ inside J, r < ‖z‖ ∧ ‖z‖ < R ∧ 0 < z.im := by
    intro z hz
    have hz' : z ∈ cell J := Or.inl hz
    rw [← himg, hcell] at hz'
    obtain ⟨w, hw, rfl⟩ := hz'
    refine hmem w ?_
    rw [← hin₀]
    rcases (show w ∈ cell (frontier unitSquare) by rwa [hcell]) with h | h
    · exact h
    · exact absurd (mem_image_of_mem (polar r R) h) (fun h' => inside_subset_compl hz h')
  have hmid : ∀ t : ℝ, t = r ∨ t = R → (t : ℂ) * Complex.I ∈ J := by
    intro t ht
    have ht0 : 0 < t := by rcases ht with rfl | rfl <;> linarith
    refine ⟨⟨(Real.log t - Real.log r) / (Real.log R - Real.log r), 1 / 2⟩, ?_, ?_⟩
    · rw [frontier_unitSquare]
      rcases ht with rfl | rfl <;> simp [hd.ne', unitSquare] <;> norm_num
    · simp only [polar, div_mul_cancel₀ _ hd.ne', add_sub_cancel, Complex.exp_add,
        ← Complex.ofReal_exp, Real.exp_log ht0]
      rw [show ((Real.pi * (1 / 2) : ℝ) : ℂ) = (Real.pi : ℂ) / 2 by push_cast; ring,
        Complex.exp_pi_div_two_mul_I]
  have hne : (r : ℂ) * Complex.I ≠ (R : ℂ) * Complex.I := fun h => hrR.ne <| by
    simpa using congrArg Complex.im h
  obtain ⟨J₁, J₂, h₁, h₂, hun, hint⟩ := hJ.exists_arcs (hmid r (Or.inl rfl)) (hmid R (Or.inr rfl))
    hne
  refine ⟨J, J₁, J₂, hsub, fun L hL hLin => ⟨hJ, h₁, h₂, hun, hint, hL, fun z hz => ?_⟩⟩
  by_cases hp : z = (r : ℂ) * Complex.I
  · exact Or.inr (Or.inl hp)
  by_cases hq : z = (R : ℂ) * Complex.I
  · exact Or.inr (Or.inr hq)
  obtain ⟨h1, h2, h3⟩ := hLin z hz hp hq
  refine Or.inl ?_
  have hz0 : z ≠ 0 := fun h => by simp [h] at h3
  have hw : (⟨(Real.log ‖z‖ - Real.log r) / (Real.log R - Real.log r), z.arg / Real.pi⟩ : ℂ) ∈
      interior unitSquare := by
    have harg0 : 0 < z.arg := by
      refine (Complex.arg_nonneg_iff.2 h3.le).lt_of_ne fun h => h3.ne' ?_
      exact (Complex.arg_eq_zero_iff.1 h.symm).2
    rw [interior_unitSquare]
    refine ⟨div_pos (sub_pos.2 (Real.log_lt_log hr h1)) hd, ?_, div_pos harg0 Real.pi_pos, ?_⟩
    · rw [div_lt_one hd]
      linarith [Real.log_lt_log (hr.trans h1) h2]
    · rw [div_lt_one Real.pi_pos]
      exact Complex.arg_lt_pi_iff.2 (Or.inr h3.ne')
  have hzw : polar r R ⟨(Real.log ‖z‖ - Real.log r) / (Real.log R - Real.log r),
      z.arg / Real.pi⟩ = z := by
    simp only [polar, div_mul_cancel₀ _ hd.ne', mul_div_cancel₀ _ Real.pi_pos.ne',
      add_sub_cancel, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (hr.trans h1)]
    exact Complex.norm_mul_exp_arg_mul_I z
  have hcz : z ∈ cell J := by
    rw [← himg, hcell, ← hzw]
    exact mem_image_of_mem _ (interior_subset hw)
  refine hcz.resolve_right fun ⟨w, hwf, hwz⟩ => ?_
  have := hi (isClosed_unitSquare.frontier_subset hwf) (interior_subset hw) (hwz.trans hzw.symm)
  subst this
  exact hwf.2 hw

/-- A homeomorphism that is the identity far away and keeps a line keeps its two sides. -/
private theorem sign_eq_of_fix {Ψ : ℂ ≃ₜ ℂ} {R : ℝ} (l : ℂ →L[ℝ] ℝ)
    (hΨfix : ∀ z, R ≤ ‖z‖ → Ψ z = z) {p : ℂ} (hp : R ≤ ‖p‖) (hlp : 0 < l p)
    (hl : ∀ z, l (Ψ z) = 0 ↔ l z = 0) (z : ℂ) :
    SignType.sign (l (Ψ z)) = SignType.sign (l z) := by
  have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ z, 0 < σ * l z → 0 < σ * l (Ψ z) := by
    intro σ hσ z hz
    have hpre : IsPreconnected ((fun w => σ * l (Ψ w)) '' {w : ℂ | 0 < (σ • l) w}) :=
      (convex_halfSpace_gt ((σ • l).toLinearMap.isLinear) 0).isPreconnected.image _
        (by fun_prop)
    have hmem : σ • p ∈ {w : ℂ | 0 < (σ • l) w} := by
      rcases hσ with rfl | rfl <;> simpa using hlp
    have hfar : 0 ≤ σ * l (Ψ (σ • p)) := by
      rw [hΨfix _ (by rcases hσ with rfl | rfl <;> simpa using hp), map_smul, smul_eq_mul]
      rcases hσ with rfl | rfl <;> simp [hlp.le]
    by_contra! h
    obtain ⟨w, hw, hw0⟩ := hpre.ordConnected.out ⟨z, by simpa using hz, rfl⟩
      ⟨σ • p, hmem, rfl⟩ ⟨h, hfar⟩
    have hw' : 0 < σ * l w := by simpa using hw
    have hσ0 : σ ≠ 0 := fun e => by simp [e] at hw'
    rw [(hl w).1 ((mul_eq_zero.1 hw0).resolve_left hσ0), mul_zero] at hw'
    exact lt_irrefl _ hw'
  rcases lt_trichotomy (l z) 0 with h | h | h
  · have := key (-1) (Or.inr rfl) z (by linarith)
    rw [sign_neg h, sign_neg (by linarith)]
  · rw [h, (hl z).2 h]
  · have := key 1 (Or.inl rfl) z (by linarith)
    rw [sign_pos h, sign_pos (by linarith)]

/-- If a homeomorphism is the identity off a disc, keeps the real line and keeps the signs of the
real and imaginary parts in a smaller disc, a homeomorphism that moves only the points of the
upper half annulus carries the positive imaginary axis into its preimage of the imaginary
axis. -/
private theorem exists_straighten {Φ : ℂ ≃ₜ ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hR : MapsTo Φ (closedBall 0 r) (ball 0 R)) (hfix : ∀ z, R ≤ ‖z‖ → Φ z = z)
    (hline : ∀ z, (Φ z).im = 0 ↔ z.im = 0)
    (hre : ∀ z ∈ closedBall (0 : ℂ) r, SignType.sign (Φ z).re = SignType.sign z.re)
    (him : ∀ z ∈ closedBall (0 : ℂ) r, SignType.sign (Φ z).im = SignType.sign z.im) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, (‖z‖ ≤ r ∨ R ≤ ‖z‖ ∨ z.im ≤ 0) → g z = z) ∧
      ∀ z : ℂ, z.re = 0 → 0 ≤ z.im → (Φ (g z)).re = 0 := by
  have hR0 : 0 < R := hr.trans hrR
  have hball : ∀ {t : ℝ}, t ∈ Icc 0 r → (t : ℂ) * Complex.I ∈ closedBall (0 : ℂ) r := fun ht => by
    simp [abs_of_nonneg ht.1, ht.2]
  -- the positive imaginary axis goes upwards near the origin
  set f : ℝ → ℝ := fun t => (Φ ((t : ℂ) * Complex.I)).im with hf
  have hfaxis : ∀ t ∈ Icc 0 r, Φ ((t : ℂ) * Complex.I) = (f t : ℂ) * Complex.I := fun t ht => by
    have h := hre _ (hball ht)
    rw [show ((t : ℂ) * Complex.I).re = 0 by simp, sign_zero, sign_eq_zero_iff] at h
    apply Complex.ext <;> simp [hf, h]
  have hf0 : f 0 = 0 := (hline _).2 (by simp)
  have hfpos : 0 < f r := by
    have h := him _ (hball (right_mem_Icc.2 hr.le))
    rw [show ((r : ℂ) * Complex.I).im = r by simp, sign_pos hr] at h
    exact sign_eq_one_iff.1 h
  have hfR : f r < R := by
    have h := hR (hball (right_mem_Icc.2 hr.le))
    rw [mem_ball_zero_iff] at h
    exact (le_abs_self _).trans_lt ((Complex.abs_im_le_norm _).trans_lt h)
  have hfc : Continuous f := by fun_prop
  have hfm : StrictMonoOn f (Icc 0 r) := hfc.continuousOn.strictMonoOn_of_injOn_Icc hr.le
    (by rw [hf0]; exact hfpos.le) fun a ha b hb h => by
      have := Φ.injective (((hfaxis a ha).trans (by rw [h])).trans (hfaxis b hb).symm)
      simpa using congrArg Complex.im this
  have hs : ∀ {t : ℝ}, t ∈ Icc (f r) R →
      0 < (Φ.symm ((t : ℂ) * Complex.I)).im ∧ ‖Φ.symm ((t : ℂ) * Complex.I)‖ ≤ R := by
    intro t ht
    have hΦ := Φ.apply_symm_apply ((t : ℂ) * Complex.I)
    have ht0 : 0 < t := hfpos.trans_le ht.1
    generalize Φ.symm ((t : ℂ) * Complex.I) = u at hΦ
    refine ⟨?_, ?_⟩
    · have h := sign_eq_of_fix Complex.imCLM hfix (p := (R : ℂ) * Complex.I)
        (by simp [abs_of_pos hR0]) (by simpa using hR0) hline u
      rw [Complex.imCLM_apply, Complex.imCLM_apply, hΦ,
        show ((t : ℂ) * Complex.I).im = t by simp, sign_pos ht0] at h
      exact sign_eq_one_iff.1 h.symm
    · by_contra! h
      rw [hfix u h.le] at hΦ
      rw [hΦ] at h
      simp [abs_of_pos ht0] at h
      linarith [ht.2]
  obtain ⟨J, J₁, J₂, hin, hcut⟩ := exists_cut_halfAnnulus hr hrR
  have hL : IsArc ((fun t : ℝ => (t : ℂ) * Complex.I) '' Icc r R) ((r : ℂ) * Complex.I)
      ((R : ℂ) * Complex.I) :=
    IsArc.of_Icc hrR (by fun_prop) fun a _ b _ h => by simpa using congrArg Complex.im h
  have hL' : IsArc ((fun t : ℝ => Φ.symm ((t : ℂ) * Complex.I)) '' Icc (f r) R)
      ((r : ℂ) * Complex.I) ((R : ℂ) * Complex.I) := by
    have h := IsArc.of_Icc (γ := fun t : ℝ => Φ.symm ((t : ℂ) * Complex.I)) hfR (by fun_prop)
      fun a _ b _ h => by simpa using congrArg Complex.im (Φ.symm.injective h)
    rwa [← hfaxis r (right_mem_Icc.2 hr.le), Φ.symm_apply_apply,
      Φ.symm_apply_eq.2 (hfix _ (by simp [abs_of_pos hR0])).symm] at h
  have h₁ := hcut _ hL fun z hz hp hq => by
    obtain ⟨t, ht, rfl⟩ := hz
    have h1 : r < t := ht.1.lt_of_ne fun e => hp (by rw [e])
    have h2 : t < R := ht.2.lt_of_ne fun e => hq (by rw [e])
    simp [abs_of_pos (hr.trans h1), h1, h2, hr.trans h1]
  have h₂ := hcut _ hL' fun z hz hp hq => by
    obtain ⟨t, ht, rfl⟩ := hz
    dsimp only at hp hq ⊢
    refine ⟨?_, (hs ht).2.lt_of_ne fun e => ?_, (hs ht).1⟩
    · by_contra! h
      have hmem : Φ.symm ((t : ℂ) * Complex.I) ∈ closedBall (0 : ℂ) r := by simpa using h
      have h' := hre _ hmem
      rw [Φ.apply_symm_apply, show ((t : ℂ) * Complex.I).re = 0 by simp, sign_zero] at h'
      have hu0 := sign_eq_zero_iff.1 h'.symm
      have hu : Φ.symm ((t : ℂ) * Complex.I) =
          ((Φ.symm ((t : ℂ) * Complex.I)).im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hu0]
      have hu' : (Φ.symm ((t : ℂ) * Complex.I)).im ∈ Icc 0 r :=
        ⟨(hs ht).1.le, (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans h)⟩
      have hft : f (Φ.symm ((t : ℂ) * Complex.I)).im = t := by
        simp only [hf, ← hu, Φ.apply_symm_apply]
        simp
      have hle : f (Φ.symm ((t : ℂ) * Complex.I)).im ≤ f r :=
        hfm.monotoneOn hu' (right_mem_Icc.2 hr.le) hu'.2
      rw [hft] at hle
      exact hp <| by rw [le_antisymm hle ht.1, ← hfaxis r (right_mem_Icc.2 hr.le),
        Φ.symm_apply_apply]
    · have hu := Φ.apply_symm_apply ((t : ℂ) * Complex.I)
      rw [hfix _ e.ge] at hu
      rw [hu] at e
      simp [abs_of_pos (hfpos.trans_le ht.1)] at e
      exact hq (by rw [hu, e])
  obtain ⟨g, hg, hgL⟩ := h₁.exists_homeomorph_fix h₂
  have hg' : ∀ z, (‖z‖ ≤ r ∨ R ≤ ‖z‖ ∨ z.im ≤ 0) → g z = z := fun z hz => hg z fun hzi => by
    obtain ⟨h1, h2, h3⟩ := hin z hzi
    rcases hz with h | h | h <;> linarith
  refine ⟨g, hg', fun z hz hz' => ?_⟩
  have hzI : z = (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hz]
  rcases le_or_gt z.im r with h | h
  · have hzb : z ∈ closedBall (0 : ℂ) r := hzI ▸ hball ⟨hz', h⟩
    rw [hg' z (Or.inl (by simpa using hzb))]
    have h' := hre z hzb
    rwa [hz, sign_zero, sign_eq_zero_iff] at h'
  rcases le_or_gt R z.im with h' | h'
  · have hn : R ≤ ‖z‖ := h'.trans ((le_abs_self _).trans (Complex.abs_im_le_norm z))
    rw [hg' z (Or.inr (Or.inl hn)), hfix z hn, hz]
  · have hzL : g z ∈ (fun t : ℝ => Φ.symm ((t : ℂ) * Complex.I)) '' Icc (f r) R :=
      hgL ▸ mem_image_of_mem g ⟨z.im, ⟨h.le, h'.le⟩, hzI.symm⟩
    obtain ⟨t, -, ht⟩ := hzL
    rw [← ht]
    simp

/-- **A germ that preserves both axes extends.**  An injective continuous map of a closed disc
about the origin that keeps the signs of the real and imaginary parts is the restriction of a
homeomorphism of the plane that keeps them everywhere and fixes every point off a larger disc
containing the image. -/
theorem exists_homeomorph_extend_crossGerm {G : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hG : ContinuousOn G (closedBall 0 r)) (hi : InjOn G (closedBall 0 r))
    (hre : ∀ z ∈ closedBall (0 : ℂ) r, SignType.sign (G z).re = SignType.sign z.re)
    (him : ∀ z ∈ closedBall (0 : ℂ) r, SignType.sign (G z).im = SignType.sign z.im)
    (hR : MapsTo G (closedBall 0 r) (ball 0 R)) :
    ∃ Φ : ℂ ≃ₜ ℂ, EqOn Φ G (closedBall 0 r) ∧ (∀ z, R ≤ ‖z‖ → Φ z = z) ∧
      (∀ z, SignType.sign (Φ z).re = SignType.sign z.re) ∧
      ∀ z, SignType.sign (Φ z).im = SignType.sign z.im := by
  have hR0 : 0 < R := hr.trans hrR
  obtain ⟨Φ, hΦG, hΦfix, hΦline⟩ := exists_homeomorph_extend_lineGerm hr hrR hG hi
    (fun z hz h => sign_eq_one_iff.1 ((him z hz).trans (sign_pos h)))
    (fun z hz h => sign_eq_neg_one_iff.1 ((him z hz).trans (sign_neg h)))
    (fun z hz h => sign_eq_zero_iff.1 ((him z hz).trans (by rw [h, sign_zero]))) hR
    (by
      have h₁ : (G ((-r : ℝ) : ℂ)).re < 0 := sign_eq_neg_one_iff.1 <|
        (hre _ (by simp [abs_of_pos hr])).trans (sign_neg (by simpa))
      have h₂ : 0 < (G ((r : ℝ) : ℂ)).re := sign_eq_one_iff.1 <|
        (hre _ (by simp [abs_of_pos hr])).trans (sign_pos (by simpa))
      linarith)
  have hreΦ : ∀ z ∈ closedBall (0 : ℂ) r, SignType.sign (Φ z).re = SignType.sign z.re :=
    fun z hz => by rw [hΦG hz]; exact hre z hz
  have himΦ : ∀ z ∈ closedBall (0 : ℂ) r, SignType.sign (Φ z).im = SignType.sign z.im :=
    fun z hz => by rw [hΦG hz]; exact him z hz
  obtain ⟨g, hgfix, hgax⟩ := exists_straighten hr hrR (hR.congr hΦG.symm) hΦfix hΦline hreΦ himΦ
  -- the lower half, by conjugation
  let c : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph
  obtain ⟨g', hg'fix, hg'ax⟩ := exists_straighten (Φ := (c.trans Φ).trans c) hr hrR
    (fun z hz => by
      have h := hR (show conj z ∈ closedBall (0 : ℂ) r by simpa using hz)
      rw [← hΦG (show conj z ∈ closedBall (0 : ℂ) r by simpa using hz)] at h
      simpa [c] using h)
    (fun z hz => by simp [c, hΦfix (conj z) (by simpa using hz)])
    (fun z => by simp [c, hΦline (conj z)])
    (fun z hz => by simpa [c] using hreΦ (conj z) (by simpa using hz))
    (fun z hz => by
      have h := himΦ (conj z) (by simpa using hz)
      simpa [c, Left.sign_neg] using congrArg Neg.neg h)
  let Ψ : ℂ ≃ₜ ℂ := (g.trans ((c.trans g').trans c)).trans Φ
  have hΨ : ∀ z, Ψ z = Φ (conj (g' (conj (g z)))) := fun z => rfl
  -- each correction fixes the other side
  have hlow : ∀ z : ℂ, z.im ≤ 0 → Ψ z = Φ (conj (g' (conj z))) := fun z hz => by
    rw [hΨ, hgfix z (Or.inr (Or.inr hz))]
  have hupp : ∀ z : ℂ, 0 ≤ z.im → Ψ z = Φ (g z) := fun z hz => by
    have h : 0 ≤ (g z).im := by
      by_contra! h
      have h' := g.injective (hgfix _ (Or.inr (Or.inr h.le)))
      rw [h'] at h
      linarith
    rw [hΨ, hg'fix _ (Or.inr (Or.inr (by simpa using h))), Complex.conj_conj]
  have hΨG : EqOn Ψ G (closedBall 0 r) := fun z hz => by
    have hn : ‖z‖ ≤ r := by simpa using hz
    rw [hΨ, hgfix z (Or.inl hn), hg'fix _ (Or.inl (by simpa using hn)), Complex.conj_conj,
      hΦG hz]
  have hΨfix : ∀ z, R ≤ ‖z‖ → Ψ z = z := fun z hz => by
    rw [hΨ, hgfix z (Or.inr (Or.inl hz)), hg'fix _ (Or.inr (Or.inl (by simpa using hz))),
      Complex.conj_conj, hΦfix z hz]
  have hΨim : ∀ z, (Ψ z).im = 0 ↔ z.im = 0 := by
    intro z
    have hreal : ∀ x : ℂ, x.im = 0 → Ψ x = Φ x := fun x hx => by
      rw [hupp x hx.ge, hgfix x (Or.inr (Or.inr hx.le))]
    refine ⟨fun h => ?_, fun h => by rw [hreal z h, hΦline]; exact h⟩
    -- a real image comes from a real point
    have hw : (Φ.symm (Ψ z)).im = 0 := by
      rw [← hΦline, Φ.apply_symm_apply]
      exact h
    have := hreal _ hw
    rw [Φ.apply_symm_apply] at this
    rwa [Ψ.injective this] at hw
  have haxis : ∀ z : ℂ, z.re = 0 → (Ψ z).re = 0 := by
    intro z hz
    rcases le_total 0 z.im with h | h
    · rw [hupp z h]
      exact hgax z hz h
    · rw [hlow z h]
      simpa [c] using hg'ax (conj z) (by simpa using hz) (by simpa using h)
  have hΨre : ∀ z, (Ψ z).re = 0 ↔ z.re = 0 := by
    refine fun z => ⟨fun h => ?_, haxis z⟩
    -- the imaginary axis is mapped onto itself
    have hc : Continuous fun y : ℝ => (Ψ ((y : ℂ) * Complex.I)).im := by fun_prop
    set M := max R |(Ψ z).im|
    have hM : ∀ y : ℝ, R ≤ |y| → (Ψ ((y : ℂ) * Complex.I)).im = y := fun y hy => by
      rw [hΨfix _ (by simpa using hy)]
      simp
    have hM0 : 0 < M := lt_max_of_lt_left hR0
    have hMR : R ≤ |M| := (le_max_left _ _).trans (le_abs_self _)
    obtain ⟨y, -, hy⟩ := intermediate_value_Icc (show -M ≤ M by linarith) hc.continuousOn
      (show (Ψ z).im ∈ Icc (Ψ (((-M : ℝ) : ℂ) * Complex.I)).im (Ψ ((M : ℂ) * Complex.I)).im by
        rw [hM M hMR, hM (-M) (by rwa [abs_neg])]
        exact abs_le.1 (le_max_right _ _))
    have : Ψ ((y : ℂ) * Complex.I) = Ψ z :=
      Complex.ext (by rw [haxis _ (by simp), h]) hy
    rw [← Ψ.injective this]
    simp
  exact ⟨Ψ, hΨG, hΨfix,
    sign_eq_of_fix Complex.reCLM hΨfix (p := (R : ℂ)) (by simp [abs_of_pos hR0])
      (by simpa using hR0) hΨre,
    sign_eq_of_fix Complex.imCLM hΨfix (p := (R : ℂ) * Complex.I) (by simp [abs_of_pos hR0])
      (by simpa using hR0) hΨim⟩

end Jordan
