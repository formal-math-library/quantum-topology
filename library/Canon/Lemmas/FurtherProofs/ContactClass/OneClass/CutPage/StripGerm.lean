/-
The strips of a surface next to the bands of a disc with bands.
-/
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Lemmas.FurtherProofs.ContactClass.BandedCut
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.CutPage.GapAngles
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.CutPage.GapStrip
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.CutPage.GluedDiffeomorph
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.CutPage.StripFrame

/-!
# A frame of circles and strips as the edge and the bands of a disc with bands

The circles and the strips of a frame have a neighbourhood that is diffeomorphic to a neighbourhood
of the edge and the bands of the disc with bands whose ends follow each other like the ends of the
strips.

## Main results

* `FurtherProofs.ContactClass.exists_corner`: the gaps meet the bands at their corners.
* `FurtherProofs.ContactClass.IsStripFrame.exists_germ`: the diffeomorphism of neighbourhoods.
-/

open Set Function Filter Complex FarFloer.Contact.BandedDisc ContactClass
open scoped Topology ContDiff Manifold

noncomputable section

namespace FurtherProofs.ContactClass

variable {d : ℕ}

/-- The rectangle across a band seen from one of its ends. -/
theorem stripCoord_stripTurn (b : Bool) (w : ℂ) :
    stripCoord d ((stripTurn b w).re, (stripTurn b w).im) =
      sideSign b * stripCoord d (w.re, w.im) := by
  cases b
  · refine Complex.ext ?_ ?_
    · simp [stripTurn, sideSign, stripCoord, halfWidth, neg_div]
      ring
    · simp [stripTurn, sideSign, stripCoord, neg_div]
  · simp [stripTurn, sideSign]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  {e : Fin d × Bool → Fin (2 * d)}

/-- **A gap meets the closed strips only at its two corners.** -/
theorem exists_corner (B : BandedPlane e Y) (hd : 0 < d) {ζ : ℂ}
    (h5 : normSq ζ < 5) (h0 : profile d ζ = 0) {j : ℕ} (hj : j < 2 * d) {x : ℝ}
    (hx : x ∈ Icc (Real.pi * j / d + halfWidth d (3 / 16))
      (Real.pi * (j + 1) / d - halfWidth d (3 / 16)))
    (hζ : ζ = ‖ζ‖ * exp (x * I)) {i : Fin d} {w : ℂ}
    (hw : w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-(3 / 4) : ℝ) (3 / 4))
    (he : B.disc ζ = B.strip i (stripCoord d (w.re, w.im))) :
    ∃ b, (e (i, b) : ℕ) = j ∧ w = stripTurn b ⟨1, 3 / 4⟩ ∧
        x = Real.pi * j / d + halfWidth d (3 / 16) ∨
      (e (i, b) : ℕ) = (j + 1) % (2 * d) ∧ w = stripTurn b ⟨0, 3 / 4⟩ ∧
        x = Real.pi * (j + 1) / d - halfWidth d (3 / 16) := by
  obtain ⟨h, hh⟩ : ∃ h, h = halfWidth d (3 / 16) := ⟨_, rfl⟩
  have hpos : 0 < h := hh ▸ halfWidth_pos hd _
  have hb := (stripCoord_mem hd (p := (w.re, w.im)) hw.1
    (by rw [abs_lt]; constructor <;> linarith [hw.2.1, hw.2.2])).1
  obtain ⟨hz, hg⟩ := (B.disc_eq_strip_iff ζ h5 i _ hb).1 he
  obtain ⟨b, w', hw', hw'2, hi, hE⟩ : ∃ (b : Bool) (w' : ℂ), w = stripTurn b w' ∧
      w' ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-(3 / 4) : ℝ) (3 / 4) ∧ 0 < w'.im ∧
      endMap d (e (i, b)) (stripCoord d (w'.re, w'.im)) = ζ := by
    rw [stripCoord_im] at hz
    rw [gluePoint, stripCoord_im] at hg
    split_ifs at hg with h1
    · exact ⟨true, w, rfl, hw, by linarith, hg⟩
    · refine ⟨false, stripTurn false w, (stripTurn_stripTurn _ _).symm, stripTurn_mem hw, ?_, ?_⟩
      · have h2 : w.im / 4 < 0 := lt_of_le_of_ne (not_lt.1 h1) hz
        simp only [stripTurn, Bool.false_eq_true, if_false, sub_im, one_im]
        linarith
      · rw [stripCoord_stripTurn]
        simpa [sideSign] using hg
  obtain ⟨z, hz'⟩ : ∃ z, z = stripCoord d (w'.re, w'.im) := ⟨_, rfl⟩
  have him : z.im = w'.im / 4 := by rw [hz', stripCoord_im]
  have hre : z.re = (2 * w'.re - 1) * halfWidth d z.im := by rw [him, hz']; rfl
  have hzb : z ∈ band d := hz' ▸ (stripCoord_mem hd (p := (w'.re, w'.im)) hw'2.1
    (by rw [abs_lt]; constructor <;> linarith [hw'2.2.1, hw'2.2.2])).1
  rw [← hz'] at hE
  have hlt : z.im < 1 := (abs_lt.1 hzb.2).2
  have h16 : z.im ≤ 3 / 16 := by rw [him]; linarith [hw'2.2.2]
  have hw0 : |z.re| = halfWidth d z.im := by
    rw [← bandProfile_eq_zero_iff hd hzb.1.le hzb.2, ← profile_endMap hd hlt.le, hE, h0]
  have hle : halfWidth d z.im ≤ h ∧ (halfWidth d z.im = h → z.im = 3 / 16) := by
    rcases h16.lt_or_eq with h1 | h1
    · have := halfWidth_lt_halfWidth hd (by linarith) h1 (by norm_num)
      rw [← hh] at this
      exact ⟨this.le, fun h2 => absurd h2 this.ne⟩
    · exact ⟨by rw [h1, hh], fun _ => h1⟩
  have hang : exp ((x : ℂ) * I) = exp (((Real.pi * (e (i, b) : ℕ) / d + z.re : ℝ) : ℂ) * I) := by
    have h1 : ζ = ‖ζ‖ * exp (((Real.pi * (e (i, b) : ℕ) / d + z.re : ℝ) : ℂ) * I) := by
      have h2 : ‖ζ‖ = Real.exp (Real.log (5 - z.im) / 2) := by
        rw [← hE, endMap, norm_exp]
        simp
      rw [h2]
      conv_lhs => rw [← hE, endMap, exp_add, ← ofReal_exp]
    exact mul_left_cancel₀ (ofReal_ne_zero.2 (norm_ne_zero_iff.2
      (ne_zero_of_profile_eq_zero h5 h0))) (hζ.symm.trans h1)
  refine ⟨b, ?_⟩
  rw [← hh] at hx ⊢
  have hwid := halfWidth_pos hd z.im
  rcases eq_or_of_exp_gap hd hpos hj (e (i, b)).2 hx (hw0.trans_le hle.1) hang with
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have h4 : halfWidth d z.im = h := by rw [← hw0, h2, abs_of_pos hpos]
    have h5 := hle.2 h4
    refine Or.inl ⟨h1, ?_, h3⟩
    rw [hw']
    congr 1
    refine Complex.ext ?_ (show w'.im = 3 / 4 by linarith)
    rw [hre, h4] at h2
    have := mul_right_cancel₀ hpos.ne' (h2.trans (one_mul h).symm)
    show w'.re = 1
    linarith
  · have h4 : halfWidth d z.im = h := by rw [← hw0, h2, abs_neg, abs_of_pos hpos]
    have h5 := hle.2 h4
    refine Or.inr ⟨h1, ?_, h3⟩
    rw [hw']
    congr 1
    refine Complex.ext ?_ (show w'.im = 3 / 4 by linarith)
    rw [hre, h4] at h2
    have := mul_right_cancel₀ hpos.ne' (h2.trans (neg_one_mul h).symm)
    show w'.re = 0
    linarith

/-- The rectangle across a band is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_stripCoord (hd : 0 < d) {w : ℂ} (hw : |w.im| < 4) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w : ℂ => stripCoord d (w.re, w.im)) w := by
  have h1 : ∀ᶠ y : ℂ in 𝓝 w, ContDiffAt ℝ ∞ (fun w : ℂ => stripCoord d (w.re, w.im)) y := by
    filter_upwards [(isOpen_lt continuous_im.abs continuous_const).mem_nhds hw] with y hy
    exact (contDiffAt_stripCoord d (p := (y.re, y.im)) hy).comp y
      (reCLM.contDiff.prodMk imCLM.contDiff).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => equivRealProdCLM.symm (stripInv d z))
      (stripCoord d (w.re, w.im)) :=
    equivRealProdCLM.symm.contDiff.contDiffAt.comp _ (contDiffAt_stripInv hd (by
      rw [stripCoord_im, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
      exact (div_lt_iff₀ zero_lt_four).2 (hw.trans_le (by norm_num))))
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (h1.mono fun y hy => hy.contMDiffAt)
    (Manifold.bijective_mfderiv_of_leftInverse (g := fun z => equivRealProdCLM.symm (stripInv d z))
      (h1.self_of_nhds.contMDiffAt.mdifferentiableAt (by simp))
      (h2.contMDiffAt.mdifferentiableAt (by simp)) (Eventually.of_forall fun y => ?_) rfl)
  simp only [stripInv_stripCoord hd]
  exact equivRealProdCLM.symm_apply_apply y

/-- Near the edges of an end the disc is the band. -/
theorem eventually_disc_eq (B : BandedPlane e Y) (p : Fin d × Bool) {a : ℂ} {w : ℂ → ℂ}
    (hw : ContinuousAt w a) (h1 : (w a).re ∈ Icc (0 : ℝ) 1) (h2 : (w a).im = 3 / 4) :
    ∀ᶠ x in 𝓝 a, B.disc (endMap d (e p) (stripCoord d ((w x).re, (w x).im))) =
      B.strip p.1 (stripCoord d ((stripTurn p.2 (w x)).re, (stripTurn p.2 (w x)).im)) := by
  have hd : 0 < d := Fin.pos p.1
  have h3 : ContinuousAt (fun x => stripCoord d ((w x).re, (w x).im)) a :=
    ContinuousAt.comp (g := fun w : ℂ => stripCoord d (w.re, w.im))
      (isLocalDiffeomorphAt_stripCoord hd (by rw [h2, abs_of_pos] <;> norm_num)
        ).contMDiffAt.continuousAt hw
  have h4 : stripCoord d ((w a).re, (w a).im) ∈ band d ∩ {z | 0 < z.im} := by
    refine ⟨(stripCoord_mem hd (p := ((w a).re, (w a).im)) h1 ?_).1, ?_⟩
    · rw [h2, abs_of_pos] <;> norm_num
    · show 0 < (w a).im / 4
      rw [h2]
      norm_num
  filter_upwards [h3 (((isOpen_band d).inter (isOpen_lt continuous_const continuous_im)).mem_nhds
    h4)] with x hx
  rw [B.disc_endMap p hx.1 hx.2, stripCoord_stripTurn]

section Germ

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {κ : Type*} {C : κ → ℂ → X} {S : Fin d → ℂ → X}
  {J : Fin d × Bool → κ} {m c k : Fin d × Bool → ℝ} {ν : Equiv.Perm (Fin d × Bool)}
  {r : Fin d × Bool → ℤ}

/-- A point with continuous coordinates is continuous. -/
theorem continuous_mk {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => (⟨f x, g x⟩ : ℂ) :=
  equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

/-- The straight end of a strip, as a change of parameters of the collar. -/
theorem IsStripFrame.eventually_collar_eq (h : IsStripFrame C S J m c k) (p : Fin d × Bool) {m' : ℝ}
    {l : ℤ} (hm : m' = m p + l * (2 * Real.pi)) {j : κ} (hj : J p = j) {a : ℂ} (ha : a.im = 0)
    (hu : |(a.re - m') / c p| < 1) :
    ∀ᶠ x in 𝓝 a, C j x = S p.1 (stripTurn p.2 ⟨1 - x.im / k p, (x.re - m') / c p⟩) := by
  have h1 : Tendsto (fun x : ℂ => 1 - x.im / k p) (𝓝 a) (𝓝 1) := by
    have : Continuous fun x : ℂ => 1 - x.im / k p := by fun_prop
    exact this.tendsto' a 1 (by rw [ha, zero_div, sub_zero])
  have h2 : ∀ᶠ x : ℂ in 𝓝 a, |(x.re - m') / c p| < 1 := by
    have : Continuous fun x : ℂ => |(x.re - m') / c p| := by fun_prop
    exact this.continuousAt.eventually_lt continuousAt_const hu
  filter_upwards [h1.eventually (h.strip_eq p), h2] with x h3 h4
  rw [h3 _ (abs_le.1 h4.le)]
  refine h.collar_eq_iff.2 ⟨hj.symm, l, Complex.ext ?_ ?_⟩
  · have := (h.width_pos p).ne'
    simp only [add_re, ofReal_re]
    field_simp
    rw [hm]
    ring
  · have := (h.slope_pos p).ne'
    simp only [add_im, ofReal_im]
    field_simp
    ring

/-- **A gap fits to the strips.** -/
theorem IsStripFrame.fits (h : IsStripFrame C S J m c k) (hν : IsNext J m c ν r) (he : Injective e)
    (heν : ∀ p, (e ((ν p).1, !(ν p).2) : ℕ) = (e p + 1) % (2 * d)) (B : BandedPlane e Y)
    (p : Fin d × Bool) {G : ℂ → ℂ} {θ : ℝ → ℝ} (hθ : StrictMono θ)
    (hθ0 : θ (m p + 3 / 4 * c p) = Real.pi * (e p : ℕ) / d + halfWidth d (3 / 16))
    (hθ1 : θ (gapStop m c ν r p) = Real.pi * ((e p : ℕ) + 1) / d - halfWidth d (3 / 16))
    (hG : ∀ t ∈ Icc (m p + 3 / 4 * c p) (gapStop m c ν r p),
      normSq (G t) < 5 ∧ profile d (G t) = 0 ∧ G t = ‖G t‖ * exp (θ t * I))
    (hG0 : ∀ᶠ w in 𝓝 ((m p + 3 / 4 * c p : ℝ) : ℂ),
      G w = endMap d (e p) (stripCoord d (1 - w.im / k p, (w.re - m p) / c p)))
    (hG1 : ∀ᶠ w in 𝓝 ((gapStop m c ν r p : ℝ) : ℂ), G w = endMap d (e ((ν p).1, !(ν p).2))
      (stripCoord d (w.im / k (ν p), (m (ν p) + r p * (2 * Real.pi) - w.re) / c (ν p))))
    {s : ℝ} (hs : s ∈ Icc (m p + 3 / 4 * c p) (gapStop m c ν r p)) {i : Fin d} {w : ℂ}
    (hw : w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-(3 / 4) : ℝ) (3 / 4)) :
    Fits (C (J p)) (fun w => B.disc (G w)) (S i) (fun w => B.strip i (stripCoord d (w.re, w.im)))
      (s : ℂ) w := by
  have hd : 0 < d := Fin.pos p.1
  by_cases hA : ∃ b, (i, b) = p ∧ s = m p + 3 / 4 * c p ∧ w = stripTurn b ⟨1, 3 / 4⟩
  · obtain ⟨b, rfl, rfl, rfl⟩ := hA
    have hc := (h.width_pos (i, b)).ne'
    have h1 : (m (i, b) + 3 / 4 * c (i, b) - m (i, b)) / c (i, b) = 3 / 4 := by
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hc]
    have h2 : Continuous fun x : ℂ =>
        (⟨1 - x.im / k (i, b), (x.re - m (i, b)) / c (i, b)⟩ : ℂ) :=
      continuous_mk (by fun_prop) (by fun_prop)
    refine Or.inr ⟨fun x => stripTurn b ⟨1 - x.im / k (i, b), (x.re - m (i, b)) / c (i, b)⟩,
      ((continuous_stripTurn b).comp h2).continuousAt, ?_, ?_⟩
    · beta_reduce
      rw [ofReal_im, ofReal_re, h1, zero_div, sub_zero]
    · filter_upwards [h.eventually_collar_eq (i, b) (m' := m (i, b)) (l := 0) (by simp) rfl
        (ofReal_im _) (by rw [ofReal_re, h1, abs_of_pos] <;> norm_num), hG0,
        eventually_disc_eq B (i, b) (w := fun x : ℂ =>
          (⟨1 - x.im / k (i, b), (x.re - m (i, b)) / c (i, b)⟩ : ℂ)) h2.continuousAt
          (by rw [ofReal_im, zero_div, sub_zero]; exact ⟨zero_le_one, le_rfl⟩)
          (by rw [ofReal_re, h1])] with x h3 h4 h5
      exact ⟨h3, by rw [h4]; exact h5⟩
  by_cases hB : ∃ b, (i, b) = ν p ∧ s = gapStop m c ν r p ∧ w = stripTurn b ⟨1, -(3 / 4)⟩
  · obtain ⟨b, hb, rfl, rfl⟩ := hB
    obtain ⟨m', hm'⟩ : ∃ m', m' = m (ν p) + r p * (2 * Real.pi) := ⟨_, rfl⟩
    have hc := (h.width_pos (ν p)).ne'
    have h1 : (gapStop m c ν r p - m') / c (ν p) = -(3 / 4) := by
      rw [gapStop, ← hm', sub_sub_cancel_left, neg_div, mul_div_cancel_right₀ _ hc]
    have h2 : Continuous fun x : ℂ => (⟨1 - x.im / k (ν p), (x.re - m') / c (ν p)⟩ : ℂ) :=
      continuous_mk (by fun_prop) (by fun_prop)
    have h3 : Continuous fun x : ℂ => (⟨x.im / k (ν p), (m' - x.re) / c (ν p)⟩ : ℂ) :=
      continuous_mk (by fun_prop) (by fun_prop)
    have h4 := h.eventually_collar_eq (ν p) hm' (hν.circle_eq p)
      (ofReal_im (gapStop m c ν r p)) (by rw [ofReal_re, h1, abs_neg, abs_of_pos] <;> norm_num)
    have h5 := eventually_disc_eq B ((ν p).1, !(ν p).2) (a := (gapStop m c ν r p : ℂ))
      (w := fun x : ℂ => (⟨x.im / k (ν p), (m' - x.re) / c (ν p)⟩ : ℂ)) h3.continuousAt
      (by rw [ofReal_im, zero_div]; exact ⟨le_rfl, zero_le_one⟩)
      (by rw [ofReal_re, ← neg_sub, neg_div, h1, neg_neg])
    rw [← hm'] at hG1
    rw [← hb] at hG1 h1 h2 h4 h5
    refine Or.inr ⟨fun x => stripTurn b ⟨1 - x.im / k (i, b), (x.re - m') / c (i, b)⟩,
      ((continuous_stripTurn b).comp h2).continuousAt, ?_, ?_⟩
    · beta_reduce
      rw [ofReal_im, ofReal_re, h1, zero_div, sub_zero]
    · filter_upwards [h4, hG1, h5] with x h6 h7 h8
      refine ⟨h6, ?_⟩
      rw [h7, h8, stripTurn_not]
      have h9 : 1 - (⟨x.im / k (i, b), (m' - x.re) / c (i, b)⟩ : ℂ) =
          ⟨1 - x.im / k (i, b), (x.re - m') / c (i, b)⟩ := by
        refine Complex.ext (by simp) ?_
        simp only [sub_im, one_im, zero_sub]
        rw [← neg_div, neg_sub]
      rw [h9]
  refine Or.inl ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have hw' : w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1 :=
      ⟨hw.1, le_trans (by norm_num) hw.2.1, by linarith [hw.2.2]⟩
    obtain ⟨b, hb⟩ := h.exists_end hw' h1.symm
    obtain ⟨v, hv⟩ : ∃ v, v = (stripTurn b w).im := ⟨_, rfl⟩
    have hv' : v ∈ Icc (-(3 / 4) : ℝ) (3 / 4) := hv ▸ (stripTurn_mem hw).2
    have hwv : w = stripTurn b ⟨1, v⟩ := by
      rw [← stripTurn_stripTurn b w]
      exact congrArg _ (Complex.ext hb hv.symm)
    have h2 := h.strip_one (i, b) (u := v) ⟨le_trans (by norm_num) hv'.1, hv'.2.trans (by norm_num)⟩
    rw [← hwv, ← h1] at h2
    obtain ⟨h3, l, h4⟩ := h.collar_eq_iff.1 h2
    rcases h.eq_of_mem_gap hν hs hv' h3.symm (l := l) (by exact_mod_cast h4) with
      ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩
    · exact hA ⟨b, h5, h7, h6 ▸ hwv⟩
    · exact hB ⟨b, h5, h7, h6 ▸ hwv⟩
  · obtain ⟨h2, h3, h4⟩ := hG s hs
    obtain ⟨b, hb⟩ := exists_corner B hd h2 h3 (e p).2
      ⟨hθ0 ▸ hθ.monotone hs.1, hθ1 ▸ hθ.monotone hs.2⟩ h4 hw h1
    rcases hb with ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩
    · exact hA ⟨b, he (Fin.ext h5), hθ.injective (h7.trans hθ0.symm), h6⟩
    · have h8 : (i, b) = ((ν p).1, !(ν p).2) := he (Fin.ext (h5.trans (heν p).symm))
      obtain ⟨h9, h10⟩ := Prod.mk.inj h8
      refine hB ⟨!b, Prod.ext h9 (by rw [h10, Bool.not_not]), hθ.injective (h7.trans hθ1.symm), ?_⟩
      rw [h6, stripTurn_not]
      congr 1
      refine Complex.ext ?_ ?_ <;> simp

/-- **The frame near its circles and strips is the disc with bands near its edge and bands.** -/
theorem IsStripFrame.exists_germ [T2Space X] [IsManifold (𝓡 2) ∞ Y] [T2Space Y]
    (h : IsStripFrame C S J m c k) (hν : IsNext J m c ν r) (hd : 0 < d) (he : Injective e)
    (heν : ∀ p, (e ((ν p).1, !(ν p).2) : ℕ) = (e p + 1) % (2 * d)) (B : BandedPlane e Y) :
    ∃ (O : Set X) (f : X → Y), IsOpen O ∧
      (∀ x ∈ O, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f x) ∧ InjOn f O ∧
      (∀ i, ∀ w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-(3 / 4) : ℝ) (3 / 4),
        S i w ∈ O ∧ f (S i w) = B.strip i (stripCoord d (w.re, w.im))) ∧
      (∀ p, ∀ t ∈ Icc (m p + 3 / 4 * c p) (gapStop m c ν r p), C (J p) (t : ℂ) ∈ O ∧
        ∃ ζ, normSq ζ < 5 ∧ profile d ζ = 0 ∧ f (C (J p) (t : ℂ)) = B.disc ζ) ∧
      ∀ y, B.height y = 0 → ∃ (j : κ) (t : ℝ), C j t ∈ O ∧ f (C j t) = y := by
  have hbij : Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).2 ⟨he, by simp [mul_comm]⟩
  choose G θ hθc hθ hθ0 hθ1 hG hG0 hG1 using fun p => exists_gapStrip hd (heν p) (h.width_pos p)
    (h.slope_pos p) (h.width_pos (ν p)) (h.slope_pos (ν p)) (h.add_lt hν p)
  have hpos : ∀ ζ : ℂ, normSq ζ < 5 ∧ profile d ζ = 0 → (‖ζ‖ : ℂ) ≠ 0 := fun ζ hζ =>
    ofReal_ne_zero.2 (norm_ne_zero_iff.2 (ne_zero_of_profile_eq_zero hζ.1 hζ.2))
  have hang : ∀ p, ∀ t ∈ Icc (m p + 3 / 4 * c p) (gapStop m c ν r p), θ p t ∈
      Icc (Real.pi * (e p : ℕ) / d + halfWidth d (3 / 16))
        (Real.pi * ((e p : ℕ) + 1) / d - halfWidth d (3 / 16)) := fun p t ht =>
    ⟨hθ0 p ▸ (hθ p).monotone ht.1, hθ1 p ▸ (hθ p).monotone ht.2⟩
  let ι := Fin d ⊕ (Fin d × Bool)
  let K : ι → Set ℂ := Sum.elim (fun _ => Icc (0 : ℝ) 1 ×ℂ Icc (-(3 / 4) : ℝ) (3 / 4))
    fun p => ofReal '' Icc (m p + 3 / 4 * c p) (gapStop m c ν r p)
  let E : ι → ℂ → X := Sum.elim S fun p => C (J p)
  let F : ι → ℂ → Y := Sum.elim (fun i w => B.strip i (stripCoord d (w.re, w.im)))
    fun p w => B.disc (G p w)
  have hbox : ∀ {w : ℂ}, w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-(3 / 4) : ℝ) (3 / 4) →
      w ∈ Icc (0 : ℝ) 1 ×ℂ Ioo (-1 : ℝ) 1 ∧ |w.im| < 2 := fun hw =>
    ⟨⟨hw.1, by linarith [hw.2.1], hw.2.2.trans_lt (by norm_num)⟩,
      abs_lt.2 ⟨lt_of_lt_of_le (by norm_num) hw.2.1, hw.2.2.trans_lt (by norm_num)⟩⟩
  have hfit : ∀ p, ∀ s ∈ Icc (m p + 3 / 4 * c p) (gapStop m c ν r p), ∀ i,
      ∀ w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-(3 / 4) : ℝ) (3 / 4), Fits (C (J p)) (fun w => B.disc (G p w))
        (S i) (fun w => B.strip i (stripCoord d (w.re, w.im))) (s : ℂ) w := fun p s hs i w hw =>
    h.fits hν he heν B p (hθ p) (hθ0 p) (hθ1 p) (fun t ht => (hG p t ht).2.2) (hG0 p) (hG1 p) hs hw
  have hdisc : ∀ p, ∀ t ∈ Icc (m p + 3 / 4 * c p) (gapStop m c ν r p),
      normSq (G p t) < 5 ∧ profile d (G p t) = 0 := fun p t ht => ⟨(hG p t ht).2.2.1,
    (hG p t ht).2.2.2.1⟩
  have : Nonempty Y := ⟨B.disc 0⟩
  obtain ⟨O, f, hO, hKO, hf, hfi, hfE⟩ := exists_gluedDiffeomorph (I₁ := 𝓘(ℝ, ℂ)) (I₂ := 𝓡 2)
    (I₃ := 𝓡 2) (n := ∞) (K := K) (E := E) (F := F) (fun i => by
      rcases i with i | p
      · exact isCompact_Icc.reProdIm isCompact_Icc
      · exact isCompact_Icc.image continuous_ofReal) (fun i a ha => by
      rcases i with i | p
      · exact h.isLocalDiffeomorphAt_strip i a (hbox ha).1
      · exact h.isLocalDiffeomorph_collar (J p) a) (fun i a ha => by
      rcases i with i | p
      · exact (isLocalDiffeomorphAt_stripCoord hd ((hbox ha).2.trans (by norm_num))).comp _ _
          (B.isLocalDiffeomorphAt_strip i _
            (stripCoord_mem hd (p := (a.re, a.im)) ha.1 (hbox ha).2).1)
      · obtain ⟨t, ht, rfl⟩ := ha
        refine IsLocalDiffeomorphAt.comp _ _ (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
          (by simp) BoundarylessManifold.isInteriorPoint ((hG p t ht).1.mono fun y hy =>
            hy.contMDiffAt) ?_) (B.isLocalDiffeomorphAt_disc _ (hdisc p t ht).1)
        rw [mfderiv_eq_fderiv]
        exact (LinearMap.equivOfDetNeZero _ (hG p t ht).2.1.ne').bijective) (fun i j a ha b hb => by
      rcases i with i | p <;> rcases j with j | q
      · by_cases hij : i = j ∧ a = b
        · obtain ⟨rfl, rfl⟩ := hij
          exact Or.inl (Fits.refl _ _ _)
        have hmem : ∀ {w : ℂ}, w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-(3 / 4) : ℝ) (3 / 4) →
            w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1 := fun hw =>
          ⟨hw.1, le_trans (by norm_num) hw.2.1, hw.2.2.trans (by norm_num)⟩
        refine Or.inl (Or.inl ⟨fun h1 => hij (h.eq_of_strip_eq a (hmem ha) b (hmem hb) h1),
          fun h1 => hij ?_⟩)
        obtain ⟨h2, h3⟩ := B.eq_of_strip_eq i j _
          (stripCoord_mem hd (p := (a.re, a.im)) ha.1 (hbox ha).2).1 _
          (stripCoord_mem hd (p := (b.re, b.im)) hb.1 (hbox hb).2).1 h1
        have h4 := congrArg (stripInv d) h3
        rw [stripInv_stripCoord hd, stripInv_stripCoord hd] at h4
        exact ⟨h2, Complex.ext (congrArg Prod.fst h4) (congrArg Prod.snd h4)⟩
      · obtain ⟨t, ht, rfl⟩ := hb
        exact Or.inr (hfit q t ht i a ha)
      · obtain ⟨t, ht, rfl⟩ := ha
        exact Or.inl (hfit p t ht j b hb)
      · obtain ⟨s, hs, rfl⟩ := ha
        obtain ⟨t, ht, rfl⟩ := hb
        by_cases hst : p = q ∧ s = t
        · obtain ⟨rfl, rfl⟩ := hst
          exact Or.inl (Fits.refl _ _ _)
        refine Or.inl (Or.inl ⟨fun h1 => hst ?_, fun h1 => hst ?_⟩)
        · obtain ⟨h2, l, h3⟩ := h.collar_eq_iff.1 h1
          have h4 : s = t + l * (2 * Real.pi) := by exact_mod_cast h3
          obtain ⟨h5, rfl⟩ := h.eq_of_gap_eq hν hs ht h2 h4
          exact ⟨h5, by rw [h4]; simp⟩
        · have h2 := B.injOn_disc (hdisc p s hs).1 (hdisc q t ht).1 h1
          have h3 := (hG p s hs).2.2.2.2
          rw [h2] at h3
          have h4 := hpos _ (hdisc q t ht)
          obtain ⟨h5, h6⟩ := eq_of_exp_gap hd (halfWidth_pos hd _) (e p).2 (e q).2
            (hang p s hs) (hang q t ht) (mul_left_cancel₀ h4 (h3.symm.trans (hG q t ht).2.2.2.2))
          obtain rfl := he (Fin.ext h5)
          exact ⟨rfl, (hθ p).injective h6⟩)
  have hval : ∀ i, ∀ a ∈ K i, E i a ∈ O ∧ f (E i a) = F i a := fun i a ha =>
    ⟨hKO i (mem_image_of_mem _ ha), (hfE i).self_of_nhdsSet a ha⟩
  refine ⟨O, f, hO, hf, hfi, fun i w hw => hval (Sum.inl i) w hw, fun p t ht => ?_, fun y hy => ?_⟩
  · obtain ⟨h1, h2⟩ := hval (Sum.inr p) t ⟨t, ht, rfl⟩
    exact ⟨h1, G p t, (hdisc p t ht).1, (hdisc p t ht).2, h2⟩
  have hstrip : ∀ i, ∀ z ∈ band d, bandProfile d z = 0 → |z.im| ≤ 3 / 16 →
      ∃ (j : κ) (t : ℝ), C j t ∈ O ∧ f (C j t) = B.strip i z := by
    intro i z hz h0 him
    obtain ⟨h1, -, h2⟩ := stripInv_mem hd hz.1.le (him.trans_lt (by norm_num)) h0.ge
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = ⟨(stripInv d z).1, (stripInv d z).2⟩ := ⟨_, rfl⟩
    have hwz : stripCoord d (w.re, w.im) = z := by rw [hw]; exact h2
    have hwi : w.im = 4 * z.im := by rw [hw]; rfl
    have hwm : w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-(3 / 4) : ℝ) (3 / 4) := by
      refine ⟨by rw [hw]; exact h1, ?_⟩
      rw [mem_preimage, hwi]
      constructor <;> linarith [(abs_le.1 him).1, (abs_le.1 him).2]
    have hw1 := (stripCoord_mem hd (p := (w.re, w.im)) hwm.1 (hbox hwm).2).2.2.2.1
      (by rw [hwz, h0])
    obtain ⟨b, hb⟩ : ∃ b, (stripTurn b w).re = 1 := by
      rcases hw1 with h3 | h3
      · exact ⟨false, by simp [stripTurn, show w.re = 0 from h3]⟩
      · exact ⟨true, by simpa [stripTurn] using h3⟩
    have h2 := (stripTurn_mem (b := b) hwm).2
    have h3 := h.strip_one (i, b) (u := (stripTurn b w).im) ⟨le_trans (by norm_num) h2.1, h2.2.trans
        (by norm_num)⟩
    rw [show (⟨1, (stripTurn b w).im⟩ : ℂ) = stripTurn b w from Complex.ext hb.symm rfl,
      stripTurn_stripTurn] at h3
    obtain ⟨h4, h5⟩ := hval (Sum.inl i) w hwm
    exact ⟨_, _, h3 ▸ h4, (congrArg f h3.symm).trans (h5.trans (congrArg (B.strip i) hwz))⟩
  have hζ : ∀ ζ, normSq ζ < 5 → profile d ζ = 0 →
      ∃ (j : κ) (t : ℝ), C j t ∈ O ∧ f (C j t) = B.disc ζ := by
    intro ζ h5 h0
    obtain ⟨j, hj, h1⟩ := exists_of_profile_eq_zero hd h5 h0
    obtain ⟨p, hp⟩ := hbij.2 ⟨j, hj⟩
    obtain rfl : (e p : ℕ) = j := congrArg Fin.val hp
    rcases h1 with ⟨z, hz, hz0, hz1, rfl⟩ | ⟨x, hx, hxζ⟩
    · rw [B.disc_endMap p hz hz0]
      rw [profile_endMap hd (hz1.trans (by norm_num))] at h0
      refine hstrip p.1 _ ?_ ?_ ?_
      · cases p.2
        exacts [by simpa [sideSign] using neg_mem_band hz, by simpa [sideSign] using hz]
      · cases p.2
        exacts [by simpa [sideSign, bandProfile_neg] using h0, by simpa [sideSign] using h0]
      · rw [im_ofReal_mul, abs_mul, abs_sideSign, one_mul, abs_of_pos hz0]
        exact hz1
    · obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc (hν.lt p).le (hθc p).continuousOn
        (show x ∈ Icc (θ p (m p + 3 / 4 * c p)) (θ p (gapStop m c ν r p)) from
          ⟨(hθ0 p).trans_le hx.1, hx.2.trans (hθ1 p).ge⟩)
      obtain ⟨h1, h2⟩ := hval (Sum.inr p) t ⟨t, ht, rfl⟩
      refine ⟨J p, t, h1, h2.trans (congrArg B.disc ?_)⟩
      exact eq_of_mem_ray (hdisc p t ht).1 h5 (hdisc p t ht).2 h0 (hG p t ht).2.2.2.2 hxζ
  rcases B.exists_eq y with ⟨ζ, h5, rfl⟩ | ⟨i, z, hz, rfl⟩
  · exact hζ ζ h5 (by rw [← B.height_disc ζ h5, hy])
  · rw [B.height_strip i z hz] at hy
    rcases eq_or_ne z.im 0 with h0 | h0
    · exact hstrip i z hz hy (by rw [h0, abs_zero]; norm_num)
    · have h5 := normSq_gluePoint_lt e i hz h0
      rw [← (B.disc_eq_strip_iff _ h5 i z hz).2 ⟨h0, rfl⟩]
      exact hζ _ h5 (by rw [profile_gluePoint e i hz, hy])

end Germ

end FurtherProofs.ContactClass
