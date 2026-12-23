/-
Curves near a cylinder along converging knots, points and structures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.MovingChords
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.NoDrift

/-!
# No drift along converging data

When knots, points and structures converge, curves that are near translates of the cylinder over a
nondegenerate chord of the limit on all short pieces are near one translate of the cylinder over a
moved chord.

## Main result

* `KnotContact.Compactness.eventually_exists_translate`.
-/

open Set Filter Topology MeasureTheory Metric Bornology
open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace KnotContact.Compactness

variable {K : ℕ → SpaceKnot} {K₀ : SpaceKnot} {p : ℕ → Space} {p₀ : Space} {R R' : ℝ}
  {J : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase}

/-- Converging structures bound the contact part with one constant. -/
theorem exists_eventually_isContactBound (hJ : ∀ n, IsCylindrical (J n)) (hJ₀ : IsCylindrical J₀)
    (hlim : StructureTendsto R' J J₀) (R : ℝ) :
    ∃ c > 0, ∀ᶠ n in atTop, IsContactBound (J n) R c := by
  obtain ⟨c, hc, h₀⟩ := hJ₀.exists_le_liouvillePairing_contactPart R
  have hC : IsCompact (closedBall (0 : Space) R ×ˢ sphere (0 : Space) 1) :=
    (isCompact_closedBall 0 R).prod (isCompact_sphere 0 1)
  refine ⟨c / 2, half_pos hc, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hlim.tendsto 0 _ hC fun x hx =>
    ne_zero_of_mem_unit_sphere ⟨x.2, hx.2⟩) (c / 4) (by positivity)] with n hn x hx hxR v
  simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply,
    LinearIsometryEquiv.dist_map] at hn
  have h1 := hn (x.1, ‖x.2‖⁻¹ • x.2) ⟨by simpa using hxR, by simp [norm_smul, hx]⟩
  have h2 := h₀ x hx hxR v
  rw [dist_eq_norm] at h1
  rw [hJ₀.contactPart_map hx] at h2
  rw [(hJ n).contactPart_map hx]
  set w := contactPart x v
  set A := J₀ (x.1, ‖x.2‖⁻¹ • x.2) - J n (x.1, ‖x.2‖⁻¹ • x.2) with hA
  have h3 : liouvillePairing w (J₀ (x.1, ‖x.2‖⁻¹ • x.2) w) =
      liouvillePairing w (J n (x.1, ‖x.2‖⁻¹ • x.2) w) + (⟪w.2, (A w).1⟫ - ⟪(A w).2, w.1⟫) := by
    simp only [liouvillePairing, hA, sub_apply, Prod.fst_sub, Prod.snd_sub,
      inner_sub_left, inner_sub_right]
    ring
  have h4 : ‖A w‖ ≤ c / 4 * ‖w‖ := (A.le_opNorm w).trans (by gcongr)
  have h5 : ⟪w.2, (A w).1⟫ ≤ ‖w‖ * (c / 4 * ‖w‖) := (real_inner_le_norm _ _).trans
    (mul_le_mul (_root_.norm_snd_le w) ((_root_.norm_fst_le _).trans h4) (norm_nonneg _)
      (norm_nonneg _))
  have h6 : -⟪(A w).2, w.1⟫ ≤ c / 4 * ‖w‖ * ‖w‖ := (neg_le_abs _).trans
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul ((_root_.norm_snd_le _).trans h4)
      (_root_.norm_fst_le w) (norm_nonneg _) (by positivity)))
  linarith

/-- The cylinders over near segments are near on short pieces, up to a translation. -/
theorem exists_relDist_flowCylinder_le {x y : Phase} (hx : ‖x.2‖ = 1) (hy : ‖y.2‖ = 1) {A B b : ℝ}
    (h : b * |A - B| ≤ 1) (τ : ℝ) : ∃ s : ℝ, 0 < s ∧ ∀ z ∈ upperHalf, z ≠ 0 →
      |Real.log ‖z‖ - τ| ≤ b → relDist (flowCylinder x A (halfLog z))
        (scaleFibre s (flowCylinder y B (halfLog z))) ≤
          ‖x.1 - y.1‖ + ‖A • x.2 - B • y.2‖ + (2 * (b * |A - B|) + ‖x.2 - y.2‖) := by
  have hπ := Real.pi_pos
  refine ⟨Real.exp ((A - B) / Real.pi * τ), Real.exp_pos _, fun z hz hz0 hb => ?_⟩
  simp only [halfLog_eq_log hz hz0, flowCylinder, Complex.log_re, Complex.log_im, relDist,
    scaleFibre]
  refine add_le_add ?_ ?_
  · have h3 : x.1 + (z.arg / Real.pi * A) • x.2 - (y.1 + (z.arg / Real.pi * B) • y.2) =
        x.1 - y.1 + (z.arg / Real.pi) • (A • x.2 - B • y.2) := by module
    rw [h3]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Complex.arg_nonneg_iff.2 hz) hπ.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hπ).2 (Complex.arg_le_pi z))
  · set a := (A - B) / Real.pi * (Real.log ‖z‖ - τ) with ha
    set E := Real.exp ((A - B) / Real.pi * τ) * Real.exp (B / Real.pi * Real.log ‖z‖)
    have hE : 0 < E := by positivity
    have h3 : Real.exp (A / Real.pi * Real.log ‖z‖) = E * Real.exp a := by
      simp only [E, ← Real.exp_add, ha]
      ring_nf
    have h4 : |a| ≤ b * |A - B| := by
      rw [ha, abs_mul, abs_div, abs_of_pos hπ, mul_comm]
      refine mul_le_mul hb (div_le_self (abs_nonneg _) ?_) (by positivity) ((abs_nonneg _).trans hb)
      linarith [Real.two_le_pi]
    rw [smul_smul, h3, mul_smul E, ← smul_sub, norm_smul, norm_smul, hy, mul_one,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.2 hE.ne')]
    have h5 : Real.exp a • x.2 - y.2 = (Real.exp a - 1) • x.2 + (x.2 - y.2) := by module
    rw [h5]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_smul, hx, mul_one]
    exact (Real.abs_exp_sub_one_le (h4.trans h)).trans (by gcongr)

/-- The cylinders over near chords are near on short pieces, up to a translation. -/
theorem exists_relDist_chordCylinders_le {L L' : Set Phase} (c : Chord L) (c' : Chord L')
    (h : |c.length - c'.length| ≤ 1) {t : ℝ} (ht : 0 < t) :
    ∃ s : ℝ, 0 < s ∧ ∀ z ∈ upperHalf, t ≤ ‖z‖ → ‖z‖ ≤ 2 * t →
      relDist ((chordCylinders L).map (c, false) z)
        (scaleFibre s ((chordCylinders L').map (c', false) z)) ≤
          ‖c.start.1 - c'.start.1‖ + ‖c.length • c.start.2 - c'.length • c'.start.2‖ +
            (2 * |c.length - c'.length| + ‖c.start.2 - c'.start.2‖) := by
  obtain ⟨s, hs, h1⟩ := exists_relDist_flowCylinder_le c.norm_start c'.norm_start
    ((one_mul _).trans_le h) (Real.log t)
  refine ⟨s, hs, fun z hz h2 h3 => ?_⟩
  have h4 : Real.log ‖z‖ ≤ Real.log 2 + Real.log t := by
    rw [← Real.log_mul two_ne_zero ht.ne']
    exact Real.log_le_log (ht.trans_le h2) h3
  have h5 : 0 ≤ Real.log ‖z‖ - Real.log t := sub_nonneg.2 (Real.log_le_log ht h2)
  have h6 := h1 z hz (norm_pos_iff.1 (ht.trans_le h2)) (by
    rw [abs_of_nonneg h5]
    linarith [Real.log_le_sub_one_of_pos two_pos])
  rwa [one_mul] at h6

theorem snd_scaleFibre_map_ne_zero {L : Set Phase} (i : Chord L × Bool) {a : ℝ} (ha : 0 < a)
    (w : ℂ) : (scaleFibre a ((chordCylinders L).map i w)).2 ≠ 0 :=
  smul_ne_zero ha.ne' (norm_ne_zero_iff.1 (by
    rw [norm_chordCylinders_map]
    exact (Real.exp_pos _).ne'))

/-- Curves near translates of the cylinder over a chord on short pieces are near translates of the
cylinders over the chords that converge to it. -/
theorem eventually_isNearTranslate {L : ℕ → Set Phase} {L₀ : Set Phase} {c₀ : Chord L₀}
    {c : ∀ n, Chord (L n)} (hstart : Tendsto (fun n => (c n).start) atTop (𝓝 c₀.start))
    (hlength : Tendsto (fun n => (c n).length) atTop (𝓝 c₀.length)) {I : ℕ → Set ℝ}
    (hI : ∀ n, I n ⊆ Ioi 0) {u : ℕ → ℂ → Phase}
    (hnear : ∀ η > 0, ∀ᶠ n in atTop, ∀ t ∈ I n,
      IsNearTranslate ((chordCylinders L₀).map (c₀, false)) η (u n) 0 t (2 * t)) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ n in atTop, ∀ t ∈ I n,
      IsNearTranslate ((chordCylinders (L n)).map (c n, false)) η (u n) 0 t (2 * t) := by
  set κ := min 1 (η / 3) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκη : 3 * κ ≤ η := by linarith [min_le_right 1 (η / 3)]
  have h1 : Tendsto (fun n => ‖c₀.start.1 - (c n).start.1‖ +
      ‖c₀.length • c₀.start.2 - (c n).length • (c n).start.2‖ +
        (2 * |c₀.length - (c n).length| + ‖c₀.start.2 - (c n).start.2‖)) atTop (𝓝 0) := by
    have h2 := ((hstart.fst_nhds.const_sub c₀.start.1).norm.add
      ((hlength.smul hstart.snd_nhds).const_sub (c₀.length • c₀.start.2)).norm).add
        (((hlength.const_sub c₀.length).abs.const_mul 2).add
          (hstart.snd_nhds.const_sub c₀.start.2).norm)
    simpa using h2
  filter_upwards [hnear κ hκ0, h1.eventually_le_const hκ0,
    (hlength.const_sub c₀.length).abs.eventually_le_const (by simp : |c₀.length - c₀.length| < 1)]
    with n hnear h1 h2 t ht
  obtain ⟨s, hs, h3⟩ := hnear t ht
  obtain ⟨s', hs', h4⟩ := exists_relDist_chordCylinders_le c₀ (c n) h2 (hI n ht)
  refine ⟨s * s', by positivity, fun z hz hz1 hz2 => ?_⟩
  have h5 := h3 z hz hz1 hz2
  have h6 := (h4 (z - (0 : ℝ)) (by simpa using hz) hz1 hz2).trans h1
  rw [← relDist_scaleFibre hs, scaleFibre_scaleFibre] at h6
  refine (relDist_le (snd_scaleFibre_map_ne_zero (c₀, false) hs (z - (0 : ℝ)))
    (snd_scaleFibre_map_ne_zero _ (by positivity) _) (u n z)).trans ?_
  have h7 : 0 ≤ relDist (scaleFibre s ((chordCylinders L₀).map (c₀, false) (z - (0 : ℝ))))
    (scaleFibre (s * s') ((chordCylinders (L n)).map (c n, false) (z - (0 : ℝ)))) :=
      relDist_nonneg _ _
  nlinarith

/-- **No drift along converging data.**  Curves near translates of the cylinder over a nondegenerate
chord of the limit on short pieces are near one translate of the cylinder over a moved chord. -/
theorem eventually_exists_translate (hK : KnotTendsto K K₀) (hp : Tendsto p atTop (𝓝 p₀))
    (hp₀ : ∀ s, K₀ 0 s ≠ p₀) (hJ : ∀ n, IsCylindrical (J n)) (hJ₀ : IsCylindrical J₀)
    (hlim : StructureTendsto R' J J₀)
    {c₀ : Chord (conormalCone K₀ ∪ fibreCone p₀)} (hc₀ : c₀.IsNondegenerate)
    {c : ∀ n, Chord (conormalCone (K n) ∪ fibreCone (p n))}
    (hstart : Tendsto (fun n => (c n).start) atTop (𝓝 c₀.start))
    (hlength : Tendsto (fun n => (c n).length) atTop (𝓝 c₀.length)) {I : ℕ → Set ℝ}
    (hI : ∀ n, (I n).OrdConnected ∧ I n ⊆ Ioi 0) {u : ℕ → ℂ → Phase}
    (hu : ∀ n, IsBoundedCurve ⟨J n, fun x => ‖x.2‖⁻¹⟩ (conormalCone (K n) ∪ fibreCone (p n)) R
      upperHalf {z | ∃ t ∈ I n, t / 2 < ‖z‖ ∧ ‖z‖ < 4 * t} (u n))
    (hnear : ∀ η > 0, ∀ᶠ n in atTop, ∀ t ∈ I n,
      IsNearTranslate ((chordCylinders _).map (c₀, false)) η (u n) 0 t (2 * t)) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ n in atTop, ∃ s : ℝ, 0 < s ∧ ∀ z ∈ upperHalf, ‖z‖ ∈ I n →
      relDist (u n z) (scaleFibre s ((chordCylinders _).map (c n, false) z)) ≤ η := by
  have hL : ∀ᶠ n in atTop, IsLagrangianCone (conormalCone (K n) ∪ fibreCone (p n)) := by
    obtain ⟨r, hr, h⟩ := hK.exists_lt_norm_sub hp₀
    filter_upwards [h, hp.eventually (ball_mem_nhds p₀ hr)] with n h hpr
    refine isLagrangianCone_union fun s hs => (h s).not_gt ?_
    rwa [hs, ← dist_eq_norm]
  obtain ⟨C, ε, hC, hε, hcε⟩ := exists_eventually_isControlled hL hc₀ hstart hlength
    (coneTendsto_union hK hp hp₀ c₀.start_mem (fun n => (c n).start_mem) hstart)
    (coneTendsto_union hK hp hp₀ c₀.finish_mem (fun n => (c n).finish_mem)
      (Chord.tendsto_finish hstart hlength))
  obtain ⟨a, ha, hJa⟩ := exists_eventually_isContactBound hJ hJ₀ hlim R
  obtain ⟨κ, hκ, hκ1, hκη⟩ : ∃ κ > 0, κ ≤ 1 / 2 ∧ 7 * κ ≤ η :=
    ⟨min (1 / 2) (η / 7), by positivity, min_le_left _ _, by
      linarith [min_le_right (1 / 2) (η / 7)]⟩
  obtain ⟨η', hη', hdrift⟩ := exists_isNearTranslate hC hε ha hκ
  filter_upwards [hL, hcε, hJa, eventually_isNearTranslate hstart hlength (fun n => (hI n).2) hnear
    (lt_min hκ hη')] with n hL hcε hJa hwin
  rcases (I n).eq_empty_or_nonempty with h0 | ⟨t₀, ht₀⟩
  · exact ⟨1, one_pos, fun z _ hz => by simp [h0] at hz⟩
  obtain ⟨s, hs, hst⟩ := hwin t₀ ht₀
  refine ⟨s, hs, fun z hz hzI => ?_⟩
  have ht₀0 : 0 < t₀ := (hI n).2 ht₀
  have hm : 0 < min t₀ ‖z‖ := lt_min ht₀0 ((hI n).2 hzI)
  have hmem {t : ℝ} (h1 : min t₀ ‖z‖ ≤ t) (h2 : t ≤ max t₀ ‖z‖) : t ∈ I n :=
    (hI n).1.uIcc_subset ht₀ hzI ⟨h1, h2⟩
  obtain ⟨s₁, hs₁, h₁⟩ : IsNearTranslate ((chordCylinders _).map (c n, false)) κ (u n) 0
      (min t₀ ‖z‖) (2 * max t₀ ‖z‖) := by
    refine hdrift (J n) _ R (hJ n) hJa hL (c n, false) hcε ⟨J n, fun x => ‖x.2‖⁻¹⟩
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (u n) 0 _ _ hm (by gcongr; exact min_le_max)
        ((hu n).mono ?_ fun w hw => ?_) fun t h1 h2 => ?_
    · exact (isOpen_lt continuous_const (by fun_prop)).and
        (isOpen_lt (by fun_prop) continuous_const)
    · obtain ⟨h1, h2⟩ := hw
      rw [Complex.ofReal_zero, sub_zero] at h1 h2
      have h3 : min t₀ ‖z‖ ≤ max t₀ ‖z‖ := min_le_max
      rcases le_total ‖w‖ (min t₀ ‖z‖) with h | h
      · exact ⟨_, hmem le_rfl h3, h1, by linarith⟩
      rcases le_total ‖w‖ (max t₀ ‖z‖) with h' | h'
      · exact ⟨_, hmem h h', by linarith, by linarith⟩
      · exact ⟨_, hmem h3 le_rfl, by linarith, by linarith⟩
    · obtain ⟨s', hs', h'⟩ := hwin t (hmem h1 (by linarith))
      exact ⟨s', hs', fun w hw h3 h4 => (h' w hw h3 h4).trans (min_le_right _ _)⟩
  -- the two translates are compared at `t₀`
  have hw : (t₀ : ℂ) ∈ upperHalf := by simp [upperHalf]
  have hwn : ‖(t₀ : ℂ) - (0 : ℝ)‖ = t₀ := by simpa using ht₀0.le
  set V := (chordCylinders _).map (c n, false)
  have hV {a : ℝ} (ha : 0 < a) (w : ℂ) : (scaleFibre a (V w)).2 ≠ 0 :=
    snd_scaleFibre_map_ne_zero _ ha w
  have h2 := h₁ _ hw (by rw [hwn]; exact min_le_left _ _)
    (by rw [hwn]; linarith [le_max_left t₀ ‖z‖])
  have h3 := (hst _ hw hwn.ge (by rw [hwn]; linarith)).trans (min_le_left _ _)
  have h4 : (u n t₀).2 ≠ 0 := (hu n).mapsTo ⟨⟨t₀, ht₀, by simp [abs_of_pos ht₀0, ht₀0], by
    simp [abs_of_pos ht₀0, ht₀0]⟩, hw⟩
  have h5 : |s₁ / s - 1| ≤ 4 * κ := by
    have h6 := relDist_le_two_mul h4 (hV hs₁ _) (h2.trans hκ1)
    rw [← relDist_scaleFibre_self (right_ne_zero_of_smul (hV hs (t₀ - (0 : ℝ)))) _ hs]
    refine (relDist_le h4 (hV hs _) _).trans ?_
    have h7 := relDist_nonneg (u n t₀) (scaleFibre s (V (t₀ - (0 : ℝ))))
    nlinarith
  have h6 := h₁ z hz (by simp) (by simp; linarith [le_max_right t₀ ‖z‖, norm_nonneg z])
  rw [Complex.ofReal_zero, sub_zero] at h6
  refine (relDist_le (hV hs₁ z) (hV hs z) (u n z)).trans ?_
  rw [relDist_scaleFibre_self (right_ne_zero_of_smul (hV hs z)) _ hs]
  nlinarith [abs_nonneg (s₁ / s - 1)]

end KnotContact.Compactness
