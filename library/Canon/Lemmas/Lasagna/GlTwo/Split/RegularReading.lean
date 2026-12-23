/-
A reading of a split diagram that joins the standard value to a parameter without critical heights.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.UpwardTangent
import Canon.Lemmas.Lasagna.GlTwo.Reading.Standard
import Canon.Lemmas.Lasagna.GlTwo.Reading.Tangent
import Canon.Lemmas.Lasagna.GlTwo.Reading.Untwisted
import Canon.Lemmas.Lasagna.GlTwo.Split.View
import Canon.Lemmas.Lasagna.ShiftedTheory
import Canon.Lemmas.Port.Analysis.SmoothTransitionSlope

/-!
# A regular reading of a split diagram

The collapse in the frame of a split diagram keeps the rays from the two centres.  So, where the
balls are seen through straightened maps close to linear, times rise along the surface everywhere:
no height is critical once the twists are untwisted.

## Main results

* `Lasagna.GlTwo.mem_carrier_collapse_iff`: what is collapsed to the surface.
* `Lasagna.GlTwo.exists_splitCap`: the links are seen in caps about the upward direction.
* `Lasagna.GlTwo.exists_regular_reading`: the reading.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

namespace ConeSetup

variable {ι : Type} [Fintype ι] {L : ι → SphereLink} {T : SphereLink} {D : Lasagna.Diagram L T}
  {F : BallFrame ℝ D} {Tw : ι → Twist ℝ} (X : ConeSetup F Tw)

/-- Near a place the plain map collapses the straightened view. -/
theorem plainMap_of_near {i : ι} {q : ℝ × (R3 × ℝ)} (h : X.IsNear i q) :
    X.plainMap q = collapse F X.width (q.1, F.coord i (q.1,
      straight (F.chartMap i) (X.radius i) (q.1, offset F i q))) := by
  have h' : ∃ j, X.IsNear j q := ⟨i, h⟩
  rw [plainMap, dif_pos h']
  obtain rfl := X.eq_of_isNear h'.choose_spec h
  rfl

/-- Away from the inner parts of the balls round the places it collapses the view. -/
theorem plainMap_of_far {q : ℝ × (R3 × ℝ)} (h : ∀ i, 3 * X.radius i q.1 ≤ 4 * ‖offset F i q‖) :
    X.plainMap q = collapse F X.width (q.1, F.view.toFun q) := by
  by_cases h' : ∃ i, X.IsNear i q
  · obtain ⟨i, hi⟩ := h'
    obtain ⟨hm, -, he⟩ := X.view_of_near hi
    rw [X.plainMap_of_near hi, (X.isRadius' i).straight_of_ge (h i), ← he,
      F.coord_coordInv i hm.1]
  · rw [plainMap, dif_neg h']

end ConeSetup

variable {L : Bool → SphereLink} {T : SphereLink} {E : Lasagna.Diagram L T}

/-- The open rays from the centres in the directions of the links. -/
def splitCone (L : Bool → SphereLink) : Set E4 :=
  {y | ∃ b, ∃ p ∈ (L b).carrier, ∃ s : ℝ, 0 < s ∧ y = splitCentre b + s • (p : E4)}

/-- A short vector from one centre does not reach the side of the other. -/
theorem eq_of_splitCentre_add {b i : Bool} {s : ℝ} (hs : 0 ≤ s) {p r : E4}
    (hp : InSplitHemisphere b p) (hr : ‖r‖ < 1 / 2)
    (e : splitCentre b + s • p = splitCentre i + r) : b = i := by
  by_contra hne
  obtain rfl : i = !b := by cases b <;> cases i <;> simp_all
  have h := congrArg (fun v => ⟪splitCentre b, v⟫) e
  simp only [splitCentre_not, inner_add_right, inner_neg_right, real_inner_smul_right,
    inner_splitCentre_self] at h
  have hp' : 0 < ⟪splitCentre b, p⟫ := hp
  have := real_inner_le_norm (splitCentre b) r
  rw [norm_splitCentre] at this
  nlinarith [mul_nonneg hs hp'.le]

variable (hE : E.IsSplit) {h : ℝ} (hh : h ^ 2 < 1)

/-- The collars are narrower than half the balls. -/
theorem width_lt_half {w : ℝ → ℝ} (hw : IsCollarWidth (splitFrame hE hh) w) (u : ℝ) :
    w u < 1 / 2 := by
  have hpos := hw.pos u
  set q : E4 := (2 * (1 + 2 * w u)) • splitCentre false
  have hq : ‖q‖ = 1 + 2 * w u := by
    rw [norm_smul, norm_splitCentre, Real.norm_of_nonneg (by linarith)]
    ring
  obtain ⟨hs, hlt⟩ := hw.mem false u q hq.le
  rw [splitFrame_coord hE hh hs, show splitCentre false + (1 / 4 : ℝ) • q =
    (1 + (1 + 2 * w u) / 2) • splitCentre false by simp only [q]; module, norm_smul,
    norm_splitCentre, Real.norm_of_nonneg (by linarith)] at hlt
  linarith

/-- **The collapse takes exactly the rays to the surface.** -/
theorem mem_carrier_collapse_iff {w : ℝ → ℝ} (hw : IsCollarWidth (splitFrame hE hh) w) (u : ℝ)
    {y : E4} (hy : ‖y‖ ≤ 1) (hc : ∀ b, y ≠ splitCentre b) :
    collapse (splitFrame hE hh) w (u, y) ∈ E.surface.carrier ↔ y ∈ splitCone L := by
  set F := splitFrame hE hh
  have hpos := hw.pos u
  have hhalf := width_lt_half hE hh hw u
  rw [hE.2.2]
  by_cases h : ∃ i, (u, y) ∈ collarDom F w i
  · obtain ⟨i, hi⟩ := h
    set q := (4 : ℝ) • (y - splitCentre i)
    have hqe : F.coordInv i (u, y) = q := splitFrame_coordInv hE hh hi.1
    have hqlt : ‖q‖ < 1 + 2 * w u := hqe ▸ hi.2
    have hq0 : q ≠ 0 := smul_ne_zero four_ne_zero (sub_ne_zero.2 (hc i))
    set a := pushProfile (w u) ‖q‖ * ‖q‖⁻¹
    have ha : 0 < a := mul_pos (zero_lt_one.trans_le (one_le_pushProfile hpos _))
      (inv_pos.2 (norm_pos_iff.2 hq0))
    have hpush : radialPush w (u, q) = a • q := rfl
    have hplt : ‖a • q‖ < 1 + 2 * w u := hpush ▸ hw.norm_push_lt hqlt hq0
    have hmem := hw.mem i u (a • q) hplt.le
    have e : collapse F w (u, y) = splitCentre i + (1 / 4 : ℝ) • (a • q) := by
      rw [hw.collapse_eq hi, hqe, hpush, splitFrame_coord hE hh hmem.1]
    have eq4 : (1 / 4 : ℝ) • (a • q) = a • (y - splitCentre i) := by
      simp only [q]
      module
    have hr : ‖(1 / 4 : ℝ) • (a • q)‖ < 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    constructor
    · rintro ⟨b, p, hp, -, t, ht, htp⟩
      rw [e] at htp
      obtain rfl := eq_of_splitCentre_add (by linarith) (hE.2.1 b p hp) hr htp.symm
      refine ⟨b, p, hp, t / a, div_pos (by linarith) ha, ?_⟩
      rw [eq4] at htp
      rw [div_eq_inv_mul, mul_smul, ← add_left_cancel htp, inv_smul_smul₀ ha.ne',
        add_sub_cancel]
    · rintro ⟨b, p, hp, s, hs, hsp⟩
      have hr' : ‖y - splitCentre i‖ < 1 / 2 := by
        have : ‖q‖ = 4 * ‖y - splitCentre i‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
      obtain rfl := eq_of_splitCentre_add hs.le (hE.2.1 b p hp) hr' (by rw [← hsp, add_sub_cancel])
      refine ⟨b, p, hp, ?_, a * s, ?_, ?_⟩
      · rw [e, ← splitFrame_coord hE hh hmem.1]
        exact hmem.2.le
      · have h1 : ‖a • q‖ = pushProfile (w u) ‖q‖ := hpush ▸ norm_radialPush hpos hq0
        have h2 : ‖q‖ = 4 * s := by
          simp only [q, hsp, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            mem_sphere_zero_iff_norm.1 p.2, abs_of_pos hs,
            abs_of_pos (show (0 : ℝ) < 4 by norm_num), mul_one]
        have h3 := one_le_pushProfile hpos ‖q‖
        rw [← h1, norm_smul, Real.norm_of_nonneg ha.le, h2] at h3
        linarith
      · rw [e, eq4, hsp, add_sub_cancel_left, smul_smul]
  · rw [hw.collapse_of_far (IsCollarWidth.notMem_innerCollar h)]
    constructor
    · rintro ⟨b, p, hp, -, t, ht, htp⟩
      exact ⟨b, p, hp, t, by linarith, htp⟩
    · rintro ⟨b, p, hp, s, hs, hsp⟩
      refine ⟨b, p, hp, hy, s, ?_, hsp⟩
      by_contra hlt
      have hn : ‖(4 * s) • (p : E4)‖ < 1 := by
        rw [norm_smul, mem_sphere_zero_iff_norm.1 p.2, Real.norm_of_nonneg (by linarith)]
        linarith
      refine h ⟨b, ?_⟩
      have := hw.coord_mem (i := b) (p := u) (q := (4 * s) • (p : E4)) (by linarith)
      rwa [splitFrame_coord_of_le hE hh b u hn.le, smul_smul, show 1 / 4 * (4 * s) = s by ring,
        ← hsp] at this

/-- The outer link avoids the pole. -/
theorem splitFrame_pole_notMem (u : ℝ) :
    (splitFrame hE hh).view.output u Pole.pole ∉ T.carrier := fun hm => by
  have hS : ((splitFrame hE hh).view.output u Pole.pole : E4) ∈ E.surface.carrier :=
    (E.crosses_standard'.1.symm.subset ⟨_, hm, rfl⟩).1
  rw [splitFrame_output_pole, hE.2.2] at hS
  obtain ⟨b, p, hp, -, t, ht, e⟩ := hS
  have h0 := congrArg (fun v => ⟪splitCentre b, v⟫) e
  simp only [inner_add_right, real_inner_smul_right, inner_splitCentre_self] at h0
  have hN : ⟪splitCentre b, (Pole.pole : E4)⟫ = 0 := by
    simp [splitCentre, Pole.pole, EuclideanSpace.inner_single_left]
  have hp' : 0 < ⟪splitCentre b, (p : E4)⟫ := hE.2.1 b p hp
  nlinarith [mul_pos (show (0 : ℝ) < t by linarith) hp']

/-- At a place the linear part is four times the differential of the view. -/
theorem coneMapLinear_splitFrame (b : Bool) (u : ℝ) (v : E4) :
    (splitFrame hE hh).coneMapLinear b u v =
      (4 : ℝ) • fderiv ℝ (fun z => boost (-h) (spaceToBall z))
      (ballToSpace (boost h (splitCentre b))) (spaceTime v) := by
  set F := splitFrame hE hh
  have hy : (u, splitCentre b) ∈ (F.chart b).target :=
    splitFrame_middle hE hh b u ▸ F.mem_target b (F.mem_source_zero b u)
  have hev : (fun x => F.coordInv b (u, x)) =ᶠ[𝓝 (splitCentre b)]
      fun x => (4 : ℝ) • (x - splitCentre b) :=
    eventually_of_mem (((F.chart b).open_target.preimage
      (continuous_const.prodMk continuous_id)).mem_nhds hy) fun x hx => splitFrame_coordInv hE hh hx
  have hd : HasFDerivAt (fun x : E4 => (4 : ℝ) • (x - splitCentre b))
      ((4 : ℝ) • ContinuousLinearMap.id ℝ E4) (splitCentre b) :=
    ((hasFDerivAt_id _).sub_const _).const_smul (4 : ℝ)
  simp only [BallFrame.coneMapLinear, F, splitFrame_middle, splitFrame_place,
    ContinuousLinearMap.comp_apply]
  rw [hev.fderiv_eq, hd.fderiv]
  simp [splitFrame_view]

theorem coneDir_splitFrame_coe (b : Bool) (u : ℝ) (ξ : S3) :
    ((splitFrame hE hh).coneDir b u ξ : E4) = ‖(splitFrame hE hh).coneMapLinear b u ξ‖⁻¹ •
      (splitFrame hE hh).coneMapLinear b u ξ := by
  set η := dirDiffeo ((splitFrame hE hh).coneLinear b u) ξ
  have hη : (η : E4) = _ := coe_dirDiffeo _ ξ
  have hn : ‖(η : E4)‖ ≤ 1 := (mem_sphere_zero_iff_norm.1 η.2).le
  show (ballChart (E.ball b)).symm (splitCentre b + (1 / 4 : ℝ) • (η : E4)) = _
  rw [← hE.1 b _ (mem_closedBall_zero_iff.2 hn), ← (ballChart_spec (E.ball b)).1,
    (ballChart (E.ball b)).left_inv
      ((ballChart_spec (E.ball b)).2.1 (mem_closedBall_zero_iff.2 hn)), hη,
    ← (splitFrame hE hh).coneLinear_coe]
  rfl

/-- **The links are seen in caps about the upward direction.** -/
theorem exists_splitCap {b₀ : ℝ} (hb₀ : 4 * ((1 - h) / (1 + h)) ≤ b₀)
    (hL : ∀ b, ∀ p ∈ (L b).carrier, b₀ ≤ ⟪splitCentre b, (p : E4)⟫) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∀ b u, ∀ ξ ∈ (splitFrame hE hh).coneDir b u ⁻¹' (L b).carrier,
      δ ≤ (ξ : E4) 3 := by
  set F := splitFrame hE hh
  have hconst : ∀ b u, F.coneDir b u ⁻¹' (L b).carrier = F.coneDir b 0 ⁻¹' (L b).carrier :=
    fun b u => rfl
  have hup : ∀ b, ∀ ξ ∈ F.coneDir b 0 ⁻¹' (L b).carrier, 0 < (ξ : E4) 3 := fun b ξ hξ => by
    set p := F.coneDir b 0 ξ
    have hp1 := mem_sphere_zero_iff_norm.1 p.2
    have hc : ‖splitCentre b + (0 : ℝ) • (p : E4)‖ < 1 := by
      rw [zero_smul, add_zero, norm_splitCentre]
      norm_num
    obtain ⟨w, hw, hwd⟩ :=
      exists_hasDerivAt_splitPlace hE hh hb₀ b 0 hp1 (hL b p hξ) le_rfl hc
    have hg0 : F.view.place (0, splitCentre b + (0 : ℝ) • (p : E4)) =
        ballToSpace (boost h (splitCentre b)) := by
      rw [zero_smul, add_zero, splitFrame_viewPlace]
    have hev : (fun σ : ℝ => F.view.toFun (0, F.view.place (0, splitCentre b + σ • (p : E4))))
        =ᶠ[𝓝 0] fun σ => splitCentre b + σ • (p : E4) := by
      have hcont : Continuous fun σ : ℝ => ‖splitCentre b + σ • (p : E4)‖ := by fun_prop
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hc)] with σ hσ
      exact (F.view.place_spec' 0 _ hσ).2
    have h1 := (F.view.hasFDerivAt 0 _).comp_hasDerivAt (0 : ℝ) hwd
    have h2 := h1.unique (((((hasDerivAt_id' (0 : ℝ)).smul_const (p : E4)).const_add
      (splitCentre b)).congr_deriv (one_smul ℝ _)).congr_of_eventuallyEq hev)
    rw [hg0] at h2
    have h3 : F.coneMapLinear b 0 (spaceTime.symm w) = (4 : ℝ) • (p : E4) := by
      rw [coneMapLinear_splitFrame, ContinuousLinearEquiv.apply_symm_apply, ← h2]
      rfl
    set N := ‖F.coneMapLinear b 0 ξ‖
    have hN : 0 < N := norm_pos_iff.2 fun h0 => by
      have := congrArg norm (coneDir_splitFrame_coe hE hh b 0 ξ)
      simp [F] at h0
      simp [h0, hp1, p, F] at this
    have h4 : (ξ : E4) = (N / 4) • spaceTime.symm w := by
      refine (F.coneLinear b 0).injective ?_
      rw [map_smul]
      show (F.coneLinear b 0 : E4 →L[ℝ] E4) ξ = _ • (F.coneLinear b 0 : E4 →L[ℝ] E4) _
      rw [F.coneLinear_coe, h3, smul_smul, div_mul_cancel₀ _ four_ne_zero,
        coneDir_splitFrame_coe, smul_inv_smul₀ hN.ne']
    rw [h4]
    simp only [PiLp.smul_apply, smul_eq_mul, spaceTime_symm_apply]
    exact mul_pos (by positivity) (by simpa using hw)
  have hcap : ∀ b, ∃ a, 0 < a ∧ ∀ ξ ∈ F.coneDir b 0 ⁻¹' (L b).carrier, a ≤ (ξ : E4) 3 :=
    fun b => by
      refine IsCompact.exists_forall_le' ?_ ?_ (hup b)
      · exact ((ShiftedTheory.isCompact_carrier (L b)).isClosed.preimage
          (F.coneDir b 0).contMDiff.continuous).isCompact
      · exact ((PiLp.continuous_apply 2 _ 3).comp continuous_subtype_val).continuousOn
  obtain ⟨a, ha, haf⟩ := hcap false
  obtain ⟨a', ha', hat⟩ := hcap true
  refine ⟨min 1 (min a a'), lt_min one_pos (lt_min ha ha'), min_le_left _ _, fun b u ξ hξ => ?_⟩
  rw [hconst] at hξ
  cases b
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (haf ξ hξ)
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (hat ξ hξ)

/-- Setups can be shrunk until the maps at a parameter are as near linear as wished. -/
theorem exists_coneSetup_near {ι : Type} [Finite ι] {L : ι → SphereLink}
    {D : Lasagna.Diagram L T} (F : BallFrame ℝ D) (Tw : ι → Twist ℝ) (p : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ (X : ConeSetup F Tw) (m : ι → ℝ), ∀ i, 0 < m i ∧
      (∀ w, m i * ‖w‖ ≤ ‖linearPart (F.chartMap i) p w‖) ∧
      ∀ x, ‖x‖ ≤ X.radius i p → ∀ w, ‖fderiv ℝ (F.chartMap i) (p, x) (0, w) -
        linearPart (F.chartMap i) p w‖ ≤ μ * m i * ‖w‖ := by
  obtain ⟨X⟩ := exists_coneSetup F Tw
  choose m hm hA using fun i => ((X.isRadius' i).near p)
  have hev : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ X.radius i p ∧ ∀ x : E4, ‖x‖ ≤ ε → ∀ w,
      ‖fderiv ℝ (F.chartMap i) (p, x) (0, w) - linearPart (F.chartMap i) p w‖ ≤
        μ * m i * ‖w‖ := fun i => by
    have hc : ContinuousAt (fun x : E4 => (fderiv ℝ (F.chartMap i) (p, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ E4) - linearPart (F.chartMap i) p) 0 :=
      ((((F.contDiffOn_chartMap i).continuousOn_fderiv_of_isOpen (F.isOpen_chartDom i)
        (by simp)).continuousAt ((F.isOpen_chartDom i).mem_nhds (F.mem_chartDom_zero i p))).comp
          (f := fun x : E4 => (p, x)) (continuous_const.prodMk continuous_id).continuousAt
        |>.clm_comp continuousAt_const).sub continuousAt_const
    obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff.1 (hc.norm.eventually_lt_const
      (show _ < μ * m i by simp [linearPart]; exact mul_pos hμ (hm i)))
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hη),
      eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds ((X.isRadius' i).pos p))]
      with ε h1 h2
    refine ⟨h2, fun x hx w => ?_⟩
    have := ((fderiv ℝ (F.chartMap i) (p, x)).comp (ContinuousLinearMap.inr ℝ ℝ E4) -
      linearPart (F.chartMap i) p).le_of_opNorm_le
        (hb (show dist x 0 < η by rw [dist_zero_right]; exact hx.trans_lt h1)).le w
    simpa using this
  choose ε hε hε0 using fun i => ((hev i).and self_mem_nhdsWithin).exists
  have hr : ∀ i, IsStraightRadius (F.chartMap i) (F.chartDom i)
      fun u => ε i / X.radius i p * X.radius i u := fun i =>
    IsStraightRadius.of_le (X.isRadius' i) (X.isRadius' i)
      (fun u => mul_pos (div_pos (hε0 i) ((X.isRadius' i).pos p)) ((X.isRadius' i).pos u))
      (contDiff_const.mul (X.isRadius' i).contDiff) fun u => by
        rw [max_self]
        exact mul_le_of_le_one_left ((X.isRadius' i).pos u).le
          ((div_le_one ((X.isRadius' i).pos p)).2 (hε i).1)
  refine ⟨⟨X.width, X.isWidth', fun i u => ε i / X.radius i p * X.radius i u, hr⟩, m,
    fun i => ⟨hm i, (hA i).1, fun x hx => (hε i).2 x ?_⟩⟩
  simp only at hx
  rwa [div_mul_cancel₀ _ ((X.isRadius' i).pos p).ne'] at hx

section Tangents

open ConeSetup

variable {hE hh} {Tw : Bool → Twist ℝ} {X : ConeSetup (splitFrame hE hh) Tw}
  {hfit : ∀ b u, (Tw b).Fits u ((splitFrame hE hh).coneDir b u ⁻¹' (L b).carrier)}
  {hpole : ∀ u, (splitFrame hE hh).view.output u Pole.pole ∉ T.carrier}
  {U : ∀ b, Untwisting (Tw b) fun u => (splitFrame hE hh).coneDir b u ⁻¹' (L b).carrier}
  {z : R3 × ℝ}

/-- **Round a place an upward vector turns into nothing.** -/
private theorem exists_tangent_near {δ μ C : ℝ} {m : Bool → ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hμ : 0 < μ) (hC : ∀ x, |deriv Real.smoothTransition x| ≤ C)
    (hμ1 : μ * (8 + 8 * C) = δ / 2)
    (hcap : ∀ b u, ∀ ξ ∈ (splitFrame hE hh).coneDir b u ⁻¹' (L b).carrier, δ ≤ (ξ : E4) 3)
    (hX : ∀ i, 0 < m i ∧
      (∀ w, m i * ‖w‖ ≤ ‖linearPart ((splitFrame hE hh).chartMap i) 1 w‖) ∧
      ∀ x, ‖x‖ ≤ X.radius i 1 → ∀ w,
        ‖fderiv ℝ ((splitFrame hE hh).chartMap i) (1, x) (0, w) -
          linearPart ((splitFrame hE hh).chartMap i) 1 w‖ ≤ μ * m i * ‖w‖)
    (hzd : (1, z) ∈ (X.untwisted hfit hpole U).dom)
    (hzS : (X.untwisted hfit hpole U).toFun (1, z) ∈ E.surface.carrier) {i : Bool}
    (hi : X.IsNear i ((1 : ℝ), z)) :
    ∃ w : R3 × ℝ, w.2 ≠ 0 ∧ fderiv ℝ (X.untwisted hfit hpole U).toFun (1, z) (0, w) = 0 := by
  set Ψ := X.untwisted hfit hpole U
  have hoff : IsOff (splitFrame hE hh) ((1 : ℝ), z) := (X.mem_untwisted_iff hfit hpole U _).1 hzd
  have hval : ∀ z', IsOff (splitFrame hE hh) ((1 : ℝ), z') → Ψ.toFun (1, z') = X.plainMap (1, z') :=
    fun z' => X.untwisted_toFun hfit hpole U (q := (1, z')) le_rfl
  have hoffn : ∀ᶠ z' in 𝓝 z, IsOff (splitFrame hE hh) ((1 : ℝ), z') :=
    eventually_all.2 fun i => continuousAt_id.eventually_ne (hoff i)
  set v := offset (splitFrame hE hh) i ((1 : ℝ), z)
  set S := straight ((splitFrame hE hh).chartMap i) (X.radius i) ((1 : ℝ), v)
  have hS4 : ‖S‖ < 1 / 4 := (X.isRadius' i).norm_straight_lt (le_of_lt hi)
  have hS0 : S ≠ 0 := (X.isRadius' i).straight_ne_zero ((splitFrame hE hh).isOpen_chartDom i)
    ((splitFrame hE hh).contDiffOn_chartMap i) (le_of_lt hi) (offset_ne_zero (hoff i))
    ((splitFrame hE hh).chartMap_zero i 1)
  have hr4 : ‖(1 / 4 : ℝ) • S‖ < 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  rw [hval z hoff, X.plainMap_of_near hi, splitFrame_coord_of_le hE hh i 1
    (by linarith), mem_carrier_collapse_iff hE hh X.isWidth'] at hzS
  rotate_left
  · refine (norm_add_le _ _).trans ?_
    rw [norm_splitCentre]
    linarith
  · intro b e'
    have := eq_of_splitCentre_add (b := b) (i := i) le_rfl
      (p := splitCentre b) (show 0 < ⟪splitCentre b, splitCentre b⟫ by
        rw [inner_splitCentre_self]; norm_num) hr4 (by rw [zero_smul, add_zero]; exact e'.symm)
    subst this
    simp at e'
    exact hS0 e'
  obtain ⟨b, p, hp, s, hs, hsp⟩ := hzS
  obtain rfl := eq_of_splitCentre_add hs.le (hE.2.1 b p hp) hr4 hsp.symm
  have hSp : S = (4 * s) • (p : E4) := by
    rw [mul_smul, ← add_left_cancel hsp, smul_smul]
    norm_num
    rfl
  obtain ⟨w, hw, hwS⟩ := (X.isRadius' b).exists_upward_tangent
    ((splitFrame hE hh).isOpen_chartDom b) ((splitFrame hE hh).contDiffOn_chartMap b)
    ((splitFrame hE hh).chartMap_zero b 1) (hX b).1 hμ.le (hX b).2.1 (hX b).2.2 hC hδ1
    (by nlinarith) (by linarith) hi (offset_ne_zero (hoff b)) fun v' hv' => by
      have hv0 : v' ≠ 0 := fun h0 => hS0 (by
        show straight _ _ _ = 0
        rw [← hv', h0, map_zero])
      set ξ : S3 := ⟨‖v'‖⁻¹ • v', mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hv0)⟩
      have hξ : (splitFrame hE hh).coneDir b 1 ξ = p := Subtype.ext (by
        rw [coneDir_splitFrame_coe, ← (splitFrame hE hh).linearPart_chartMap]
        show ‖linearPart ((splitFrame hE hh).chartMap b) 1 (‖v'‖⁻¹ • v')‖⁻¹ •
          linearPart ((splitFrame hE hh).chartMap b) 1 (‖v'‖⁻¹ • v') = (p : E4)
        rw [map_smul, hv', show straight _ _ _ = _ from hSp, smul_smul (‖v'‖⁻¹),
          norm_smul, mem_sphere_zero_iff_norm.1 p.2, mul_one,
          Real.norm_of_nonneg (by positivity), smul_smul, inv_mul_cancel₀ (by positivity),
          one_smul])
      have := hcap b 1 ξ (show (splitFrame hE hh).coneDir b 1 ξ ∈ _ from hξ.symm ▸ hp)
      simp only [ξ, PiLp.smul_apply, smul_eq_mul] at this
      rwa [← div_eq_inv_mul, le_div_iff₀ (norm_pos_iff.2 hv0)] at this
  refine ⟨spaceTime w, by simpa [spaceTime_apply] using hw.ne', ?_⟩
  have hline : HasDerivAt (fun σ : ℝ => z + σ • spaceTime w) (spaceTime w) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const (spaceTime w)).const_add z).congr_deriv (one_smul ℝ _)
  have hΨd : HasDerivAt (fun σ : ℝ => Ψ.toFun (1, z + σ • spaceTime w))
      (fderiv ℝ Ψ.toFun (1, z) (0, spaceTime w)) 0 := by
    exact ((Ψ.contDiffOn'.contDiffAt (Ψ.isOpen_dom'.mem_nhds hzd)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_const 0 (1 : ℝ)).prodMk hline) (by simp)
  have hSd : HasDerivAt
      (fun σ : ℝ => straight ((splitFrame hE hh).chartMap b) (X.radius b) (1, v + σ • w)) S 0 := by
    have h1 : HasFDerivAt (fun x => straight ((splitFrame hE hh).chartMap b) (X.radius b) (1, x))
        (fderiv ℝ (fun x => straight ((splitFrame hE hh).chartMap b) (X.radius b) (1, x)) v) v :=
      (((X.isRadius' b).contDiffAt_straight ((splitFrame hE hh).isOpen_chartDom b)
        ((splitFrame hE hh).contDiffOn_chartMap b)
        hi ((splitFrame hE hh).mem_chartDom_zero b)).differentiableAt (by simp) |>.comp
          (f := fun x => ((1 : ℝ), x)) _
            ((differentiableAt_const _).prodMk differentiableAt_id)).hasFDerivAt
    exact (h1.comp_hasDerivAt_of_eq 0 ((((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add
      v).congr_deriv (one_smul ℝ w)) (by simp)).congr_deriv hwS
  have hdir : HasDerivAt (fun σ : ℝ => splitCentre b + (1 / 4 : ℝ) •
      (‖straight ((splitFrame hE hh).chartMap b) (X.radius b) (1, v + σ • w)‖⁻¹ •
        straight ((splitFrame hE hh).chartMap b) (X.radius b) (1, v + σ • w))) 0 0 := by
    set f := fun σ : ℝ => straight ((splitFrame hE hh).chartMap b) (X.radius b) (1, v + σ • w)
    have f0 : f 0 = S := by simp [f, S]
    have hn : HasDerivAt (fun σ => ‖f σ‖) ‖S‖ 0 :=
      ((hasFDerivAt_norm_of_ne hS0).comp_hasDerivAt_of_eq 0 hSd f0.symm).congr_deriv (by
        simp
        field_simp)
    refine ((((hn.fun_inv (by rw [f0]; exact norm_ne_zero_iff.2 hS0)).fun_smul hSd).const_smul
      (1 / 4 : ℝ)).const_add _).congr_deriv ?_
    rw [f0]
    match_scalars
    field_simp
    ring
  have hoffc : ∀ᶠ σ : ℝ in 𝓝 0, IsOff (splitFrame hE hh) ((1 : ℝ), z + σ • spaceTime w) :=
    (hline.continuousAt.tendsto.eventually (by simpa using hoffn) :)
  have hnearc : ∀ᶠ σ : ℝ in 𝓝 0, X.IsNear b ((1 : ℝ), z + σ • spaceTime w) :=
    (continuousAt_const.prodMk hline.continuousAt).preimage_mem_nhds
      ((X.isOpen_isNear b).mem_nhds (by simpa using hi))
  have heq : (fun σ : ℝ => Ψ.toFun (1, z + σ • spaceTime w)) =ᶠ[𝓝 0] fun σ =>
      splitCentre b + (1 / 4 : ℝ) •
        (‖straight ((splitFrame hE hh).chartMap b) (X.radius b) (1, v + σ • w)‖⁻¹ •
          straight ((splitFrame hE hh).chartMap b) (X.radius b) (1, v + σ • w)) := by
    filter_upwards [hoffc, hnearc] with σ h1 h2
    have hlt := (X.isRadius' b).norm_straight_lt (le_of_lt h2)
    have ev : offset (splitFrame hE hh) b ((1 : ℝ), z + σ • spaceTime w) = v + σ • w := by
      simp only [v, offset]
      rw [show z + σ • spaceTime w - (splitFrame hE hh).place b 1 =
          (z - (splitFrame hE hh).place b 1) + σ • spaceTime w by abel,
        map_add, map_smul, ContinuousLinearEquiv.symm_apply_apply]
    rw [hval _ h1, X.plainMap_of_near h2,
      X.isWidth'.collapse_eq (X.isWidth'.coord_mem (by linarith [X.isWidth'.pos 1])),
      (splitFrame hE hh).coordInv_coord b ((splitFrame hE hh).mem_source' b 1 _ (by linarith)),
      radialPush_of_le (X.isWidth'.pos 1) (by linarith), ev,
      splitFrame_coord_of_le hE hh b 1]
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  exact hΨd.unique (hdir.congr_of_eventuallyEq heq)

/-- **Away from the places the rays of the surface are not horizontal.** -/
private theorem exists_tangent_far {b₀ : ℝ} (hb : 4 * ((1 - h) / (1 + h)) ≤ b₀)
    (hL : ∀ b, ∀ p ∈ (L b).carrier, b₀ ≤ ⟪splitCentre b, (p : E4)⟫)
    (hzd : (1, z) ∈ (X.untwisted hfit hpole U).dom)
    (hzS : (X.untwisted hfit hpole U).toFun (1, z) ∈ E.surface.carrier)
    (hn : ¬ ∃ i, X.IsNear i ((1 : ℝ), z)) {V : Set E4} {g : E4 → ℝ × ℝ}
    (hg : IsSurfaceEquation E.surface (diagramRegion E) V g)
    (hV : (X.untwisted hfit hpole U).toFun (1, z) ∈ V) :
    ∃ w : R3 × ℝ, w.2 ≠ 0 ∧ fderiv ℝ g ((X.untwisted hfit hpole U).toFun (1, z))
      (fderiv ℝ (X.untwisted hfit hpole U).toFun (1, z) (0, w)) = 0 := by
  set Ψ := X.untwisted hfit hpole U
  have hoff : IsOff (splitFrame hE hh) ((1 : ℝ), z) := (X.mem_untwisted_iff hfit hpole U _).1 hzd
  have hval : ∀ z', IsOff (splitFrame hE hh) ((1 : ℝ), z') → Ψ.toFun (1, z') = X.plainMap (1, z') :=
    fun z' => X.untwisted_toFun hfit hpole U (q := (1, z')) le_rfl
  have hoffn : ∀ᶠ z' in 𝓝 z, IsOff (splitFrame hE hh) ((1 : ℝ), z') :=
    eventually_all.2 fun i => continuousAt_id.eventually_ne (hoff i)
  have hfar := X.eventually_far (not_exists.1 hn)
  have hfar' : ∀ᶠ z' in 𝓝 z, ∀ i,
      3 * X.radius i (1 : ℝ) ≤ 4 * ‖offset (splitFrame hE hh) i ((1 : ℝ), z')‖ :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hfar
  have hzval := hval z hoff
  rw [X.plainMap_of_far (hfar'.self_of_nhds)] at hzval
  rcases le_or_gt 0 z.2 with hz | hz
  · refine ⟨(0, 1), one_ne_zero, Ψ.fderiv_equation_eq_zero hzd hg hV
      (γ := fun σ : ℝ => (z.1, z.2 + σ)) ?_ (by simp) ?_⟩
    · exact ((hasDerivWithinAt_const 0 _ z.1).prodMk
        ((hasDerivWithinAt_id 0 _).const_add z.2))
    · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 ≤ σ)
      have hoff' : IsOff (splitFrame hE hh) ((1 : ℝ), (z.1, z.2 + σ)) := fun i e => by
        have := ((splitFrame hE hh).place_spec i 1).1
        rw [← show (z.1, z.2 + σ) = (splitFrame hE hh).place i 1 from e] at this
        simp only at this
        linarith
      have hnear : ∀ i, ¬ X.IsNear i ((1 : ℝ), (z.1, z.2 + σ)) := fun i hi => by
        have := X.isWidth'.norm_lt (X.view_of_near hi).1
        rw [(splitFrame hE hh).view.norm_eq_one 1 (z := (z.1, z.2 + σ))
          (by simp only; linarith)] at this
        exact lt_irrefl _ this
      rw [hval _ hoff', X.plainMap_of_far ((X.eventually_far hnear).self_of_nhds),
        (splitFrame hE hh).view.top' 1 (z.1, z.2 + σ) (by simp only; linarith),
        ← (splitFrame hE hh).view.top' 1 z hz, ← hzval]
      exact hzS
  · set y := (splitFrame hE hh).view.toFun ((1 : ℝ), z)
    have hy : ‖y‖ < 1 := (splitFrame hE hh).view.norm_lt' 1 z hz
    have hyc : ∀ b, y ≠ splitCentre b := fun b e => hoff b (by
      show z = (splitFrame hE hh).place b 1
      rw [BallFrame.place, splitFrame_middle, ← e]
      exact ((splitFrame hE hh).view.place_apply' 1 z hz).symm)
    rw [hzval, mem_carrier_collapse_iff hE hh X.isWidth' 1 hy.le hyc] at hzS
    obtain ⟨b, p, hp, s, hs, hsp⟩ := hzS
    obtain ⟨w, hw, hwd⟩ := exists_hasDerivAt_splitPlace hE hh hb b 1
      (mem_sphere_zero_iff_norm.1 p.2) (hL b p hp) hs.le (hsp ▸ hy)
    set γ := fun σ : ℝ => (splitFrame hE hh).view.place (1, splitCentre b + (s + σ) • (p : E4))
    have hγ : HasDerivAt γ w 0 :=
      (hwd.scomp_of_eq (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add s) (add_zero s).symm
        ).congr_deriv (one_smul ℝ w)
    have hγ0 : γ 0 = z := by
      simp only [γ, add_zero, ← hsp]
      exact (splitFrame hE hh).view.place_apply' 1 z hz
    refine ⟨w, hw.ne', Ψ.fderiv_equation_eq_zero hzd hg hV hγ.hasDerivWithinAt hγ0
      (eventually_nhdsWithin_of_eventually_nhds ?_)⟩
    have hγc : Tendsto γ (𝓝 0) (𝓝 z) := hγ0 ▸ hγ.continuousAt.tendsto
    have hcont : Continuous fun σ : ℝ => ‖splitCentre b + (s + σ) • (p : E4)‖ := by fun_prop
    filter_upwards [hγc.eventually hoffn, hγc.eventually hfar',
      hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa [← hsp] using hy)),
      eventually_gt_nhds (neg_lt_zero.2 hs)] with σ h1 h2 h3 h4
    rw [hval _ h1, X.plainMap_of_far h2, ((splitFrame hE hh).view.place_spec' 1 _ h3).2,
      mem_carrier_collapse_iff hE hh X.isWidth' 1 (le_of_lt h3) fun c e => ?_]
    · exact ⟨b, p, hp, s + σ, by linarith, rfl⟩
    · obtain rfl := eq_of_splitCentre_add (r := (0 : E4)) (s := s + σ) (by linarith) (hE.2.1 b p hp)
        (by simp) (by rw [add_zero]; exact e)
      rw [add_eq_left, smul_eq_zero] at e
      rcases e with e | e
      · linarith
      · have := mem_sphere_zero_iff_norm.1 p.2
        simp [e] at this

end Tangents

/-- **A split diagram has a reading with the standard value and only regular heights at the
parameter `1`.** -/
theorem exists_regular_reading (hE : E.IsSplit) :
    ∃ Ψ : Reading ℝ E, (Ψ.centre false 1).2 = (Ψ.centre true 1).2 ∧
      (∀ J t, (1, t) ∈ (Ψ.toConed.toCapped.family J).dom →
        (Ψ.toConed.toCapped.family J).IsRegular (1, t)) ∧
      ∀ {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) (Bp : BallProduct A)
        {d : Bool → ℤ} {m : ℤ} (e : ∑ i, d i = m),
        Ψ.sphereValue B Bp 0 e = standardValue E B Bp e := by
  have hmin : ∀ b, ∃ a : ℝ, 0 < a ∧ ∀ p ∈ (L b).carrier, a ≤ ⟪splitCentre b, (p : E4)⟫ := fun b =>
    IsCompact.exists_forall_le' (ShiftedTheory.isCompact_carrier (L b))
      (continuous_const.inner continuous_subtype_val).continuousOn fun p hp => hE.2.1 b p hp
  choose a ha hle using hmin
  set b₀ := min 1 (min (a false) (a true))
  have hb0 : 0 < b₀ := lt_min one_pos (lt_min (ha _) (ha _))
  have hL : ∀ b, ∀ p ∈ (L b).carrier, b₀ ≤ ⟪splitCentre b, (p : E4)⟫ := fun b p hp =>
    le_trans (by cases b <;> simp [b₀]) (hle b p hp)
  set r := b₀ / 4
  set h := (1 - r) / (1 + r)
  have hr : 0 < r := div_pos hb0 four_pos
  have hr1 : r < 1 := by
    have : b₀ ≤ 1 := min_le_left _ _
    show b₀ / 4 < 1
    linarith
  have hh : h ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one, abs_lt, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
    constructor <;> linarith
  have hb : 4 * ((1 - h) / (1 + h)) ≤ b₀ := by
    refine le_of_eq ?_
    simp only [h, r]
    field_simp
    ring
  obtain ⟨δ, hδ, hδ1, hcap⟩ := exists_splitCap hE hh hb hL
  set F := splitFrame hE hh
  choose Tw hfit hU using fun b => exists_untwisting hδ hδ1
    (C := fun u => F.coneDir b u ⁻¹' (L b).carrier) (hcap b)
  set U := fun b => (hU b).some
  obtain ⟨C, hC0, hC⟩ := Port.exists_bound_deriv_smoothTransition
  set μ := δ / (2 * (8 + 8 * C))
  have hμ : 0 < μ := div_pos hδ (by positivity)
  have hμ1 : μ * (8 + 8 * C) = δ / 2 := by simp only [μ]; field_simp
  obtain ⟨X, m, hX⟩ := exists_coneSetup_near F Tw 1 hμ
  have hpole := splitFrame_pole_notMem hE hh
  refine ⟨X.untwisted hfit hpole U, ?_, ?_, fun {k} _ {A} B Bp {d} {n} e => ?_⟩
  · rw [X.centre_untwisted]
    exact splitFrame_place_snd hE hh 1
  · intro J t hd
    refine Reading.isRegular_of_tangent _ hd fun z _ hzd hzS V g hg hV => ?_
    by_cases hn : ∃ i, X.IsNear i ((1 : ℝ), z)
    · obtain ⟨i, hi⟩ := hn
      obtain ⟨w, hw, hw0⟩ := exists_tangent_near hδ hδ1 hμ hC hμ1 hcap hX hzd hzS hi
      exact ⟨w, hw, by rw [hw0, map_zero]⟩
    · exact exists_tangent_far hb hL hzd hzS hn hg hV
  · rw [X.sphereValue_untwisted, BallFrame.sphereValue_toReading]
    exact frameValue_frameOf E B Bp e _ _ _ _

end Lasagna.GlTwo

end
