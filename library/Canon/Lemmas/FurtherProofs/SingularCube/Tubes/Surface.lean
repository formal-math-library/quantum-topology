/-
The surface of a tube between two strands of a link.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.GrowingRegions
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SaddlePlane
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.StillTubes

/-!
# The surface of a tube

Two strands of a link are joined by a band and separated again.  The surface of this motion leads
from the link to itself.  It has no closed components, since the square of the time has no local
maximum on it.

## Main result

* `FurtherProofs.SingularCube.IsBand.isSurface_tubeSurface`
-/

open Set Filter Function Manifold Metric
open Real (smoothTransition)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-! ### The function of a band -/

/-- Short steps in one direction. -/
private theorem tendsto_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z v : E) :
    Tendsto (fun δ : ℝ => z + δ • v) (𝓝[>] 0) (𝓝 z) := by
  have h : Continuous fun δ : ℝ => z + δ • v := by fun_prop
  exact (h.tendsto' 0 z (by simp)).mono_left nhdsWithin_le_nhds

/-- The zeros of the function of a band are not local maxima. -/
private theorem not_eventually_bandEquation_le {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
    (hz : bandEquation c z = 0) : ¬∀ᶠ w in 𝓝 z, bandEquation c w ≤ 0 := by
  intro h
  let r (w : ℂ) : ℝ := 2 * c * (smoothTransition (2 - (2 * w.re - 1) ^ 2 * (1 + w.im ^ 2)) *
    smoothTransition (9 - w.im ^ 2))
  have hr (w : ℂ) : 0 ≤ r w := mul_nonneg (by positivity)
    (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))
  have hF (w : ℂ) : bandEquation c w = 4 * (w.re * (w.re - 1)) * (1 + w.im ^ 2) + r w := by
    rw [← mul_assoc]
    rfl
  have hy : 0 < 1 + z.im ^ 2 := by positivity
  by_cases h0 : z.re * (z.re - 1) < 0 ∧ z.im ≠ 0
  · obtain ⟨δ, h1, hδ, hδ'⟩ := (((tendsto_add_smul z (-z.im * Complex.I)).eventually h).and
      (Ioo_mem_nhdsGT one_pos)).exists
    have h2 : (z + δ • (-z.im * Complex.I)).re = z.re := by simp
    have h3 : (z + δ • (-z.im * Complex.I)).im = (1 - δ) * z.im := by
      simp
      ring
    have h4 : ((1 - δ) * z.im) ^ 2 < z.im ^ 2 := by
      rw [mul_pow]
      exact mul_lt_of_lt_one_left (by positivity [h0.2]) (by nlinarith)
    have h5 : r z ≤ r (z + δ • (-z.im * Complex.I)) := by
      simp only [r, h2, h3]
      refine mul_le_mul_of_nonneg_left (mul_le_mul (smoothTransition.monotone ?_)
        (smoothTransition.monotone (by linarith)) (smoothTransition.nonneg _)
        (smoothTransition.nonneg _)) (by positivity)
      nlinarith [sq_nonneg (2 * z.re - 1)]
    rw [hF] at hz h1
    rw [h2, h3] at h1
    nlinarith [h0.1]
  · have h1 : ∀ᶠ w in 𝓝 z, r z ≤ r w := by
      rcases lt_or_ge (z.re * (z.re - 1)) 0 with h1 | h1
      · have hz0 : z.im = 0 := not_not.1 fun h2 => h0 ⟨h1, h2⟩
        have h2 : Continuous fun w : ℂ => 2 - (2 * w.re - 1) ^ 2 * (1 + w.im ^ 2) := by fun_prop
        have h3 : Continuous fun w : ℂ => 9 - w.im ^ 2 := by fun_prop
        filter_upwards [(h2.tendsto z).eventually_const_lt (u := 1) (by rw [hz0]; nlinarith),
          (h3.tendsto z).eventually_const_lt (u := 1) (by rw [hz0]; norm_num)] with w h4 h5
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [smoothTransition.one_of_one_le h4.le, smoothTransition.one_of_one_le h5.le]
        exact mul_le_mul (smoothTransition.le_one _) (smoothTransition.le_one _)
          (smoothTransition.nonneg _) zero_le_one
      · rw [hF] at hz
        have h2 : r z = 0 := by nlinarith [hr z, mul_nonneg h1 hy.le]
        exact .of_forall fun w => h2 ▸ hr w
    obtain ⟨δ, ⟨h2, h3⟩, ⟨h4, h5⟩, hδ⟩ := (((tendsto_add_smul z 1).eventually (h.and h1)).and
      (((tendsto_add_smul z (-1)).eventually (h.and h1)).and eventually_mem_nhdsWithin)).exists
    have h6 := mul_pos (mul_pos hδ hδ) hy
    rw [hF] at hz h2 h4
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.neg_re,
      Complex.neg_im, Complex.one_re, Complex.one_im, smul_eq_mul, mul_neg, mul_one, mul_zero,
      neg_zero, add_zero] at h2 h4
    linarith

/-- The surface of a tube continues at each time. -/
private theorem frequently_bandEquation_eq_zero {t : ℝ} {z : ℂ}
    (h : bandEquation (smoothTransition (4 - t ^ 2)) z = 0) : ∃ᶠ x : ℝ × ℂ in 𝓝 (t, z),
      t ^ 2 < x.1 ^ 2 ∧ bandEquation (smoothTransition (4 - x.1 ^ 2)) x.2 = 0 := by
  intro hn
  obtain ⟨r, hr, hB⟩ := eventually_nhds_iff_ball.1 hn
  have hS := smoothTransition.continuous
  have hF : Continuous fun x : ℝ × ℂ => bandEquation (smoothTransition (4 - x.1 ^ 2)) x.2 := by
    unfold bandEquation
    fun_prop
  obtain ⟨w, hw, hw'⟩ : ∃ w ∈ ball z r, 0 < bandEquation (smoothTransition (4 - t ^ 2)) w := by
    by_contra! h1
    exact not_eventually_bandEquation_le (smoothTransition.nonneg _) h
      (eventually_of_mem (ball_mem_nhds z hr) h1)
  obtain ⟨s, hs, h1, h2⟩ : ∃ s ∈ ball t r, t ^ 2 < s ^ 2 ∧
      0 < bandEquation (smoothTransition (4 - s ^ 2)) w := by
    by_contra! h1
    have h2 : ∀ᶠ s in 𝓝 t, s ^ 2 ≤ t ^ 2 := by
      filter_upwards [ball_mem_nhds t hr, ((hF.comp (Continuous.prodMk_left w)).tendsto
        t).eventually_const_lt hw'] with s h3 h4 using not_lt.1 fun h5 => (h1 s h3 h5).not_gt h4
    obtain ⟨δ, ⟨h3, h4⟩, hδ⟩ := ((((tendsto_add_smul t 1).eventually h2).and
      ((tendsto_add_smul t (-1)).eventually h2)).and eventually_mem_nhdsWithin).exists
    have h5 : 0 < δ * δ := mul_pos hδ hδ
    simp only [smul_eq_mul] at h3 h4
    linarith
  have h3 : bandEquation (smoothTransition (4 - s ^ 2)) z ≤ 0 := by
    have h4 := mul_le_mul_of_nonneg_right (smoothTransition.monotone
      (by linarith : 4 - s ^ 2 ≤ 4 - t ^ 2)) (mul_nonneg (smoothTransition.nonneg
        (2 - (2 * z.re - 1) ^ 2 * (1 + z.im ^ 2))) (smoothTransition.nonneg (9 - z.im ^ 2)))
    rw [bandEquation] at h ⊢
    linarith
  obtain ⟨u, hu, hu'⟩ := (convex_ball z r).isPreconnected.intermediate_value (mem_ball_self hr) hw
    (hF.comp (Continuous.prodMk_right s)).continuousOn ⟨h3, h2.le⟩
  exact hB (s, u) (ball_prod_same t z r ▸ ⟨hs, hu⟩) ⟨h1, hu'⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {U L₀ L : Set Y} {β : ℂ × ℝ → Y}

/-- The surface of a tube in the chart. -/
theorem IsBand.mem_tubeSurface_iff (h : IsBand U L β) {q : ℂ × ℝ} (hq : q.1 ∈ bandRegion)
    (hq' : |q.2| < 1 / 2) (t : ℝ) : (t, β q) ∈ tubeSurface β L ↔
      bandEquation (smoothTransition (4 - t ^ 2)) q.1 = 0 ∧ q.2 = 0 := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨z, -, hz, h1⟩)
    · exact (h2 ⟨q, ⟨hq, ((h.mem_iff hq hq').1 h1).2⟩, rfl⟩).elim
    · obtain rfl := h.injective hz
      exact ⟨h1, rfl⟩
  · exact fun h1 => .inr ⟨q.1, hq, congrArg β (Prod.ext rfl h1.2.symm), h1.1⟩

/-- The surface of a tube stands still off a compact set. -/
theorem IsBand.mem_tubeSurface_iff_of_notMem (h : IsBand U L β) {y : Y}
    (hy : y ∉ β '' (bandCore ×ˢ {0})) (t : ℝ) : (t, y) ∈ tubeSurface β L ↔ y ∈ L := by
  by_cases hb : y ∈ β '' (bandRegion ×ˢ {0})
  · obtain ⟨⟨z, r⟩, ⟨hz, hr⟩, rfl⟩ := hb
    obtain rfl : r = 0 := hr
    rw [h.mem_tubeSurface_iff hz (by simp), h.mem_iff hz (by simp), bandEquation_eq_zero_iff
      (smoothTransition.nonneg (4 - t ^ 2)) fun hz' => hy ⟨(z, 0), ⟨hz', rfl⟩, rfl⟩]
  · exact ⟨fun h1 => h1.elim And.left fun ⟨z, hz, hzy, _⟩ => (hb ⟨(z, 0), ⟨hz, rfl⟩, hzy⟩).elim,
      fun h1 => .inl ⟨h1, hb⟩⟩

/-- **The surface of a tube** leads from the link to itself. -/
theorem IsBand.isSurface_tubeSurface [T2Space Y] (h : IsBand U L β) (hL : IsLink U L₀ L) :
    IsSurface U L₀ (tubeSurface β L) (-3) 3 L L := by
  have hβ : Continuous β := h.isLocalDiffeomorph.contMDiff.continuous
  have hK : IsClosed (β '' (bandCore ×ˢ {0})) :=
    (((isCompact_Icc.reProdIm isCompact_Icc).prod isCompact_singleton).image hβ).isClosed
  have hbr : bandCore ⊆ bandRegion := fun z hz =>
    ⟨Icc_subset_Ioo (by norm_num) (by norm_num) hz.1,
      Icc_subset_Ioo (by norm_num) (by norm_num) hz.2⟩
  have hR : IsOpen bandRegion := isOpen_Ioo.reProdIm isOpen_Ioo
  have hend {t : ℝ} (ht : 4 ≤ t ^ 2) (y : Y) : (t, y) ∈ tubeSurface β L ↔ y ∈ L := by
    by_cases hy : y ∈ β '' (bandCore ×ˢ {0})
    · obtain ⟨⟨z, r⟩, ⟨hz, hr⟩, rfl⟩ := hy
      obtain rfl : r = 0 := hr
      have h1 : 1 + z.im ^ 2 ≠ 0 := by positivity
      rw [h.mem_tubeSurface_iff (hbr hz) (by simp), h.mem_iff (hbr hz) (by simp),
        smoothTransition.zero_of_nonpos (by linarith)]
      simp [bandEquation, h1, sub_eq_zero]
    · exact h.mem_tubeSurface_iff_of_notMem hy t
  refine ⟨by norm_num, fun {p} _ => ?_, fun {p} _ hp => ?_, ?_, ?_, fun {A} hA hA' hAD => ?_⟩
  · by_cases hp : p.2 ∈ β '' (bandCore ×ˢ {0})
    · obtain ⟨t, y⟩ := p
      obtain ⟨⟨z, r⟩, ⟨hz, hr⟩, rfl⟩ := hp
      obtain rfl : r = 0 := hr
      obtain ⟨e, he⟩ := exists_isSaddlePlane
      have he0 (t : ℝ) (z : ℂ) :
          tubeFamily e 0 (t, z) = bandEquation (smoothTransition (4 - t ^ 2)) z := by
        rw [tubeFamily, sub_zero, one_mul, zero_mul, add_zero]
      refine (h.toIsChartOff.isSubmanifoldAt (F := tubeFamily e 0)
        (D := {p | ∃ z, β (z, 0) = p.2 ∧ tubeFamily e 0 (p.1, z) = 0})
        ((contDiff_tubeFamily he.contDiff).comp (contDiff_prodMk_right 0)) (fun t q => ⟨?_,
          fun hq => ⟨q.1, congrArg β (Prod.ext rfl hq.2.symm), hq.1⟩⟩)
        (he.fderiv_ne_zero (left_mem_Icc.2 zero_le_one))).congr ?_
      · rintro ⟨w, hw, h1⟩
        obtain rfl := h.injective hw
        exact ⟨h1, rfl⟩
      · filter_upwards [continuousAt_snd.eventually ((h.isLocalDiffeomorph.isOpenMap _
          (hR.prod (isOpen_Ioo (a := -(1 / 2 : ℝ)) (b := 1 / 2)))).mem_nhds ⟨(z, 0), ⟨hbr hz,
            by norm_num⟩, rfl⟩)]
        rintro ⟨s, _⟩ ⟨q, ⟨hq, hq'⟩, rfl⟩
        rw [h.mem_tubeSurface_iff hq (abs_lt.2 hq')]
        constructor
        · rintro ⟨w, hw, h1⟩
          obtain rfl := h.injective hw
          exact ⟨he0 s w ▸ h1, rfl⟩
        · exact fun h1 => ⟨q.1, congrArg β (Prod.ext rfl h1.2.symm), (he0 s q.1).trans h1.1⟩
    · exact (hL.isSubmanifoldAt p.2).of_snd ((continuousAt_snd.eventually
        (hK.isOpen_compl.mem_nhds hp)).mono fun q hq => h.mem_tubeSurface_iff_of_notMem hq q.1)
  · exact (h.mem_tubeSurface_iff_of_notMem (fun h1 => h.disjoint.le_bot
      ⟨image_subset_range _ _ h1, hp⟩) p.1).trans (hL.mem_iff hp)
  · filter_upwards [gt_mem_nhds (by norm_num : (-3 : ℝ) < -2)] with t ht using
      hend (by nlinarith)
  · filter_upwards [lt_mem_nhds (by norm_num : (2 : ℝ) < 3)] with t ht using hend (by nlinarith)
  have hN {p : ℝ × Y} (hp : p ∈ A) : ∀ᶠ q in 𝓝 p, q ∈ tubeSurface β L → q ∈ A := by
    filter_upwards [hA'.isOpen_compl.mem_nhds fun h1 => h1.2 hp, continuousAt_fst.eventually
      (Icc_mem_nhds (hAD hp).2.1.1 (hAD hp).2.1.2)] with q h1 h2 h3
    exact by_contra fun h4 => h1 ⟨⟨h3, h2, trivial⟩, h4⟩
  have hAK {p : ℝ × Y} (hp : p ∈ A) : p.2 ∈ β '' (bandCore ×ˢ {0}) := by
    by_contra h1
    have hc : Continuous fun t : ℝ => (t, p.2) := by fun_prop
    obtain ⟨t, ht, ht'⟩ := (isCompact_Icc.of_isClosed_subset (hA.preimage hc)
      fun t ht => Ioo_subset_Icc_self (hAD ht).2.1).exists_isGreatest ⟨p.1, hp⟩
    obtain ⟨s, h2, h3⟩ := (((hc.continuousAt.eventually (hN ht)).filter_mono
      nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Ioi t))).exists
    exact (ht' (h2 ((h.mem_tubeSurface_iff_of_notMem h1 s).2
      ((h.mem_tubeSurface_iff_of_notMem h1 p.1).1 (hAD hp).1)))).not_gt h3
  have hg : Continuous fun x : ℝ × ℂ => (x.1, β (x.2, 0)) := by fun_prop
  have hAC {x : ℝ × ℂ} (hx : (x.1, β (x.2, 0)) ∈ A) : x.2 ∈ bandCore := by
    obtain ⟨q, hq, hqx⟩ := hAK hx
    obtain rfl := h.injective hqx
    exact hq.1
  have hB := (isCompact_Icc.prod (isCompact_Icc.reProdIm isCompact_Icc)).of_isClosed_subset
    (hA.preimage hg) fun x hx => ⟨Ioo_subset_Icc_self (hAD hx).2.1, hAC hx⟩
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨⟨z, r⟩, ⟨-, hr⟩, hzp⟩ := hAK hp
  obtain rfl : r = 0 := hr
  obtain ⟨x, hx, hmax⟩ := hB.exists_isMaxOn ⟨(p.1, z), by rwa [mem_preimage, hzp]⟩
    (continuous_fst.pow 2).continuousOn
  obtain ⟨y, ⟨h1, h2⟩, h3, h4⟩ := ((frequently_bandEquation_eq_zero ((h.mem_tubeSurface_iff
    (hbr (hAC hx)) (by simp) x.1).1 (hAD hx).1).1).and_eventually ((hg.continuousAt.eventually
      (hN hx)).and (continuousAt_snd.eventually (hR.eventually_mem (hbr (hAC hx)))))).exists
  exact (hmax (h3 ((h.mem_tubeSurface_iff h4 (by simp) y.1).2 ⟨h2, rfl⟩))).not_gt h1

end FurtherProofs.SingularCube
