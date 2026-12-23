/-
A function on the product of two planes, the second coordinate far out, with a torus less a point
as its zero set.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.GaugeInversion
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.TorusTube

/-!
# A sheet with a handle

The product of two planes, with a point at infinity, is mapped to the second plane, with a point at
infinity, by the normal coordinate of a tube about a torus.  The inversion in a point of the torus
makes this a function which is the second coordinate far out, up to a positive factor.  Its zero set
is the first plane with a handle.

## Main definitions

* `HandleCalculus.Gompf.torusChart`: the tube about the torus, the identity near a point.
* `HandleCalculus.Gompf.sheetDomain`, `HandleCalculus.Gompf.sheet`: the function, where it is
  finite.
-/

open Set Function Filter Topology Metric Complex
open scoped ContDiff Real

noncomputable section

namespace HandleCalculus.Gompf

/-- The tube about the torus, moved to be the identity near a point. -/
def torusChart (p : ℂ × ℂ) : ℂ × ℂ :=
  exists_torusTube.choose 1 (torusTube p)

theorem isSupportedFamily_torusMove :
    Manifold.IsSupportedFamily univ exists_torusTube.choose :=
  exists_torusTube.choose_spec.1

theorem contDiff_torusChart : ContDiff ℝ ∞ torusChart :=
  (isSupportedFamily_torusMove.contDiff 1).comp contDiff_torusTube

theorem torusChart_eq_iff {p q : ℂ × ℂ} : torusChart p = torusChart q ↔
    p.2 = q.2 ∧ ∃ m n : ℤ, p.1 = q.1 + 2 * π * (m + n * I) :=
  (isSupportedFamily_torusMove.bijective 1).1.eq_iff.trans torusTube_eq_iff

theorem torusChart_eventuallyEq {p : ℂ × ℂ} (hp : ‖p‖ ≤ 1) : torusChart =ᶠ[𝓝 p] id :=
  (eventually_nhdsSet_iff_forall.1 exists_torusTube.choose_spec.2) p (by simpa using hp)

theorem torusChart_eq {p : ℂ × ℂ} (hp : ‖p‖ ≤ 1) : torusChart p = p :=
  (torusChart_eventuallyEq hp).self_of_nhds

theorem det_fderiv_torusChart_pos (p : ℂ × ℂ) : 0 < (fderiv ℝ torusChart p).det := by
  have h : fderiv ℝ torusChart p = (fderiv ℝ (exists_torusTube.choose 1) (torusTube p)).comp
      (fderiv ℝ torusTube p) :=
    fderiv_comp p ((isSupportedFamily_torusMove.contDiff 1).differentiable (by simp) _)
      (contDiff_torusTube.differentiable (by simp) p)
  have h1 := isSupportedFamily_torusMove.det_fderiv_pos 1 (torusTube p)
  have h2 := det_fderiv_torusTube_pos p
  have h3 := mul_pos h1 h2
  rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp] at h3
  rw [h]
  exact h3

/-- The differential of the tube as an equivalence. -/
def torusEquiv (p : ℂ × ℂ) : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ :=
  (fderiv ℝ torusChart p).toContinuousLinearEquivOfDetNeZero (det_fderiv_torusChart_pos p).ne'

theorem hasStrictFDerivAt_torusChart (p : ℂ × ℂ) :
    HasStrictFDerivAt torusChart (torusEquiv p : ℂ × ℂ →L[ℝ] ℂ × ℂ) p :=
  contDiff_torusChart.contDiffAt.hasStrictFDerivAt (by simp)

theorem isOpenMap_torusChart : IsOpenMap torusChart :=
  isOpenMap_of_hasStrictFDerivAt_equiv hasStrictFDerivAt_torusChart

/-- The normal coordinate of the tube about the torus. -/
def torusValue (q : ℂ × ℂ) : ℂ :=
  (invFun torusChart q).2

theorem torusValue_torusChart (p : ℂ × ℂ) : torusValue (torusChart p) = p.2 :=
  (torusChart_eq_iff.1 (invFun_eq ⟨p, rfl⟩)).1

theorem torusValue_eq {p : ℂ × ℂ} (hp : ‖p‖ ≤ 1) : torusValue p = p.2 := by
  conv_lhs => rw [← torusChart_eq hp]
  exact torusValue_torusChart p

/-- The normal coordinate is smooth, and its differential is onto. -/
theorem exists_hasFDerivAt_torusValue (p : ℂ × ℂ) : ContDiffAt ℝ ∞ torusValue (torusChart p) ∧
    Surjective (fderiv ℝ torusValue (torusChart p)) := by
  have hc : ContDiffAt ℝ ∞ torusChart p := contDiff_torusChart.contDiffAt
  have hd : HasFDerivAt torusChart (torusEquiv p : ℂ × ℂ →L[ℝ] ℂ × ℂ) p :=
    (hasStrictFDerivAt_torusChart p).hasFDerivAt
  have h : ContDiffAt ℝ ∞ torusValue (torusChart p) := by
    refine (contDiff_snd.contDiffAt.comp _
      (hc.to_localInverse hd (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [(hc.hasStrictFDerivAt' hd (by simp)).eventually_right_inverse] with q hq
    conv_lhs => rw [← hq]
    exact torusValue_torusChart _
  refine ⟨h, fun v => ?_⟩
  have h1 := fderiv_comp p (h.differentiableAt (by simp)) hd.differentiableAt
  have h2 : torusValue ∘ torusChart = Prod.snd := funext torusValue_torusChart
  rw [h2, fderiv_snd] at h1
  exact ⟨fderiv ℝ torusChart p (0, v), (congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ => L (0, v)) h1).symm⟩

/-- The positive factor of the function: `1` up to `1`, and the identity from `4` on. -/
def sheetScale (t : ℝ) : ℝ :=
  1 + (t - 1) * Real.smoothTransition ((t - 1) / 3)

theorem sheetScale_eq_one {t : ℝ} (ht : t ≤ 1) : sheetScale t = 1 := by
  rw [sheetScale, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

theorem sheetScale_eq_self {t : ℝ} (ht : 4 ≤ t) : sheetScale t = t := by
  rw [sheetScale, Real.smoothTransition.one_of_one_le (by linarith), mul_one, add_sub_cancel]

theorem one_le_sheetScale (t : ℝ) : 1 ≤ sheetScale t := by
  rcases le_total t 1 with h | h
  · exact (sheetScale_eq_one h).ge
  · exact le_add_of_nonneg_right (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))

theorem contDiff_sheetScale : ContDiff ℝ ∞ sheetScale :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const 3)))

/-- The points where the function is finite. -/
def sheetDomain : Set (ℂ × ℂ) :=
  {p | p ≠ 0 ∧ invert p ∈ range torusChart}

/-- The function of a sheet with a handle. -/
def sheet (p : ℂ × ℂ) : ℂ :=
  sheetScale (gauge p) • torusValue (invert p)

theorem isOpen_sheetDomain : IsOpen sheetDomain := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hp.1,
    (contDiffAt_invert hp.1).continuousAt.preimage_mem_nhds
      (isOpenMap_torusChart.isOpen_range.mem_nhds hp.2)] with q h1 h2 using ⟨h1, h2⟩

/-- Far out the function is the second coordinate, up to a positive factor. -/
theorem mem_sheetDomain_of_one_le {p : ℂ × ℂ} (h : 1 ≤ gauge p) :
    p ∈ sheetDomain ∧ sheet p = (sheetScale (gauge p) / gauge p) • p.2 := by
  have hp : p ≠ 0 := fun hp => by simp [hp, gauge] at h; linarith
  have h1 : ‖invert p‖ ≤ 1 := by
    have h2 := norm_sq_le_gauge (invert p)
    rw [gauge_invert] at h2
    have h3 : ‖invert p‖ ^ 2 ≤ 1 := h2.trans (inv_le_one_of_one_le₀ h)
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 h3
  refine ⟨⟨hp, ⟨_, torusChart_eq h1⟩⟩, ?_⟩
  rw [sheet, torusValue_eq h1, div_eq_mul_inv, mul_smul]
  rfl

theorem sheet_eq_snd {p : ℂ × ℂ} (h : 4 ≤ gauge p) : p ∈ sheetDomain ∧ sheet p = p.2 := by
  obtain ⟨h1, h2⟩ := mem_sheetDomain_of_one_le (p := p) (by linarith)
  refine ⟨h1, ?_⟩
  rw [h2, sheetScale_eq_self h, div_self (by linarith), one_smul]

theorem contDiffAt_sheet {p : ℂ × ℂ} (hp : p ∈ sheetDomain) : ContDiffAt ℝ ∞ sheet p := by
  obtain ⟨h0, q, hq⟩ := hp
  have h := (exists_hasFDerivAt_torusValue q).1
  rw [hq] at h
  exact (contDiff_sheetScale.contDiffAt.comp p (contDiffAt_gauge h0)).smul
    (h.comp p (contDiffAt_invert h0))

/-- The points of the tube with bounded normal coordinate form a compact set. -/
theorem isCompact_image_torusChart (C : ℝ) : IsCompact (torusChart '' {p | ‖p.2‖ ≤ C}) := by
  have h : torusChart '' {p | ‖p.2‖ ≤ C} =
      torusChart '' ((Icc 0 (2 * π) ×ℂ Icc 0 (2 * π)) ×ˢ closedBall (0 : ℂ) C) := by
    refine Subset.antisymm ?_ (image_mono fun p hp => by simpa using hp.2)
    rintro _ ⟨p, hp, rfl⟩
    have hπ := Real.two_pi_pos
    have hmod : ∀ a : ℝ, a - 2 * π * ⌊a / (2 * π)⌋ ∈ Icc 0 (2 * π) := fun a => by
      have h1 := Int.floor_le (a / (2 * π))
      have h2 := (Int.lt_floor_add_one (a / (2 * π))).le
      rw [le_div_iff₀ hπ] at h1
      rw [div_le_iff₀ hπ] at h2
      constructor <;> linarith
    refine ⟨(p.1 + 2 * π * ((-⌊p.1.re / (2 * π)⌋ : ℤ) + (-⌊p.1.im / (2 * π)⌋ : ℤ) * I), p.2),
      ⟨⟨?_, ?_⟩, by simpa using hp⟩, torusChart_eq_iff.2 ⟨rfl, _, _, rfl⟩⟩
    · have := hmod p.1.re
      simpa [sub_eq_add_neg] using this
    · have := hmod p.1.im
      simpa [sub_eq_add_neg] using this
  rw [h]
  exact ((isCompact_Icc.reProdIm isCompact_Icc).prod (isCompact_closedBall 0 C)).image
    contDiff_torusChart.continuous

/-- **The function tends to infinity** at the points where it is not finite. -/
theorem eventually_lt_norm_sheet {p : ℂ × ℂ} (hp : p ∉ sheetDomain) (C : ℝ) :
    ∀ᶠ q in 𝓝 p, q ∈ sheetDomain → C < ‖sheet q‖ := by
  have hK := isCompact_image_torusChart C
  have h : ∀ᶠ q in 𝓝 p, q ≠ 0 → invert q ∉ torusChart '' {p | ‖p.2‖ ≤ C} := by
    rcases eq_or_ne p 0 with rfl | h0
    · obtain ⟨R, hR, hKR⟩ := hK.isBounded.exists_pos_norm_le
      have hg : Tendsto (fun q : ℂ × ℂ => ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) (𝓝 0) (𝓝 0) := by
        have : Continuous fun q : ℂ × ℂ => ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [hg.eventually_lt_const (show (0 : ℝ) < (2 * R ^ 2)⁻¹ by positivity)]
        with q hq h0 hm
      have h1 := gauge_le (invert q)
      have h2 := norm_fst_le (invert q)
      have h3 := norm_snd_le (invert q)
      have h4 := hKR _ hm
      have h5 : gauge (invert q) ≤ 2 * R ^ 2 := by
        have h6 : ‖(invert q).1‖ ^ 2 ≤ R ^ 2 := by gcongr; exact h2.trans h4
        have h7 : ‖(invert q).2‖ ^ 2 ≤ R ^ 2 := by gcongr; exact h3.trans h4
        linarith
      rw [gauge_invert, inv_le_comm₀ (gauge_pos h0) (by positivity)] at h5
      exact absurd ((gauge_le q).trans_lt hq) (not_lt.2 h5)
    · filter_upwards [(contDiffAt_invert h0).continuousAt.preimage_mem_nhds
        (hK.isClosed.isOpen_compl.mem_nhds fun hm => hp ⟨h0, image_subset_range _ _ hm⟩)]
        with q hq _ using hq
  filter_upwards [h] with q hq hqd
  obtain ⟨h0, r, hr⟩ := hqd
  have h1 : C < ‖r.2‖ := not_le.1 fun h1 => hq h0 ⟨r, h1, hr⟩
  rw [sheet, ← hr, torusValue_torusChart, norm_smul, Real.norm_eq_abs]
  exact h1.trans_le (le_mul_of_one_le_left (norm_nonneg _)
    ((one_le_sheetScale _).trans (le_abs_self _)))

/-- Where the function is small far out, the point is near the first plane. -/
theorem three_mul_lt_of_norm_sheet_lt {p : ℂ × ℂ} (h : 1 ≤ gauge p) (hs : ‖sheet p‖ < 1 / 4) :
    3 * ‖p.2‖ ^ 2 < ‖p.1‖ ^ 2 := by
  by_contra hle
  have h1 := gauge_le p
  have h2 := one_le_sheetScale (gauge p)
  have h3 : gauge p ≤ 4 * sheetScale (gauge p) ^ 2 := by
    rcases le_total (gauge p) 4 with h4 | h4
    · nlinarith
    · rw [sheetScale_eq_self h4]
      nlinarith
  rw [(mem_sheetDomain_of_one_le h).2, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at hs
  have h4 : (sheetScale (gauge p) * ‖p.2‖) ^ 2 < (1 / 4 * gauge p) ^ 2 := by gcongr
  nlinarith [sq_nonneg (gauge p)]

/-- Near such a point the function is a multiple of the second coordinate that depends on the
length of the first one. -/
theorem eventually_sheet_eq {p : ℂ × ℂ} (h : 1 ≤ gauge p) (hs : ‖sheet p‖ < 1 / 4) :
    ∀ᶠ q in 𝓝 p, sheet q = (sheetScale (‖q.1‖ ^ 2) / ‖q.1‖ ^ 2) • q.2 := by
  have h0 : p ≠ 0 := fun hp => by simp [hp, gauge] at h; linarith
  have h1 : ‖invert p‖ ≤ 1 := by
    have h2 := norm_sq_le_gauge (invert p)
    rw [gauge_invert] at h2
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 (h2.trans (inv_le_one_of_one_le₀ h))
  have h2 : Continuous fun q : ℂ × ℂ => 3 * ‖q.2‖ ^ 2 := by fun_prop
  have h3 : Continuous fun q : ℂ × ℂ => ‖q.1‖ ^ 2 := by fun_prop
  filter_upwards [(contDiffAt_invert h0).continuousAt.eventually (torusChart_eventuallyEq h1),
    h2.continuousAt.eventually_lt h3.continuousAt (three_mul_lt_of_norm_sheet_lt h hs)]
    with q hq hq'
  have hq1 : torusValue (invert q) = (invert q).2 := by
    conv_lhs => rw [← show torusChart (invert q) = invert q from hq]
    exact torusValue_torusChart _
  rw [sheet, hq1, ← gauge_eq_of_le hq'.le, div_eq_mul_inv, mul_smul]
  rfl

/-- The small values of the function are regular. -/
theorem surjective_fderiv_sheet {p : ℂ × ℂ} (hp : p ∈ sheetDomain) (hs : ‖sheet p‖ < 1 / 4) :
    Surjective (fderiv ℝ sheet p) := by
  have hd := (contDiffAt_sheet hp).differentiableAt (by simp)
  rcases lt_or_ge (gauge p) 1 with h | h
  · obtain ⟨h0, q, hq⟩ := hp
    have h1 : sheet =ᶠ[𝓝 p] torusValue ∘ invert := by
      filter_upwards [(contDiffAt_gauge h0).continuousAt.preimage_mem_nhds (Iio_mem_nhds h)]
        with r hr
      rw [sheet, sheetScale_eq_one (le_of_lt hr), one_smul]
      rfl
    obtain ⟨h2, h3⟩ := exists_hasFDerivAt_torusValue q
    rw [hq] at h2 h3
    rw [h1.fderiv_eq, fderiv_comp p (h2.differentiableAt (by simp))
      ((contDiffAt_invert h0).differentiableAt (by simp))]
    exact h3.comp ((fderiv ℝ invert p).toContinuousLinearEquivOfDetNeZero
      (det_fderiv_invert_pos h0).ne').surjective
  · have h1 := three_mul_lt_of_norm_sheet_lt h hs
    have h0 : p.1 ≠ 0 := fun h0 => by
      rw [h0] at h1
      simp at h1
      linarith [sq_nonneg ‖p.2‖]
    set c : ℝ := sheetScale (‖p.1‖ ^ 2) / ‖p.1‖ ^ 2 with hc
    have hc0 : c ≠ 0 := by
      have := one_le_sheetScale (‖p.1‖ ^ 2)
      positivity
    intro w
    refine ⟨(0, c⁻¹ • w), ?_⟩
    have h2 : HasDerivAt (fun t : ℝ => p + t • ((0 : ℂ), c⁻¹ • w)) ((0 : ℂ), c⁻¹ • w) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℂ), c⁻¹ • w)).const_add p
    have h3 : HasDerivAt (sheet ∘ fun t : ℝ => p + t • ((0 : ℂ), c⁻¹ • w))
        (fderiv ℝ sheet p ((0 : ℂ), c⁻¹ • w)) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 (by simpa using hd.hasFDerivAt) h2
    have h4 : HasDerivAt (fun t : ℝ => c • p.2 + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (c • p.2)
    have h5 : Tendsto (fun t : ℝ => p + t • ((0 : ℂ), c⁻¹ • w)) (𝓝 0) (𝓝 p) := by
      have := h2.continuousAt.tendsto
      rwa [zero_smul, add_zero] at this
    refine h3.unique (h4.congr_of_eventuallyEq
      ((h5.eventually (eventually_sheet_eq h hs)).mono fun t ht => ht.trans ?_))
    have h6 : c • t • c⁻¹ • w = t • w := by
      rw [smul_comm t, smul_smul, mul_inv_cancel₀ hc0, one_smul]
    simp only [Prod.smul_mk, smul_zero, Prod.fst_add, Prod.snd_add, add_zero, ← hc, smul_add, h6]

end HandleCalculus.Gompf
