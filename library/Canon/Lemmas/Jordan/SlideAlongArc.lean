/-
Sliding an arc of the plane along itself.
-/
import Canon.Lemmas.Jordan.ArcIsotopy

/-!
# Sliding an arc along itself

A homeomorphism of the plane that keeps an arc and its ends slides the points along the arc.  A
family of homeomorphisms that starts at the identity slides them there as well, and it fixes a given
closed set that meets the arc at most in its ends.  For an interval of the real line the slide fades
away from the line, in a lens that misses the closed set; every arc is such an interval after a
homeomorphism of the plane.

## Main results

* `Jordan.IsArc.exists_slide`: slides along an arc.
-/

open Set Metric Filter Topology

noncomputable section

namespace Jordan

/-- The time, clamped to the unit interval. -/
private def clamp (τ : ℝ) : ℝ := max 0 (min 1 τ)

private theorem clamp_mem (τ : ℝ) : clamp τ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem continuous_clamp : Continuous clamp :=
  continuous_const.max (continuous_const.min continuous_id)

section Lens

variable (w d : ℝ → ℝ)

/-- The part of the width of the lens that lies above the point. -/
private def share (z : ℂ) : ℝ := max 0 (w z.re - |z.im|) / w z.re

/-- The displacement along the line. -/
private def along (τ : ℝ) (z : ℂ) : ℝ := clamp τ * share w z * d z.re

/-- The displacement across the line, which keeps the share of the width. -/
private def across (τ : ℝ) (z : ℂ) : ℝ := z.im / w z.re * (w (z.re + along w d τ z) - w z.re)

variable {w d}

private theorem share_mem (hw : ∀ x, 0 ≤ w x) (z : ℂ) : share w z ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (le_max_left _ _) (hw _), div_le_one_of_le₀
    (max_le (hw _) (by linarith [abs_nonneg z.im])) (hw _)⟩

private theorem along_eq_zero (τ : ℝ) {z : ℂ} (h : w z.re ≤ |z.im|) : along w d τ z = 0 := by
  have : max 0 (w z.re - |z.im|) = 0 := max_eq_left (by linarith)
  simp only [along, share, this, zero_div, mul_zero, zero_mul]

private theorem across_eq_zero (τ : ℝ) {z : ℂ} (h : w z.re ≤ |z.im|) : across w d τ z = 0 := by
  simp only [across, along_eq_zero τ h, add_zero, sub_self, mul_zero]

private theorem abs_along_le (hw : ∀ x, 0 ≤ w x) (τ : ℝ) (z : ℂ) : |along w d τ z| ≤ |d z.re| := by
  have h1 := clamp_mem τ
  have h2 := share_mem hw z
  rw [along, abs_mul, abs_of_nonneg (mul_nonneg h1.1 h2.1)]
  exact mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ h1.2 h2.1 h2.2)

private theorem abs_across_le (hw : ∀ x, 0 ≤ w x) (hl : ∀ x y, |w x - w y| ≤ |x - y|) (τ : ℝ)
    (z : ℂ) : |across w d τ z| ≤ |along w d τ z| := by
  rcases lt_or_ge |z.im| (w z.re) with h | h
  · have h1 := hl (z.re + along w d τ z) z.re
    rw [add_sub_cancel_left] at h1
    rw [across, abs_mul, abs_div, abs_of_nonneg (hw z.re)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (div_le_one_of_le₀ h.le (hw _))).trans h1
  · rw [across_eq_zero τ h, along_eq_zero τ h]

private theorem continuous_along (hw : ∀ x, 0 ≤ w x) (hwc : Continuous w) (hdc : Continuous d)
    (hd : ∀ x, w x = 0 → d x = 0) : Continuous fun p : ℝ × ℂ => along w d p.1 p.2 := by
  have hre : Continuous fun p : ℝ × ℂ => p.2.re := Complex.continuous_re.comp continuous_snd
  rw [continuous_iff_continuousAt]
  rintro ⟨τ, z⟩
  rcases eq_or_ne (w z.re) 0 with h | h
  · rw [ContinuousAt, along_eq_zero τ (h.trans_le (abs_nonneg _))]
    refine squeeze_zero_norm (fun p => abs_along_le hw p.1 p.2) ?_
    have := (hdc.comp hre).abs.tendsto (τ, z)
    simpa [hd _ h] using this
  · have hw' : ContinuousAt (fun p : ℝ × ℂ => w p.2.re) (τ, z) := (hwc.comp hre).continuousAt
    have him : ContinuousAt (fun p : ℝ × ℂ => |p.2.im|) (τ, z) :=
      (Complex.continuous_im.comp continuous_snd).abs.continuousAt
    exact ((continuous_clamp.comp continuous_fst).continuousAt.mul
      ((continuousAt_const.max (hw'.sub him)).div hw' h)).mul (hdc.comp hre).continuousAt

private theorem continuous_across (hw : ∀ x, 0 ≤ w x) (hl : ∀ x y, |w x - w y| ≤ |x - y|)
    (hwc : Continuous w) (hdc : Continuous d) (hd : ∀ x, w x = 0 → d x = 0) :
    Continuous fun p : ℝ × ℂ => across w d p.1 p.2 := by
  have hre : Continuous fun p : ℝ × ℂ => p.2.re := Complex.continuous_re.comp continuous_snd
  have he := continuous_along hw hwc hdc hd
  rw [continuous_iff_continuousAt]
  rintro ⟨τ, z⟩
  rcases eq_or_ne (w z.re) 0 with h | h
  · have h0 : w z.re ≤ |z.im| := h.trans_le (abs_nonneg _)
    rw [ContinuousAt, across_eq_zero τ h0]
    refine squeeze_zero_norm (fun p => abs_across_le hw hl p.1 p.2) ?_
    simpa [along_eq_zero τ h0] using he.abs.tendsto (τ, z)
  · have hw' : ContinuousAt (fun p : ℝ × ℂ => w p.2.re) (τ, z) := (hwc.comp hre).continuousAt
    exact ((Complex.continuous_im.comp continuous_snd).continuousAt.div hw' h).mul
      ((hwc.comp (hre.add he)).continuousAt.sub hw')

/-- **Slides in a lens** of width `w` about the real line.  The displacement `d` along the line is
taken partially, and off the line less and less. -/
private theorem exists_lens (hw : ∀ x, 0 ≤ w x) (hl : ∀ x y, |w x - w y| ≤ |x - y|)
    (hwc : Continuous w) (hdc : Continuous d) (hd : ∀ x, w x = 0 → d x = 0)
    (hm : ∀ c ∈ Icc (0 : ℝ) 1, StrictMono fun u => u + c * d u)
    (hpos : ∀ c ∈ Icc (0 : ℝ) 1, ∀ u, 0 < w (u + c * d u) ↔ 0 < w u) (hb : ∃ M, ∀ u, |d u| ≤ M) :
    ∃ P : ℝ → ℂ ≃ₜ ℂ, (Continuous fun p : ℝ × ℂ => P p.1 p.2) ∧ (∀ z, P 0 z = z) ∧
      (∀ τ, ∀ z : ℂ, w z.re ≤ |z.im| → P τ z = z) ∧
      ∀ τ, ∀ x : ℝ, P τ (x : ℂ) = ((x + clamp τ * d x : ℝ) : ℂ) := by
  set k : ℝ → ℂ → ℂ := fun τ z => ⟨z.re + along w d τ z, z.im + across w d τ z⟩ with hk
  have hkc : Continuous fun p : ℝ × ℂ => k p.1 p.2 := by
    have h1 : (fun p : ℝ × ℂ => k p.1 p.2) = fun p : ℝ × ℂ =>
        ((p.2.re + along w d p.1 p.2 : ℝ) : ℂ) +
          ((p.2.im + across w d p.1 p.2 : ℝ) : ℂ) * Complex.I := by
      funext p
      exact (Complex.re_add_im (k p.1 p.2)).symm
    rw [h1]
    have h2 := continuous_along hw hwc hdc hd
    have h3 := continuous_across hw hl hwc hdc hd
    fun_prop
  -- outside the lens it is the identity, and inside it keeps the share of the width
  have hout : ∀ τ, ∀ z : ℂ, w z.re ≤ |z.im| → k τ z = z := fun τ z h =>
    Complex.ext (by simp [hk, along_eq_zero τ h]) (by simp [hk, across_eq_zero τ h])
  have hin : ∀ τ, ∀ z : ℂ, |z.im| < w z.re →
      (k τ z).re = z.re + clamp τ * (1 - |z.im / w z.re|) * d z.re ∧
        (k τ z).im = z.im / w z.re * w (k τ z).re := by
    intro τ z h
    have hp : 0 < w z.re := (abs_nonneg _).trans_lt h
    constructor
    · simp only [hk, along, share]
      rw [max_eq_right (by linarith : (0 : ℝ) ≤ w z.re - |z.im|), sub_div, div_self hp.ne',
        abs_div, abs_of_pos hp]
    · simp only [hk, across]
      rw [mul_sub, div_mul_cancel₀ _ hp.ne']
      ring
  have hc : ∀ τ, ∀ r : ℝ, |r| < 1 → clamp τ * (1 - |r|) ∈ Icc (0 : ℝ) 1 := fun τ r hr =>
    ⟨mul_nonneg (clamp_mem τ).1 (by linarith), mul_le_one₀ (clamp_mem τ).2 (by linarith)
      (by linarith [abs_nonneg r])⟩
  have hr : ∀ z : ℂ, |z.im| < w z.re → |z.im / w z.re| < 1 := fun z h => by
    have hp : 0 < w z.re := (abs_nonneg _).trans_lt h
    rw [abs_div, abs_of_pos hp]
    exact (div_lt_one hp).2 h
  have hin' : ∀ τ, ∀ z : ℂ, |z.im| < w z.re → 0 < w (k τ z).re ∧ |(k τ z).im| < w (k τ z).re ∧
      (k τ z).im / w (k τ z).re = z.im / w z.re := by
    intro τ z h
    obtain ⟨h1, h2⟩ := hin τ z h
    have h3 : 0 < w (k τ z).re := by
      rw [h1]
      exact (hpos _ (hc τ _ (hr z h)) _).2 ((abs_nonneg _).trans_lt h)
    have h4 : (k τ z).im / w (k τ z).re = z.im / w z.re := by
      rw [div_eq_iff h3.ne']
      exact h2
    refine ⟨h3, ?_, h4⟩
    have := hr z h
    rw [← h4, abs_div, abs_of_pos h3] at this
    exact (div_lt_one h3).1 this
  have hinj : ∀ τ, Function.Injective (k τ) := by
    intro τ z z' h
    rcases lt_or_ge |z.im| (w z.re) with hz | hz <;>
      rcases lt_or_ge |z'.im| (w z'.re) with hz' | hz'
    · have h1 : z.im / w z.re = z'.im / w z'.re := by
        rw [← (hin' τ z hz).2.2, ← (hin' τ z' hz').2.2, h]
      have h2 : z.re = z'.re := (hm _ (hc τ _ (hr z hz))).injective <| by
        have h3 := (hin τ z hz).1
        rw [h, (hin τ z' hz').1, ← h1] at h3
        exact h3.symm
      refine Complex.ext h2 ?_
      have hp : w z'.re ≠ 0 := ((abs_nonneg _).trans_lt hz').ne'
      rw [h2] at h1
      exact (div_left_inj' hp).1 h1
    · have h1 := (hin' τ z hz).2.1
      rw [h, hout τ z' hz'] at h1
      exact absurd h1 hz'.not_gt
    · have h1 := (hin' τ z' hz').2.1
      rw [← h, hout τ z hz] at h1
      exact absurd h1 hz.not_gt
    · rwa [hout τ z hz, hout τ z' hz'] at h
  have hsurj : ∀ τ, Function.Surjective (k τ) := by
    intro τ z'
    rcases lt_or_ge |z'.im| (w z'.re) with hz' | hz'
    · obtain ⟨M, hM⟩ := hb
      set r := z'.im / w z'.re with hr'
      set c := clamp τ * (1 - |r|) with hc'
      have hcm := hc τ r (hr z' hz')
      have hp' : 0 < w z'.re := (abs_nonneg _).trans_lt hz'
      have hle : ∀ u, |c * d u| ≤ M := fun u => by
        rw [abs_mul, abs_of_nonneg hcm.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hcm.2).trans (hM u)
      obtain ⟨x, -, hx⟩ := intermediate_value_Icc (a := z'.re - M) (b := z'.re + M)
        (by linarith [(abs_nonneg _).trans (hM 0)]) (f := fun u => u + c * d u)
        (continuous_id.add (continuous_const.mul hdc)).continuousOn
        (show z'.re ∈ _ from ⟨by linarith [(abs_le.1 (hle (z'.re - M))).2],
          by linarith [(abs_le.1 (hle (z'.re + M))).1]⟩)
      simp only at hx
      have hp : 0 < w x := (hpos c hcm x).1 (by rw [hx]; exact hp')
      have hrx : r * w x / w x = r := mul_div_cancel_right₀ r hp.ne'
      have hlt : |r * w x| < w x := by
        rw [abs_mul, abs_of_pos hp]
        exact mul_lt_of_lt_one_left hp (hr z' hz')
      obtain ⟨h1, h2⟩ := hin τ ⟨x, r * w x⟩ hlt
      simp only [hrx, ← hc', hx] at h1 h2
      refine ⟨⟨x, r * w x⟩, Complex.ext h1 ?_⟩
      rw [h2, h1, hr', div_mul_cancel₀ _ hp'.ne']
    · exact ⟨z', hout τ z' hz'⟩
  choose P hP using fun τ => exists_homeomorph_of_bijective (k := k τ)
    (hkc.comp (Continuous.prodMk_right τ)) ⟨hinj τ, hsurj τ⟩
  refine ⟨P, ?_, fun z => (hP 0 z).trans ?_, fun τ z h => (hP τ z).trans (hout τ z h),
    fun τ x => (hP τ x).trans ?_⟩
  · convert hkc using 2 with p
    exact hP p.1 p.2
  · have h0 : along w d 0 z = 0 := by simp [along, clamp]
    refine Complex.ext (by simp [hk, h0]) (by simp [hk, across, h0])
  · rcases (hw x).eq_or_lt with h | h
    · have hx : w (x : ℂ).re ≤ |(x : ℂ).im| := by simp [← h]
      rw [hout τ x hx, hd x h.symm, mul_zero, add_zero]
    · have hx : |(x : ℂ).im| < w (x : ℂ).re := by simpa using h
      obtain ⟨h1, h2⟩ := hin τ x hx
      refine Complex.ext (by simpa using h1) (by simpa using h2)

end Lens

/-- **Slides along an interval.**  An increasing map of an interval of the real line that fixes the
ends slides its points by a family of homeomorphisms of the plane that fix a closed set which does
not meet the inside of the interval. -/
private theorem exists_lens_slide {F : Set ℂ} (hF : IsClosed F) {a b : ℝ} (hab : a < b)
    (hFab : ∀ x ∈ Ioo a b, (x : ℂ) ∉ F) {k : ℝ → ℝ} (hk : ContinuousOn k (Icc a b))
    (hm : StrictMonoOn k (Icc a b)) (hka : k a = a) (hkb : k b = b) :
    ∃ P : ℝ → ℂ ≃ₜ ℂ, (Continuous fun p : ℝ × ℂ => P p.1 p.2) ∧ (∀ z, P 0 z = z) ∧
      (∀ τ, ∀ z ∈ F, P τ z = z) ∧
      ∀ τ, ∀ x ∈ Icc a b, P τ (x : ℂ) = ((x + clamp τ * (k x - x) : ℝ) : ℂ) := by
  -- the displacement, continued by zero
  set cl : ℝ → ℝ := fun u => max a (min b u) with hcl
  have hclmem : ∀ u, cl u ∈ Icc a b := fun u =>
    ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hclid : ∀ u ∈ Icc a b, cl u = u := fun u hu => by
    rw [hcl]
    simp only
    rw [min_eq_right hu.2, max_eq_right hu.1]
  have hclc : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  set d : ℝ → ℝ := fun u => k (cl u) - cl u with hd
  have hdc : Continuous d := (hk.comp_continuous hclc hclmem).sub hclc
  have hd0 : ∀ u ∉ Ioo a b, d u = 0 := fun u hu => by
    rcases le_or_gt u a with h | h
    · have : cl u = a := by
        simp only [hcl]
        rw [min_eq_right (h.trans hab.le), max_eq_left h]
      simp [hd, this, hka]
    · have h' : b ≤ u := not_lt.1 fun h' => hu ⟨h, h'⟩
      have : cl u = b := by
        simp only [hcl]
        rw [min_eq_left h', max_eq_right hab.le]
      simp [hd, this, hkb]
  -- the partial slides of the line
  have hmono : ∀ c ∈ Icc (0 : ℝ) 1, StrictMono fun u => u + c * d u := by
    intro c hc
    have hin : StrictMonoOn (fun u => u + c * d u) (Icc a b) := fun u hu v hv huv => by
      have h1 := hm hu hv huv
      simp only [hd, hclid u hu, hclid v hv]
      rcases hc.2.eq_or_lt with rfl | h
      · linarith
      · nlinarith [mul_nonneg hc.1 (sub_nonneg.2 h1.le), mul_pos (sub_pos.2 h) (sub_pos.2 huv)]
    have hlo : ∀ u ≤ a, u + c * d u = u := fun u hu => by
      rw [hd0 u fun h => h.1.not_ge hu, mul_zero, add_zero]
    have hhi : ∀ u ≥ b, u + c * d u = u := fun u hu => by
      rw [hd0 u fun h => h.2.not_ge hu, mul_zero, add_zero]
    have e1 : StrictMonoOn (fun u => u + c * d u) (Iic a) := fun u hu v hv huv => by
      simp only [hlo u hu, hlo v hv]
      exact huv
    have e2 : StrictMonoOn (fun u => u + c * d u) (Ici b) := fun u hu v hv huv => by
      simp only [hhi u hu, hhi v hv]
      exact huv
    have e3 := hin.union e2 (isGreatest_Icc hab.le) isLeast_Ici
    rw [Icc_union_Ici_eq_Ici hab.le] at e3
    exact e1.Iic_union_Ici e3
  have hslide : ∀ c ∈ Icc (0 : ℝ) 1, ∀ u, u + c * d u ∈ Ioo a b ↔ u ∈ Ioo a b := by
    intro c hc u
    have ha : a + c * d a = a := by rw [hd0 a fun h => h.1.false, mul_zero, add_zero]
    have hb : b + c * d b = b := by rw [hd0 b fun h => h.2.false, mul_zero, add_zero]
    have h1 := (hmono c hc).lt_iff_lt (a := a) (b := u)
    have h2 := (hmono c hc).lt_iff_lt (a := u) (b := b)
    simp only [ha, hb] at h1 h2
    exact and_congr h1 h2
  -- the width of the lens
  set F' : Set ℂ := F ∪ (fun x : ℝ => (x : ℂ)) '' (Iic a ∪ Ici b) with hF'
  have hF'c : IsClosed F' := hF.union
    (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ (isClosed_Iic.union isClosed_Ici))
  have hF'ne : F'.Nonempty := ⟨(a : ℂ), .inr ⟨a, .inl self_mem_Iic, rfl⟩⟩
  set w : ℝ → ℝ := fun x => infDist (x : ℂ) F' with hw
  have hw0 : ∀ x ∉ Ioo a b, w x = 0 := fun x hx => infDist_zero_of_mem <| .inr ⟨x, by
    rcases le_or_gt x a with h | h
    exacts [.inl h, .inr (not_lt.1 fun h' => hx ⟨h, h'⟩)], rfl⟩
  have hwpos : ∀ x, 0 < w x ↔ x ∈ Ioo a b := fun x =>
    ⟨fun h => by_contra fun hx => h.ne' (hw0 x hx), fun hx =>
      (hF'c.notMem_iff_infDist_pos hF'ne).1 fun h => h.elim (hFab x hx) fun ⟨y, hy, hyx⟩ => by
        obtain rfl := Complex.ofReal_injective hyx
        exact hy.elim (fun h => hx.1.not_ge h) fun h => hx.2.not_ge h⟩
  have hwlip : ∀ x y, |w x - w y| ≤ |x - y| := fun x y => by
    have key : ∀ x y : ℝ, w x ≤ w y + |x - y| := fun x y => by
      have := infDist_le_infDist_add_dist (s := F') (x := (x : ℂ)) (y := (y : ℂ))
      rwa [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
    have h1 := key x y
    have h2 := key y x
    rw [abs_sub_comm] at h2
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hdc.continuousOn (s := Icc a b)
  obtain ⟨P, hP, hP0, hfix, hval⟩ := exists_lens (w := w) (d := d) (fun _ => infDist_nonneg) hwlip
    ((continuous_infDist_pt _).comp Complex.continuous_ofReal) hdc
    (fun x hx => hd0 x fun h => ((hwpos x).2 h).ne' hx) hmono
    (fun c hc u => by rw [hwpos, hwpos, hslide c hc]) ⟨M, fun u => by
      by_cases hu : u ∈ Ioo a b
      · exact hM u (Ioo_subset_Icc_self hu)
      · rw [hd0 u hu, abs_zero]
        exact (norm_nonneg _).trans (hM a (left_mem_Icc.2 hab.le))⟩
  refine ⟨P, hP, hP0, fun τ z hz => hfix τ z ?_, fun τ x hx => ?_⟩
  · refine (infDist_le_dist_of_mem (show z ∈ F' from .inl hz)).trans_eq ?_
    rw [dist_comm, Complex.dist_of_re_eq (by simp)]
    simp
  · rw [hval]
    simp only [hd, hclid x hx]

/-- **Slides along an arc.**  A map of an arc onto itself that fixes the ends slides its points by
a family of homeomorphisms of the plane that keep the arc and fix a given closed set, which meets
the arc at most in its ends. -/
theorem IsArc.exists_slide {α F : Set ℂ} {a b : ℂ} (hα : IsArc α a b) (hF : IsClosed F)
    (hFα : F ∩ α ⊆ {a, b}) {g : ℂ → ℂ} (hg : ContinuousOn g α) (hgi : InjOn g α)
    (hgα : MapsTo g α α) (hga : g a = a) (hgb : g b = b) :
    ∃ P : ℝ → ℂ ≃ₜ ℂ, (Continuous fun p : ℝ × ℂ => P p.1 p.2) ∧ (∀ z, P 0 z = z) ∧
      (∀ τ, ∀ z ∈ F, P τ z = z) ∧ (∀ τ, P τ '' α = α) ∧ EqOn (P 1) g α := by
  -- the arc is an interval up to a homeomorphism
  obtain ⟨R, hR, hαR⟩ := hα.isCompact.isBounded.subset_ball_lt 0 0
  obtain ⟨G, s, t, -, hst, -, -, hGs, hGt, hGα⟩ :=
    (hα.image (f := fun z => R⁻¹ • z) (by fun_prop)
      (smul_right_injective ℂ (inv_ne_zero hR.ne')).injOn).exists_homeomorph_eq_segment <| by
      rintro _ ⟨z, hz, rfl⟩
      have := mem_ball_zero_iff.1 (hαR hz)
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
      exact (inv_mul_lt_one₀ hR).2 this
  set N : ℂ ≃ₜ ℂ := (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne')).trans G with hN
  have hNs : N a = s := hGs
  have hNt : N b = t := hGt
  have hNα : N '' α = (fun u : ℝ => (u : ℂ)) '' Icc s t := by
    rw [← hGα, image_image]
    rfl
  have hmem : ∀ u ∈ Icc s t, N.symm (u : ℂ) ∈ α := fun u hu => by
    obtain ⟨z, hz, e⟩ := hNα.superset ⟨u, hu, rfl⟩
    rwa [show N.symm (u : ℂ) = z from N.symm_apply_eq.2 e.symm]
  have hre : ∀ z ∈ α, (N z).re ∈ Icc s t ∧ N z = ((N z).re : ℂ) := fun z hz => by
    obtain ⟨u, hu, e⟩ := hNα.subset ⟨z, hz, rfl⟩
    rw [← e]
    exact ⟨hu, rfl⟩
  -- the slide of the interval
  set k : ℝ → ℝ := fun u => (N (g (N.symm u))).re with hk
  have hkN : ∀ u ∈ Icc s t, N (g (N.symm u)) = (k u : ℂ) := fun u hu =>
    (hre _ (hgα (hmem u hu))).2
  have hks : k s = s := by
    simp only [hk]
    rw [← hNs, N.symm_apply_apply, hga, hNs, Complex.ofReal_re]
  have hkt : k t = t := by
    simp only [hk]
    rw [← hNt, N.symm_apply_apply, hgb, hNt, Complex.ofReal_re]
  have hkc : ContinuousOn k (Icc s t) := Complex.continuous_re.comp_continuousOn
    (N.continuous.comp_continuousOn (hg.comp
      (N.symm.continuous.comp Complex.continuous_ofReal).continuousOn hmem))
  have hki : InjOn k (Icc s t) := fun u hu v hv h => by
    have h1 : N (g (N.symm u)) = N (g (N.symm v)) := by rw [hkN u hu, hkN v hv, h]
    exact Complex.ofReal_injective
      (N.symm.injective (hgi (hmem u hu) (hmem v hv) (N.injective h1)))
  have hkm : StrictMonoOn k (Icc s t) := hkc.strictMonoOn_of_injOn_Icc hst.le
    (by rw [hks, hkt]; exact hst.le) hki
  obtain ⟨P, hP, hP0, hfix, hval⟩ := exists_lens_slide (F := N '' F) (N.isClosedMap _ hF) hst
    (by
      rintro x hx ⟨z, hz, e⟩
      have hzα : z ∈ α := by
        have := hmem x (Ioo_subset_Icc_self hx)
        rwa [← e, N.symm_apply_apply] at this
      rcases hFα ⟨hz, hzα⟩ with rfl | rfl
      · exact hx.1.ne (Complex.ofReal_injective (hNs.symm.trans e))
      · exact hx.2.ne' (Complex.ofReal_injective (hNt.symm.trans e))) hkc hkm hks hkt
  have hin : ∀ τ, ∀ u ∈ Icc s t, u + clamp τ * (k u - u) ∈ Icc s t := fun τ u hu => by
    have h1 := hkm.monotoneOn (left_mem_Icc.2 hst.le) hu hu.1
    have h2 := hkm.monotoneOn hu (right_mem_Icc.2 hst.le) hu.2
    rw [hks] at h1
    rw [hkt] at h2
    obtain ⟨h3, h4⟩ := clamp_mem τ
    constructor
    · nlinarith [hu.1, mul_nonneg h3 (sub_nonneg.2 h1),
        mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 hu.1)]
    · nlinarith [hu.2, mul_nonneg h3 (sub_nonneg.2 h2),
        mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 hu.2)]
  have hsub : ∀ τ, ∀ z ∈ α, (N.trans ((P τ).trans N.symm)) z ∈ α := fun τ z hz => by
    obtain ⟨h1, h2⟩ := hre z hz
    show N.symm (P τ (N z)) ∈ α
    rw [h2, hval τ _ h1]
    exact hmem _ (hin τ _ h1)
  refine ⟨fun τ => N.trans ((P τ).trans N.symm), ?_, fun z => ?_, fun τ z hz => ?_, fun τ => ?_,
    fun z hz => ?_⟩
  · exact N.symm.continuous.comp
      (hP.comp (continuous_fst.prodMk (N.continuous.comp continuous_snd)))
  · show N.symm (P 0 (N z)) = z
    rw [hP0, N.symm_apply_apply]
  · show N.symm (P τ (N z)) = z
    rw [hfix τ _ ⟨z, hz, rfl⟩, N.symm_apply_apply]
  · have hends : ∀ c ∈ ({a, b} : Set ℂ), (N.trans ((P τ).trans N.symm)) c = c := by
      rintro c (rfl | rfl)
      · show N.symm (P τ (N c)) = c
        rw [hNs, hval τ s (left_mem_Icc.2 hst.le), hks, sub_self, mul_zero, add_zero, ← hNs,
          N.symm_apply_apply]
      · show N.symm (P τ (N c)) = c
        rw [hNt, hval τ t (right_mem_Icc.2 hst.le), hkt, sub_self, mul_zero, add_zero, ← hNt,
          N.symm_apply_apply]
    have harc := hα.image (N.trans ((P τ).trans N.symm)).continuous.continuousOn
      (N.trans ((P τ).trans N.symm)).injective.injOn
    rw [hends a (.inl rfl), hends b (.inr rfl)] at harc
    exact harc.eq_of_subset hα (image_subset_iff.2 (hsub τ))
  · obtain ⟨h1, h2⟩ := hre z hz
    show N.symm (P 1 (N z)) = g z
    have h3 : clamp 1 = 1 := by simp [clamp]
    rw [h2, hval 1 _ h1, h3, one_mul, add_sub_cancel, ← hkN _ h1, N.symm_apply_apply, ← h2,
      N.symm_apply_apply]

end Jordan
