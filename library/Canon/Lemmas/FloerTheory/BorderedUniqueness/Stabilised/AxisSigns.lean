/-
Maps of the plane that keep the two axes.
-/
import Canon.Lemmas.Manifold3.CrossingChart
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# Maps that keep the axes

An embedding of a disc at the origin in the plane that keeps both axes has one sign on each
coordinate.  When the two signs agree it carries each quarter, and each half axis, into itself or
each into the opposite one.

## Main definitions

* `FloerTheory.BorderedUniqueness.Stabilised.KeepsAxes`: such embeddings.
* `FloerTheory.BorderedUniqueness.Stabilised.halfTurn`: the number of quarters they turn by.

## Main results

* `KeepsAxes.exists_signs`: the two signs.
* `mem_sector_of_signs`, `exists_axis_of_signs`: where quarters and half axes go.
-/

open Set Metric Filter Topology HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness.Stabilised

/-- The map `T` embeds the disc of radius `r`, fixes the centre and keeps both axes. -/
structure KeepsAxes (T : ℂ → ℂ) (r : ℝ) : Prop where
  /-- The radius is positive. -/
  pos : 0 < r
  /-- The map is continuous. -/
  continuousOn : ContinuousOn T (ball 0 r)
  /-- It is injective. -/
  injOn : InjOn T (ball 0 r)
  /-- It fixes the centre. -/
  map_zero : T 0 = 0
  /-- The real axis goes to itself, and only it. -/
  im_iff : ∀ z ∈ ball (0 : ℂ) r, (T z).im = 0 ↔ z.im = 0
  /-- So does the imaginary axis. -/
  re_iff : ∀ z ∈ ball (0 : ℂ) r, (T z).re = 0 ↔ z.re = 0

/-- One coordinate has one sign. -/
theorem exists_sign_coordinate {T : ℂ → ℂ} {r : ℝ} (h : KeepsAxes T r) {f : ℂ →L[ℝ] ℝ}
    (hf : ∀ z ∈ ball (0 : ℂ) r, f (T z) = 0 ↔ f z = 0) (v : ℂ) (hv : f v = 1) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      ∀ z ∈ ball (0 : ℂ) r, f z ≠ 0 → 0 < (e : ℝ) * (f z * f (T z)) := by
  have hhalf : ∀ s : ℝ, IsPreconnected (ball (0 : ℂ) r ∩ {z | 0 < s * f z}) := fun s =>
    ((convex_ball _ _).inter ((convex_Ioi (0 : ℝ)).linear_preimage
      (s • f).toLinearMap)).isPreconnected
  -- on each half of the disc the image has one sign
  have hone : ∀ s : ℝ, ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r, 0 < s * f z → 0 < s * f w →
      0 < f (T z) * f (T w) := by
    intro s z hz w hw hzs hws
    have hne : ∀ u ∈ ball (0 : ℂ) r ∩ {u | 0 < s * f u}, f (T u) ≠ 0 := fun u hu h0 => by
      have := (hf u hu.1).1 h0
      have h2 : 0 < s * f u := hu.2
      simp [this] at h2
    by_contra hle
    rcases eq_or_ne (f (T z)) 0 with h0 | h0
    · exact hne z ⟨hz, hzs⟩ h0
    have hc : ContinuousOn (fun u => f (T u) * f (T z)) (ball (0 : ℂ) r ∩ {u | 0 < s * f u}) :=
      ((f.continuous.comp_continuousOn h.continuousOn).mono inter_subset_left).mul
        continuousOn_const
    obtain ⟨u, hu, hu0⟩ := (hhalf s).intermediate_value (a := w) (b := z) ⟨hw, hws⟩ ⟨hz, hzs⟩ hc
      (show (0 : ℝ) ∈ Icc (f (T w) * f (T z)) (f (T z) * f (T z)) from
        ⟨by linarith [not_lt.1 hle, mul_comm (f (T w)) (f (T z))], mul_self_nonneg _⟩)
    exact hne u hu ((mul_eq_zero.1 hu0).resolve_right h0)
  -- the two halves go to different sides
  have hopen : IsOpen (T '' ball (0 : ℂ) r) :=
    Complex.isOpen_image_of_continuousOn_of_injOn isOpen_ball h.continuousOn h.injOn
  obtain ⟨δ, hδ, hδT⟩ := Metric.isOpen_iff.1 hopen 0 ⟨0, mem_ball_self h.pos, h.map_zero⟩
  have hsign : ∀ s : ℝ, |s| ≤ 1 →
      ∃ z ∈ ball (0 : ℂ) r, f (T z) = s * δ / 2 / (1 + ‖v‖) := by
    intro s hs
    obtain ⟨z, hz, he⟩ := hδT (show (s * δ / 2 / (1 + ‖v‖) : ℝ) • v ∈ ball (0 : ℂ) δ by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_div, abs_div, abs_mul,
        abs_of_pos hδ, abs_two, abs_of_pos (by positivity : (0 : ℝ) < 1 + ‖v‖),
        div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg v, mul_le_mul_of_nonneg_right hs hδ.le,
        mul_nonneg (mul_nonneg (abs_nonneg s) hδ.le) (norm_nonneg v)])
    exact ⟨z, hz, by rw [he, map_smul, hv, smul_eq_mul, mul_one]⟩
  obtain ⟨zP, hzP, heP⟩ := hsign 1 (by simp)
  obtain ⟨zM, hzM, heM⟩ := hsign (-1) (by simp)
  have hc : (0 : ℝ) < δ / 2 / (1 + ‖v‖) := by positivity
  have hfP : 0 < f (T zP) := by rw [heP, one_mul]; exact hc
  have hfM : f (T zM) < 0 := by
    rw [heM, neg_one_mul, neg_div, neg_div]
    linarith
  have hne : ∀ {z}, z ∈ ball (0 : ℂ) r → f (T z) ≠ 0 → f z ≠ 0 := fun hz h0 h' =>
    h0 ((hf _ hz).2 h')
  have hP := hne hzP hfP.ne'
  refine ⟨if 0 < f zP then 1 else -1, by split_ifs <;> simp, fun z hz hz0 => ?_⟩
  have hopp : f zP * f zM < 0 := by
    by_contra hle
    have h3 : 0 < f zP * f zM :=
      lt_of_le_of_ne (not_lt.1 hle) (mul_ne_zero hP (hne hzM hfM.ne)).symm
    have := hone (f zP) zP hzP zM hzM (mul_self_pos.2 hP) h3
    nlinarith
  rcases lt_or_gt_of_ne hP with hp | hp
  · have hn : 0 < f zM := by nlinarith
    rw [if_neg (not_lt.2 hp.le)]
    rcases lt_or_gt_of_ne hz0 with hzn | hzp
    · have := hone (-1) z hz zP hzP (by linarith) (by linarith)
      have : 0 < f (T z) := pos_of_mul_pos_left this hfP.le
      push_cast
      nlinarith
    · have := hone 1 z hz zM hzM (by linarith) (by linarith)
      have : f (T z) < 0 := by nlinarith
      push_cast
      nlinarith
  · have hn : f zM < 0 := by nlinarith
    rw [if_pos hp]
    rcases lt_or_gt_of_ne hz0 with hzn | hzp
    · have := hone (-1) z hz zM hzM (by linarith) (by linarith)
      have : f (T z) < 0 := by nlinarith
      push_cast
      nlinarith
    · have := hone 1 z hz zP hzP (by linarith) (by linarith)
      have : 0 < f (T z) := pos_of_mul_pos_left this hfP.le
      push_cast
      nlinarith

/-- **The two signs.** -/
theorem KeepsAxes.exists_signs {T : ℂ → ℂ} {r : ℝ} (h : KeepsAxes T r) :
    ∃ e₁ e₂ : ℤ, (e₁ = 1 ∨ e₁ = -1) ∧ (e₂ = 1 ∨ e₂ = -1) ∧
      (∀ z ∈ ball (0 : ℂ) r, z.re ≠ 0 → 0 < (e₁ : ℝ) * (z.re * (T z).re)) ∧
      ∀ z ∈ ball (0 : ℂ) r, z.im ≠ 0 → 0 < (e₂ : ℝ) * (z.im * (T z).im) := by
  obtain ⟨e₁, h₁, hre⟩ := exists_sign_coordinate h (f := Complex.reCLM) h.re_iff 1 (by simp)
  obtain ⟨e₂, h₂, him⟩ := exists_sign_coordinate h (f := Complex.imCLM) h.im_iff Complex.I
    (by simp)
  exact ⟨e₁, e₂, h₁, h₂, fun z hz h0 => hre z hz h0, fun z hz h0 => him z hz h0⟩

/-- The turn by no quarter or two. -/
def halfTurn (e : ℤ) : ZMod 4 :=
  if e = 1 then 0 else 2

/-- It is none or two. -/
theorem halfTurn_cases (e : ℤ) : halfTurn e = 0 ∨ halfTurn e = 2 := by
  unfold halfTurn
  split_ifs <;> simp

variable {T : ℂ → ℂ} {r : ℝ} (h : KeepsAxes T r) {e : ℤ} (he : e = 1 ∨ e = -1)
  (hre : ∀ z ∈ ball (0 : ℂ) r, z.re ≠ 0 → 0 < (e : ℝ) * (z.re * (T z).re))
  (him : ∀ z ∈ ball (0 : ℂ) r, z.im ≠ 0 → 0 < (e : ℝ) * (z.im * (T z).im))

include he hre him in
/-- **Quarters go to turned quarters.** -/
theorem mem_sector_of_signs {j : ZMod 4} {z : ℂ} (hz : z ∈ sector j) (hzr : z ∈ ball (0 : ℂ) r)
    (hT : ‖T z‖ < 1) : T z ∈ sector (j + halfTurn e) := by
  obtain ⟨-, h1, h2⟩ := (Manifold3.mem_sector_iff j z).1 hz
  have a := hre z hzr (Manifold3.re_ne_zero_of_mem_sector hz)
  have b := him z hzr (Manifold3.im_ne_zero_of_mem_sector hz)
  have key : ∀ (s u w : ℝ) (ε : ℝ), 0 < s * u → 0 < ε * (u * w) → ε * ε = 1 → 0 < ε * s * w :=
    fun s u w ε hsu hew hε => by nlinarith [mul_pos hsu hew, mul_self_nonneg u]
  refine (Manifold3.mem_sector_iff _ _).2 ⟨hT, ?_, ?_⟩
  · have hpow : (-1 : ℝ) ^ (((j + halfTurn e).val + 1) / 2) =
        (e : ℝ) * (-1) ^ ((j.val + 1) / 2) := by
      have h4 : ∀ j : ZMod 4, (-1 : ℤ) ^ (((j + 2).val + 1) / 2) = -(-1) ^ ((j.val + 1) / 2) := by
        decide
      rcases he with rfl | rfl
      · simp [halfTurn]
      · simpa [halfTurn] using congrArg (Int.cast : ℤ → ℝ) (h4 j)
    rw [hpow]
    exact key _ _ _ _ h1 a (by rcases he with rfl | rfl <;> simp)
  · have hpow : (-1 : ℝ) ^ ((j + halfTurn e).val / 2) = (e : ℝ) * (-1) ^ (j.val / 2) := by
      have h4 : ∀ j : ZMod 4, (-1 : ℤ) ^ ((j + 2).val / 2) = -(-1) ^ (j.val / 2) := by decide
      rcases he with rfl | rfl
      · simp [halfTurn]
      · simpa [halfTurn] using congrArg (Int.cast : ℤ → ℝ) (h4 j)
    rw [hpow]
    exact key _ _ _ _ h2 b (by rcases he with rfl | rfl <;> simp)

include h he hre him in
/-- **Half axes go to turned half axes.** -/
theorem exists_axis_of_signs (j : ZMod 4) {s : ℝ} (hs : 0 < s) (hsr : s < r) :
    ∃ t : ℝ, 0 < t ∧ T ((s : ℂ) * Complex.I ^ j.val) =
      (t : ℂ) * Complex.I ^ (j + halfTurn e).val := by
  set z := (s : ℂ) * Complex.I ^ j.val with hz
  have hzb : z ∈ ball (0 : ℂ) r := by simpa [z, abs_of_pos hs] using hsr
  -- both coordinates of the image are those of the point, scaled by factors of the one sign
  have hexp : ∀ (t : ℝ) (k : ZMod 4), ((t : ℂ) * Complex.I ^ k.val).re =
      t * (Complex.I ^ k.val).re ∧ ((t : ℂ) * Complex.I ^ k.val).im = t * (Complex.I ^ k.val).im :=
    fun t k => ⟨Complex.re_ofReal_mul _ _, Complex.im_ofReal_mul _ _⟩
  have hturn : Complex.I ^ (j + halfTurn e).val = ((e : ℝ) : ℂ) * Complex.I ^ j.val := by
    rcases he with rfl | rfl
    · simp [halfTurn]
    · simp only [halfTurn, if_neg (show ¬(-1 : ℤ) = 1 by decide)]
      rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl
      · rw [show ((0 : ZMod 4) + 2).val = 2 from rfl, show (0 : ZMod 4).val = 0 from rfl]; simp
      · rw [show ((1 : ZMod 4) + 2).val = 3 from rfl, show (1 : ZMod 4).val = 1 from rfl]
        simp [Complex.I_pow_three]
      · rw [show ((2 : ZMod 4) + 2).val = 0 from rfl, show (2 : ZMod 4).val = 2 from rfl]; simp
      · rw [show ((3 : ZMod 4) + 2).val = 1 from rfl, show (3 : ZMod 4).val = 3 from rfl]
        simp [Complex.I_pow_three]
  have hw : (Complex.I ^ j.val).re = 0 ∧ (Complex.I ^ j.val).im * (Complex.I ^ j.val).im = 1 ∨
      (Complex.I ^ j.val).im = 0 ∧ (Complex.I ^ j.val).re * (Complex.I ^ j.val).re = 1 := by
    rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨by simp, by simp⟩
    · exact Or.inl (by rw [show (1 : ZMod 4).val = 1 from rfl]; simp)
    · exact Or.inr (by rw [show (2 : ZMod 4).val = 2 from rfl]; simp)
    · exact Or.inl (by rw [show (3 : ZMod 4).val = 3 from rfl]; simp [Complex.I_pow_three])
  obtain ⟨hzre, hzim⟩ := hexp s j
  have hee : (e : ℝ) * e = 1 := by rcases he with rfl | rfl <;> simp
  rw [← hz] at hzre hzim
  rcases hw with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hre0 := (h.re_iff z hzb).2 (by rw [hzre, h0, mul_zero])
    have him0 := him z hzb (by rw [hzim]; exact mul_ne_zero hs.ne' (left_ne_zero_of_mul
      (by rw [h1]; norm_num)))
    refine ⟨(e : ℝ) * (Complex.I ^ j.val).im * (T z).im, ?_, Complex.ext ?_ ?_⟩
    · rw [hzim] at him0
      exact pos_of_mul_pos_right
        (show 0 < s * ((e : ℝ) * (Complex.I ^ j.val).im * (T z).im) by linarith) hs.le
    · rw [hre0, hturn, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h0]; ring
    · rw [hturn, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
      linear_combination -(T z).im * ((Complex.I ^ j.val).im * (Complex.I ^ j.val).im) * hee -
        (T z).im * h1
  · have him0 := (h.im_iff z hzb).2 (by rw [hzim, h0, mul_zero])
    have hre0 := hre z hzb (by rw [hzre]; exact mul_ne_zero hs.ne' (left_ne_zero_of_mul
      (by rw [h1]; norm_num)))
    refine ⟨(e : ℝ) * (Complex.I ^ j.val).re * (T z).re, ?_, Complex.ext ?_ ?_⟩
    · rw [hzre] at hre0
      exact pos_of_mul_pos_right
        (show 0 < s * ((e : ℝ) * (Complex.I ^ j.val).re * (T z).re) by linarith) hs.le
    · rw [hturn, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      linear_combination -(T z).re * ((Complex.I ^ j.val).re * (Complex.I ^ j.val).re) * hee -
        (T z).re * h1
    · rw [him0, hturn, Complex.im_ofReal_mul, Complex.im_ofReal_mul, h0]; ring

end FloerTheory.BorderedUniqueness.Stabilised

end
