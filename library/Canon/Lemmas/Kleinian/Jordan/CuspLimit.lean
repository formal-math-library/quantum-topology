/-
The limit of an equivariant univalent map at a cusp.
-/
import Canon.Lemmas.Hyperbolic.Degeneration.BoundedTrace
import Canon.Lemmas.Kleinian.Uniformisation.Dynamics
import Canon.Lemmas.Kleinian.Uniformisation.Unique.SphereMaps
import Canon.Lemmas.Kleinian.Univalent.Growth

/-!
# Univalent maps at a cusp

Let `h` map the upper half-plane injectively and holomorphically onto a set missing two points of
the sphere, and carry the translation by `1` to a Möbius transformation `g`.  High up the
hyperbolic step of the translation is short, so by distortion `g` moves `h z` by a small multiple of
its distance to each omitted value.  Hence `g` has one fixed point, and `h` tends to it along every
horodisc at `∞`.

## Main results

* `Kleinian.Jordan.exists_forall_norm_sub_le`: the step of a univalent map along a translation.
* `Kleinian.Jordan.eq_one_and_tendsto_cocompact`: the affine case.
* `Kleinian.Jordan.exists_tendsto_horodisc`: the limit along a horodisc at any cusp.
-/

open Complex Filter Topology Set Metric Hyperbolic Kleinian.Uniformisation
open scoped MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Jordan

variable {h : ℂ → ℂ}

/-- A holomorphic injection of the half-plane moves by `1` at height `y` less than a multiple of
`1 / y` times the distance to each omitted value. -/
theorem exists_forall_norm_sub_le :
    ∃ C > 0, ∀ h : ℂ → ℂ, DifferentiableOn ℂ h {z : ℂ | 0 < z.im} →
      InjOn h {z : ℂ | 0 < z.im} → ∀ z w : ℂ, 2 ≤ z.im → w ∉ h '' {z : ℂ | 0 < z.im} →
        ‖h (z + 1) - h z‖ * z.im ≤ C * ‖w - h z‖ := by
  obtain ⟨C, hC, hle⟩ := Univalent.exists_forall_le (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨C * 320, by positivity, fun h hd hi z w hz hw => ?_⟩
  have hy : 0 < z.im := by linarith
  have hin : ∀ u ∈ ball (0 : ℂ) 1, z + (z.im : ℂ) * u ∈ {z : ℂ | 0 < z.im} := fun u hu => by
    have h2 : |u.im| < 1 := (abs_im_le_norm u).trans_lt (mem_ball_zero_iff.1 hu)
    simp only [mem_ofPred_eq, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    nlinarith [(abs_lt.1 h2).1]
  have hgd : DifferentiableOn ℂ (fun u => h (z + (z.im : ℂ) * u)) (ball 0 1) :=
    hd.comp (by fun_prop) hin
  have hgi : InjOn (fun u => h (z + (z.im : ℂ) * u)) (ball 0 1) := fun u hu v hv he => by
    simpa [hy.ne'] using hi (hin u hu) (hin v hv) he
  have hn : ‖((z.im⁻¹ : ℝ) : ℂ)‖ = z.im⁻¹ := by
    rw [norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 := (hle _ hgd hgi ((z.im⁻¹ : ℝ) : ℂ) (by
    rw [mem_closedBall_zero_iff, hn, one_div]
    exact inv_anti₀ two_pos hz)).2.2
  have h2 := Univalent.norm_deriv_le_mul_norm_sub hgd hgi (w := w)
    fun ⟨u, hu, hu'⟩ => hw ⟨_, hin u hu, hu'⟩
  simp only [mul_zero, add_zero] at h1 h2
  rw [← ofReal_mul, mul_inv_cancel₀ hy.ne', ofReal_one, hn] at h1
  calc ‖h (z + 1) - h z‖ * z.im
      ≤ C * ‖deriv (fun u => h (z + (z.im : ℂ) * u)) 0‖ * z.im⁻¹ * z.im :=
        mul_le_mul_of_nonneg_right h1 hy.le
    _ = C * ‖deriv (fun u => h (z + (z.im : ℂ) * u)) 0‖ := by field_simp
    _ ≤ C * (320 * ‖w - h z‖) := mul_le_mul_of_nonneg_left h2 hC.le
    _ = C * 320 * ‖w - h z‖ := by ring

/-- An injection of the half-plane that carries the translation by `1` to an affine map with an
omitted value carries it to a translation, and is proper on horodiscs at `∞`. -/
theorem eq_one_and_tendsto_cocompact (hd : DifferentiableOn ℂ h {z : ℂ | 0 < z.im})
    (hi : InjOn h {z : ℂ | 0 < z.im}) {a b q : ℂ}
    (heq : ∀ z : ℂ, 0 < z.im → h (z + 1) = a * h z + b) (hq : q ∉ h '' {z : ℂ | 0 < z.im}) :
    a = 1 ∧ ∀ Y > 0, Tendsto h (cocompact ℂ ⊓ 𝓟 {z : ℂ | Y ≤ z.im}) (cocompact ℂ) := by
  obtain ⟨C, hC, hle⟩ := exists_forall_norm_sub_le
  have hshift : ∀ z : ℂ, 0 < z.im → z + 1 ∈ {z : ℂ | 0 < z.im} := fun z hz => by simpa
  have hmove : ∀ z : ℂ, 0 < z.im → h (z + 1) ≠ h z := fun z hz he => by
    simpa using hi (hshift z hz) hz he
  have ha : a = 1 := by
    by_contra ha
    have ha' : 1 - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
    have hw : b / (1 - a) ∉ h '' {z : ℂ | 0 < z.im} := by
      rintro ⟨z, hz, he⟩
      refine hmove z hz ?_
      rw [heq z hz, he]
      field_simp
      ring
    set y := C / ‖1 - a‖ + 2 with hy
    have hy2 : 2 ≤ y := le_add_of_nonneg_left (by positivity)
    have him : ((y : ℂ) * I).im = y := by simp
    have hyH : (y : ℂ) * I ∈ {z : ℂ | 0 < z.im} := by
      rw [mem_ofPred_eq, him]; linarith
    have h1 := hle h hd hi _ _ (him.symm ▸ hy2) hw
    have hpos : 0 < ‖b / (1 - a) - h ((y : ℂ) * I)‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 fun e => hw ⟨_, hyH, e.symm⟩)
    rw [heq _ hyH, show a * h ((y : ℂ) * I) + b - h ((y : ℂ) * I) =
      (1 - a) * (b / (1 - a) - h ((y : ℂ) * I)) by field_simp; ring, norm_mul, him,
      mul_right_comm] at h1
    have h2 := le_of_mul_le_mul_right h1 hpos
    rw [hy, mul_add, mul_div_cancel₀ _ (norm_ne_zero_iff.2 ha')] at h2
    linarith [norm_pos_iff.2 ha']
  subst ha
  simp only [one_mul] at heq
  have hb : b ≠ 0 := fun hb => by
    have hI : 0 < I.im := by simp
    exact hmove I hI (by rw [heq I hI, hb, add_zero])
  have hint : ∀ (n : ℤ) (z : ℂ), 0 < z.im → h (z + n) = h z + n * b := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ k hk =>
      intro z hz
      rw [Int.cast_add, Int.cast_one, ← add_assoc, heq _ (by simpa), hk z hz]
      ring
    | pred k hk =>
      intro z hz
      have := heq (z + ((-(k : ℤ) - 1 : ℤ) : ℂ)) (by simpa)
      rw [show z + ((-(k : ℤ) - 1 : ℤ) : ℂ) + 1 = z + ((-(k : ℤ) : ℤ) : ℂ) by push_cast; ring,
        hk z hz] at this
      push_cast at this ⊢
      linear_combination -this
  refine ⟨rfl, fun Y hY => ?_⟩
  rw [← Metric.cobounded_eq_cocompact (α := ℂ), ← tendsto_norm_atTop_iff_cobounded,
    Filter.tendsto_atTop]
  intro R
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
  set Y' := max (max 2 Y) (C * (|R| + ‖q‖) / ‖b‖) with hY'
  have hT : IsCompact (Icc (0 : ℝ) 1 ×ℂ Icc Y Y') := isCompact_Icc.reProdIm isCompact_Icc
  have hTH : Icc (0 : ℝ) 1 ×ℂ Icc Y Y' ⊆ {z : ℂ | 0 < z.im} :=
    fun z hz => hY.trans_le (mem_reProdIm.1 hz).2.1
  obtain ⟨M, hM⟩ := hT.exists_bound_of_continuousOn (hd.continuousOn.mono hTH)
  rw [eventually_inf_principal, cobounded_eq_cocompact]
  filter_upwards [(isCompact_Icc.reProdIm isCompact_Icc :
    IsCompact (Icc (-((|R| + |M|) / ‖b‖ + 1)) ((|R| + |M|) / ‖b‖ + 1) ×ℂ
      Icc Y Y')).compl_mem_cocompact] with z hz hzY
  rcases le_or_gt Y' z.im with hbig | hsmall
  · have h2 : 2 ≤ z.im := ((le_max_left _ _).trans (le_max_left _ _)).trans hbig
    have h3 : C * (|R| + ‖q‖) / ‖b‖ ≤ z.im := (le_max_right _ _).trans hbig
    have h1 := hle h hd hi z q h2 hq
    rw [heq z (by linarith), add_sub_cancel_left] at h1
    rw [div_le_iff₀ hb0] at h3
    have h4 : C * (|R| + ‖q‖) ≤ C * (‖q‖ + ‖h z‖) :=
      (h3.trans (le_of_eq (mul_comm _ _))).trans
        (h1.trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hC.le))
    linarith [le_of_mul_le_mul_left h4 hC, le_abs_self R]
  · have hre : (|R| + |M|) / ‖b‖ + 1 < |z.re| := by
      by_contra! hle'
      exact hz (mem_reProdIm.2 ⟨abs_le.1 hle', hzY, hsmall.le⟩)
    set n := ⌊z.re⌋
    have hz0 : z - n ∈ Icc (0 : ℝ) 1 ×ℂ Icc Y Y' :=
      mem_reProdIm.2 ⟨⟨by simp [n], by simpa [n] using (Int.fract_lt_one z.re).le⟩, by simpa using hzY,
        by simpa using hsmall.le⟩
    have h1 := hint n (z - n) (hTH hz0)
    rw [sub_add_cancel] at h1
    have h2 : |z.re| - 1 ≤ |(n : ℝ)| := by
      have := abs_sub_abs_le_abs_sub z.re (n : ℝ)
      have h3 : |z.re - n| ≤ 1 :=
        abs_le.2 ⟨by linarith [Int.floor_le z.re], by linarith [Int.lt_floor_add_one z.re]⟩
      linarith
    have h4 : ‖(n : ℂ) * b‖ ≤ ‖h z‖ + ‖h (z - n)‖ := by
      rw [show (n : ℂ) * b = h z - h (z - n) by rw [h1]; ring]
      exact norm_sub_le _ _
    rw [norm_mul, norm_intCast] at h4
    have h5 : |R| + |M| < |(n : ℝ)| * ‖b‖ := by
      rw [← div_lt_iff₀ hb0]; linarith
    linarith [hM _ hz0, le_abs_self M, le_abs_self R]

/-- An injection of the half-plane missing two points of the sphere which carries the translation
by `1` to a Möbius transformation tends to one point along every horodisc at `∞`. -/
theorem exists_tendsto_translation (hd : DifferentiableOn ℂ h {z : ℂ | 0 < z.im})
    (hi : InjOn h {z : ℂ | 0 < z.im})
    (hnt : (((↑) ∘ h) '' {z : ℂ | 0 < z.im} : Set (OnePoint ℂ))ᶜ.Nontrivial) {g : SL(2, ℂ)}
    (heq : ∀ z : ℂ, 0 < z.im → (h (z + 1) : OnePoint ℂ) = moebiusAtInfinity g (h z)) :
    ∃ P : OnePoint ℂ, ∀ Y > 0,
      Tendsto (fun z => (h z : OnePoint ℂ)) (cocompact ℂ ⊓ 𝓟 {z : ℂ | Y ≤ z.im}) (𝓝 P) := by
  -- a conjugate of `g` fixes `∞`
  obtain ⟨m, hm⟩ : ∃ m : SL(2, ℂ), (m * g * m⁻¹) 1 0 = 0 := by
    obtain ⟨k, hk⟩ := Hyperbolic.exists_conj_apply_zero_one_eq_zero g
    let J : SL(2, ℂ) := ⟨!![0, 1; -1, 0], by simp⟩
    refine ⟨J⁻¹ * k⁻¹, ?_⟩
    rw [show J⁻¹ * k⁻¹ * g * (J⁻¹ * k⁻¹)⁻¹ = J⁻¹ * (k⁻¹ * g * k) * J by group,
      (Hyperbolic.conj_entries J _).2.1, hk]
    simp [J]
  have hdet : (m * g * m⁻¹) 0 0 * (m * g * m⁻¹) 1 1 = 1 := by
    have := (m * g * m⁻¹).det_coe
    rw [Matrix.det_fin_two, hm, mul_zero, sub_zero] at this
    exact this
  set N := m * g * m⁻¹
  have hNne : N 1 1 ≠ 0 := fun e => by simp [e] at hdet
  have hconj : ∀ x, moebiusAtInfinity m (moebiusAtInfinity g x) =
      moebiusAtInfinity N (moebiusAtInfinity m x) := fun x => by
    simp only [N, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply]
  -- the fixed point at `∞` is omitted
  have hfin : ∀ z : ℂ, 0 < z.im → m 1 0 * h z + m 1 1 ≠ 0 := by
    intro z hz e
    have h1 : moebiusAtInfinity m (h (z + 1)) = moebiusAtInfinity m (h z) := by
      rw [heq z hz, hconj, moebiusAtInfinity_coe_pole e, moebiusAtInfinity_infty, if_pos hm]
    have := hi (show z + 1 ∈ {z : ℂ | 0 < z.im} by simpa) hz
      (OnePoint.coe_injective ((moebiusHomeomorph m).injective h1))
    simp at this
  set k : ℂ → ℂ := fun z => (m 0 0 * h z + m 0 1) / (m 1 0 * h z + m 1 1)
  have hk : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity m (h z) = (k z : OnePoint ℂ) :=
    fun z hz => moebiusAtInfinity_coe_div (hfin z hz)
  have hkd : DifferentiableOn ℂ k {z : ℂ | 0 < z.im} :=
    ((hd.const_mul _).add_const _).div ((hd.const_mul _).add_const _) hfin
  have hki : InjOn k {z : ℂ | 0 < z.im} := fun z hz w hw e => hi hz hw
    (OnePoint.coe_injective ((moebiusHomeomorph m).injective
      (show moebiusAtInfinity m (h z) = moebiusAtInfinity m (h w) by
        rw [hk z hz, hk w hw, e])))
  have hkeq : ∀ z : ℂ, 0 < z.im → k (z + 1) = N 0 0 / N 1 1 * k z + N 0 1 / N 1 1 := by
    intro z hz
    have h1 : (k (z + 1) : OnePoint ℂ) = moebiusAtInfinity N (k z) := by
      rw [← hk (z + 1) (by simpa), ← hk z hz, heq z hz, hconj]
    rw [moebiusAtInfinity_coe_div (by rw [hm]; simpa using hNne), hm] at h1
    rw [OnePoint.coe_injective h1, zero_mul, zero_add, div_mul_eq_mul_div, ← add_div]
  obtain ⟨q, hq⟩ : ∃ q : ℂ, q ∉ k '' {z : ℂ | 0 < z.im} := by
    obtain ⟨x, hx, hx'⟩ := hnt.exists_ne (moebiusAtInfinity m⁻¹ ∞)
    obtain ⟨q, hq⟩ := OnePoint.ne_infty_iff_exists.1 fun e : moebiusAtInfinity m x = ∞ =>
      hx' (by rw [← e, moebiusAtInfinity_inv_apply])
    refine ⟨q, fun ⟨z, hz, e⟩ => hx ⟨z, hz, (moebiusHomeomorph m).injective ?_⟩⟩
    simp [hk z hz, e, hq]
  refine ⟨moebiusAtInfinity m⁻¹ ∞, fun Y hY => ?_⟩
  have h1 : Tendsto (fun z => (k z : OnePoint ℂ)) (cocompact ℂ ⊓ 𝓟 {z : ℂ | Y ≤ z.im})
      (𝓝 ∞) :=
    OnePoint.tendsto_coe_infty.comp
      (by rw [coclosedCompact_eq_cocompact]; exact (eq_one_and_tendsto_cocompact hkd hki hkeq hq).2 Y hY)
  refine (((continuous_moebiusAtInfinity m⁻¹).tendsto ∞).comp h1).congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
  rw [Function.comp_apply, ← hk z (hY.trans_le hz), moebiusAtInfinity_inv_apply]

/-- The horodisc of height `Y` at the image of `∞` under a matrix. -/
def horodisc (M : SL(2, ℂ)) (Y : ℝ) : Set (OnePoint ℂ) :=
  moebiusAtInfinity M '' ((↑) '' {z : ℂ | Y ≤ z.im})

/-- The translates of a point run into the cusp inside a horodisc. -/
theorem tendsto_add_natCast_horodisc (M : SL(2, ℂ)) {Y : ℝ} {z : ℂ} (hz : Y ≤ z.im) :
    Tendsto (fun n : ℕ => moebiusAtInfinity M ((z + n : ℂ) : OnePoint ℂ)) atTop
      (𝓝[horodisc M Y] moebiusAtInfinity M ∞) := by
  refine tendsto_nhdsWithin_iff.2 ⟨((continuous_moebiusAtInfinity M).tendsto ∞).comp ?_,
    .of_forall fun n => mem_image_of_mem _ (mem_image_of_mem _ (by simpa using hz))⟩
  refine OnePoint.tendsto_coe_infty.comp ?_
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono (fun n => ?_)
    (tendsto_atTop_add_const_right atTop (-‖z‖) tendsto_natCast_atTop_atTop)
  have := norm_sub_le (z + n) z
  rw [add_sub_cancel_left, norm_natCast] at this
  linarith

/-- An equivariant map of the half-plane, univalent in some coordinates and missing two points,
tends to one point along the horodiscs at a parabolic point. -/
theorem exists_tendsto_horodisc (hd : DifferentiableOn ℂ h {z : ℂ | 0 < z.im})
    (hi : InjOn h {z : ℂ | 0 < z.im}) {φ : OnePoint ℂ → OnePoint ℂ} {A M g : SL(2, ℂ)}
    (hφ : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity A (φ z) = h z)
    (hnt : (φ '' upperSphere)ᶜ.Nontrivial)
    (hM : moebiusAtInfinity M '' upperSphere = upperSphere)
    (hg : ∀ z : ℂ, 0 < z.im → φ (moebiusAtInfinity M ((z + 1 : ℂ) : OnePoint ℂ)) =
      moebiusAtInfinity g (φ (moebiusAtInfinity M z))) :
    ∃ P, ∀ Y > 0, Tendsto φ (𝓝[horodisc M Y] moebiusAtInfinity M ∞) (𝓝 P) := by
  have hMz : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity M z ∈ upperSphere := fun z hz =>
    hM ▸ mem_image_of_mem _ (coe_mem_upperSphere.2 hz)
  have hden : ∀ z : ℂ, 0 < z.im → M 1 0 * z + M 1 1 ≠ 0 := fun z hz e =>
    infty_notMem_upperSphere (moebiusAtInfinity_coe_pole e ▸ hMz z hz)
  set μ : ℂ → ℂ := fun z => (M 0 0 * z + M 0 1) / (M 1 0 * z + M 1 1)
  have hμ : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity M z = (μ z : OnePoint ℂ) := fun z hz =>
    moebiusAtInfinity_coe_div (hden z hz)
  have hμH : MapsTo μ {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} := fun z hz =>
    coe_mem_upperSphere.1 (hμ z hz ▸ hMz z hz)
  have hμd : DifferentiableOn ℂ μ {z : ℂ | 0 < z.im} :=
    (Differentiable.differentiableOn (by fun_prop)).div
      (Differentiable.differentiableOn (by fun_prop)) hden
  have hμi : InjOn μ {z : ℂ | 0 < z.im} := fun z hz w hw e =>
    OnePoint.coe_injective ((moebiusHomeomorph M).injective
      (show moebiusAtInfinity M z = moebiusAtInfinity M w by rw [hμ z hz, hμ w hw, e]))
  have hφμ : ∀ z : ℂ, 0 < z.im →
      ((h ∘ μ) z : OnePoint ℂ) = moebiusAtInfinity A (φ (moebiusAtInfinity M z)) :=
    fun z hz => by rw [hμ z hz, hφ _ (hμH hz), Function.comp_apply]
  obtain ⟨P, hP⟩ := exists_tendsto_translation (h := h ∘ μ) (hd.comp hμd hμH)
    (hi.comp hμi hμH) (g := A * g * A⁻¹) (by
      obtain ⟨x, hx, y, hy, hxy⟩ := hnt
      have hmiss : ∀ v, v ∈ (φ '' upperSphere)ᶜ → moebiusAtInfinity A v ∈
          (((↑) ∘ (h ∘ μ)) '' {z : ℂ | 0 < z.im} : Set (OnePoint ℂ))ᶜ := by
        rintro v hv ⟨z, hz, e⟩
        rw [Function.comp_apply, hφμ z hz] at e
        exact hv ⟨_, hMz z hz, (moebiusHomeomorph A).injective e⟩
      exact ⟨_, hmiss x hx, _, hmiss y hy, fun e => hxy ((moebiusHomeomorph A).injective e)⟩)
    fun z hz => by
      rw [hφμ z hz, hφμ (z + 1) (by simpa), hg z hz]
      simp only [moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply]
  refine ⟨moebiusAtInfinity A⁻¹ P, fun Y hY => ?_⟩
  have hnh : 𝓝[horodisc M Y] moebiusAtInfinity M ∞ ≤ map (fun z : ℂ => moebiusAtInfinity M z)
      (cocompact ℂ ⊓ 𝓟 {z : ℂ | Y ≤ z.im}) := by
    intro s hs
    rw [mem_map, mem_inf_principal, ← coclosedCompact_eq_cocompact,
      ← OnePoint.comap_coe_nhds_infty] at hs
    obtain ⟨t, ht, hts⟩ := hs
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨moebiusHomeomorph M '' t, ?_, ?_⟩
    · exact (moebiusHomeomorph M).isOpenMap.image_mem_nhds ht
    · rintro _ ⟨⟨x, hx, rfl⟩, _, ⟨z, hz, rfl⟩, e⟩
      obtain rfl := (moebiusHomeomorph M).injective (a₁ := (z : OnePoint ℂ)) e
      exact hts hx hz
  refine (tendsto_map'_iff.2 ?_).mono_left hnh
  refine (((continuous_moebiusAtInfinity A⁻¹).tendsto P).comp (hP Y hY)).congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
  rw [Function.comp_apply, hφμ z (hY.trans_le hz), moebiusAtInfinity_inv_apply,
    Function.comp_apply]

end Kleinian.Jordan

end
