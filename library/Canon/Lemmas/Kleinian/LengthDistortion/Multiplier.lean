/-
A quasiconformal conjugacy of two dilations of the half-plane distorts lengths by a bounded factor.
-/
import Canon.Lemmas.Kleinian.Uniformisation.Dilatation
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Wolpert's length distortion lemma

A map of the strip `0 < im w < π` which commutes with translations by `l` and `l'` and has
dilatation at most `k` satisfies `|l'| ≤ (1 + k) / (1 - k) * |l|`: every horizontal segment of
length `l` is carried to an arc of length at least `|l'|`, and the square of the length of an
image vector is bounded by the Jacobian, whose integral is the area of a fundamental domain.
Only a locally uniform approximation of the map by smooth maps of dilatation at most `k` is used,
so the lemma holds for the homeomorphisms that are such limits.
With the exponential map this compares the multipliers of two hyperbolic transformations of the
half-plane conjugated by a map of bounded dilatation: the lengths of the corresponding closed
geodesics differ at most by that factor.

## Main definitions

* `Kleinian.LengthDistortion.IsDilatationLimit`: limits of maps of dilatation at most `k`.

## Main results

* `Kleinian.LengthDistortion.abs_translation_le`: the strip.
* `Kleinian.LengthDistortion.abs_log_multiplier_le`: the half-plane.
-/

open Complex Filter MeasureTheory Metric Set Topology
open StableMappingClass.Moduli Kleinian.Uniformisation
open scoped ENNReal

noncomputable section

namespace Kleinian.LengthDistortion

/-- `f` is uniformly on each compact subset of `H` a limit of injective maps of open subsets of `H`
into `H` with dilatation at most `k`. -/
def IsDilatationLimit (k : ℝ) (f : ℂ → ℂ) (H : Set ℂ) : Prop :=
  ∀ K ⊆ H, IsCompact K → ∀ ε > (0 : ℝ), ∃ (g : ℂ → ℂ) (U : Set ℂ) (μ : ℂ → ℂ),
    IsOpen U ∧ K ⊆ U ∧ U ⊆ H ∧ IsDilatationOn μ g U ∧ (∀ z ∈ U, ‖μ z‖ ≤ k) ∧ InjOn g U ∧
      MapsTo g U H ∧ ∀ z ∈ K, dist (g z) (f z) < ε

/-- The horizontal strip of height `π`, the logarithm of the upper half-plane. -/
def strip : Set ℂ :=
  {w | w.im ∈ Ioo 0 Real.pi}

/-- The strip is open. -/
theorem isOpen_strip : IsOpen strip :=
  isOpen_Ioo.preimage continuous_im

/-- The piece of the strip over `(a, b]`. -/
def piece (a b : ℝ) : Set ℂ :=
  {w | w.re ∈ Ioc a b ∧ w.im ∈ Ioo 0 Real.pi}

/-- A piece of the strip is measurable. -/
theorem measurableSet_piece (a b : ℝ) : MeasurableSet (piece a b) :=
  (measurable_re measurableSet_Ioc).inter (measurable_im measurableSet_Ioo)

/-- A piece of the strip is carried to a product of intervals. -/
theorem piece_eq (a b : ℝ) :
    piece a b = measurableEquivRealProd ⁻¹' (Ioc a b ×ˢ Ioo 0 Real.pi) := by
  ext w
  simp [piece, measurableEquivRealProd_apply]

/-- The area of a piece of the strip. -/
theorem volume_piece (a b : ℝ) :
    volume (piece a b) = ENNReal.ofReal (b - a) * ENNReal.ofReal Real.pi := by
  rw [piece_eq, volume_preserving_equiv_real_prod.measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo, sub_zero]

/-- A measurable part of the strip whose translates by the multiples of `L` are disjoint is no
larger than a fundamental domain. -/
theorem volume_le_of_translates_disjoint {E : Set ℂ} (hE : MeasurableSet E) (hsub : E ⊆ strip)
    {L : ℝ} (hL : 0 < L)
    (hdisj : ∀ (n : ℤ), ∀ x ∈ E, ∀ y ∈ E, x = y + (n * L : ℝ) → n = 0) :
    volume E ≤ ENNReal.ofReal L * ENNReal.ofReal Real.pi := by
  let P : ℤ → Set ℂ := fun n => E ∩ piece (n * L) ((n + 1) * L)
  let Q : ℤ → Set ℂ := fun n => (fun w : ℂ => w + (n * L : ℝ)) ⁻¹' P n
  have hcover : E ⊆ ⋃ n, P n := fun w hw => by
    refine mem_iUnion.2 ⟨⌈w.re / L⌉ - 1, hw, ⟨?_, ?_⟩, hsub hw⟩
    · have := Int.ceil_lt_add_one (w.re / L)
      have h2 : (⌈w.re / L⌉ : ℝ) - 1 < w.re / L := by linarith
      have := (lt_div_iff₀ hL).1 h2
      push_cast
      linarith
    · have h2 := (div_le_iff₀ hL).1 (Int.le_ceil (w.re / L))
      push_cast
      linarith
  have hQm : ∀ n, MeasurableSet (Q n) := fun n =>
    (hE.inter (measurableSet_piece _ _)).preimage (measurable_id.add_const _)
  have hQsub : (⋃ n, Q n) ⊆ piece 0 L := by
    refine iUnion_subset fun n w hw => ?_
    obtain ⟨-, ⟨h1, h2⟩, h3⟩ := hw
    simp only [add_re, add_im, ofReal_re, ofReal_im, add_zero] at h1 h2 h3
    exact ⟨⟨by linarith, by linarith⟩, h3⟩
  have hQd : Pairwise (Function.onFun Disjoint Q) := by
    intro m n hmn
    refine Set.disjoint_left.2 fun w hm hn => hmn ?_
    have := hdisj (m - n) _ hm.1 _ hn.1 (by push_cast; ring)
    omega
  calc volume E ≤ ∑' n, volume (P n) := (measure_mono hcover).trans (measure_iUnion_le P)
    _ = ∑' n, volume (Q n) := by
      refine tsum_congr fun n => ?_
      exact (measure_preimage_add_right volume _ _).symm
    _ = volume (⋃ n, Q n) := (measure_iUnion hQd hQm).symm
    _ ≤ volume (piece 0 L) := measure_mono hQsub
    _ = _ := by rw [volume_piece, sub_zero]

/-- The length of the image of a horizontal vector under a map of dilatation at most `k` is
bounded by the Jacobian. -/
theorem norm_apply_one_le {k : ℝ} (hk : k < 1) {μ f : ℂ → ℂ} {U : Set ℂ}
    (h : IsDilatationOn μ f U) {z : ℂ} (hz : z ∈ U) (hμ : ‖μ z‖ ≤ k) :
    ‖fderiv ℝ f z 1‖ ≤ |(fderiv ℝ f z).det| / 2 + (1 + k) / (1 - k) / 2 := by
  have hk0 : 0 ≤ k := (norm_nonneg _).trans hμ
  set a := ‖wirtinger f z‖
  set b := ‖wirtingerBar f z‖
  have hb : b ≤ k * a := by
    rw [show b = ‖μ z‖ * a by simp only [b, a, h.equation z hz, norm_mul]]
    exact mul_le_mul_of_nonneg_right hμ (norm_nonneg _)
  have hn : ‖fderiv ℝ f z 1‖ ≤ (1 + k) * a := by
    rw [fderiv_apply_one_eq]
    exact (norm_add_le _ _).trans (by linarith)
  have hdet : (fderiv ℝ f z).det = a ^ 2 - b ^ 2 := by
    rw [det_fderiv, normSq_eq_norm_sq, normSq_eq_norm_sq]
  set K := (1 + k) / (1 - k)
  have hK : 0 < K := div_pos (by linarith) (by linarith)
  have h1 : ((1 + k) * a) ^ 2 ≤ K * |(fderiv ℝ f z).det| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) hK.le)
    rw [hdet, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith [mul_self_le_mul_self (norm_nonneg _ : (0 : ℝ) ≤ b) hb]
  nlinarith [sq_nonneg ((1 + k) * a - K)]

/-- The variation of a map along a horizontal segment is at most the integral of the length of the
image of the unit vector. -/
theorem ofReal_le_lintegral_segment {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 1 g U) {a b : ℝ} (hab : a ≤ b) {y : ℝ}
    (hmem : ∀ x ∈ Icc a b, (x + y * I : ℂ) ∈ U) :
    ENNReal.ofReal ‖g (b + y * I) - g (a + y * I)‖ ≤
      ∫⁻ x in Icc a b, ENNReal.ofReal ‖fderiv ℝ g (x + y * I) 1‖ := by
  have hline : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (t + y * I : ℂ)) 1 x := fun x => by
    simpa using ((hasDerivAt_id x).ofReal_comp).add_const ((y : ℂ) * I)
  have hd : ∀ x ∈ Icc a b,
      HasDerivAt (fun t : ℝ => g (t + y * I)) (fderiv ℝ g (x + y * I) 1) x := fun x hx =>
    (((hg.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hmem x hx))).hasFDerivAt).comp_hasDerivAt x (hline x)
  have hc : ContinuousOn (fun x : ℝ => fderiv ℝ g (x + y * I) 1) (Icc a b) :=
    ((hg.continuousOn_fderiv_of_isOpen hU le_rfl).comp (by fun_prop) hmem).clm_apply
      continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx)) (hc.intervalIntegrable_of_Icc hab)
  refine (ENNReal.ofReal_le_ofReal (hftc ▸ intervalIntegral.norm_integral_le_integral_norm hab :
    ‖g (b + y * I) - g (a + y * I)‖ ≤ ∫ x in a..b, ‖fderiv ℝ g (x + y * I) 1‖)).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal (hc.norm.integrableOn_Icc)
      (Eventually.of_forall fun x => norm_nonneg _)]

/-- Adding a multiple of the period to the point adds that multiple of the period to the image. -/
theorem apply_add_int_mul {F : ℂ → ℂ} {l L : ℝ} (hper : ∀ w ∈ strip, F (w + l) = F w + L)
    (n : ℤ) : ∀ w ∈ strip, F (w + (n * l : ℝ)) = F w + (n * L : ℝ) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    intro w hw
    have h := hper (w + ((m : ℝ) * l : ℝ)) (by simpa [strip] using hw)
    push_cast at ih h ⊢
    rw [add_mul, one_mul, ← add_assoc, h, ih w hw]
    ring
  | pred m ih =>
    intro w hw
    have h := hper (w + ((-(m : ℝ) - 1) * l : ℝ)) (by simpa [strip] using hw)
    push_cast at ih h ⊢
    rw [show w + (-(m : ℂ) - 1) * l + l = w + -(m : ℂ) * l by ring, ih w hw] at h
    linear_combination -h

/-- The area of the image of a compact part of a fundamental domain. -/
theorem volume_image_le {F : ℂ → ℂ} (hc : ContinuousOn F strip) (hm : MapsTo F strip strip)
    (hinj : InjOn F strip) {l L : ℝ} (hl : 0 < l) (hL : L ≠ 0)
    (hper : ∀ w ∈ strip, F (w + l) = F w + L) {D : Set ℂ} (hD : IsCompact D)
    (hDl : D ⊆ piece 0 l) : volume (F '' D) ≤ ENNReal.ofReal |L| * ENNReal.ofReal Real.pi := by
  have hDs : D ⊆ strip := fun w hw => (hDl hw).2
  refine volume_le_of_translates_disjoint
    (hD.image_of_continuousOn (hc.mono hDs)).isClosed.measurableSet
    (image_subset_iff.2 fun w hw => hm (hDs hw)) (abs_pos.2 hL) ?_
  rintro n _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  obtain ⟨m, hm, hmn⟩ : ∃ m : ℤ, (n : ℝ) * |L| = m * L ∧ (m = 0 → n = 0) := by
    rcases abs_choice L with h | h <;> rw [h]
    · exact ⟨n, rfl, id⟩
    · exact ⟨-n, by push_cast; ring, by omega⟩
  rw [hm] at hxy
  refine hmn ?_
  have hy' : y + (m * l : ℝ) ∈ strip := by simpa [strip] using hDs hy
  rw [← apply_add_int_mul hper m y (hDs hy)] at hxy
  have := congrArg re (hinj (hDs hx) hy' hxy)
  simp only [add_re, ofReal_re] at this
  have h1 := (hDl hx).1.1
  have h2 := (hDl hx).1.2
  have h3 := (hDl hy).1.1
  have h4 := (hDl hy).1.2
  have h5 : (m : ℝ) < 1 := by nlinarith
  have h6 : (-1 : ℝ) < m := by nlinarith
  norm_cast at h5 h6
  omega

/-- The inequality for a positive translation length on a band of the strip. -/
theorem band_translation_le {k : ℝ} (h₀ : 0 ≤ k) (hk : k < 1) {F : ℂ → ℂ}
    (hF : IsDilatationLimit k F strip) (hc : ContinuousOn F strip) (hm : MapsTo F strip strip)
    (hinj : InjOn F strip) {l L : ℝ} (hl : 0 < l) (hL : L ≠ 0)
    (hper : ∀ w ∈ strip, F (w + l) = F w + L) {a : ℝ} (ha : 0 < a) (ha' : a < Real.pi / 2) :
    |L| * (Real.pi - 2 * a) ≤ |L| * Real.pi / 2 + (1 + k) / (1 - k) * l * Real.pi / 2 := by
  set K := (1 + k) / (1 - k)
  have hK : 0 ≤ K := div_nonneg (by linarith) (by linarith)
  refine le_of_forall_pos_le_add fun e he => ?_
  set η := e / (5 * Real.pi) with hη
  have hη0 : 0 < η := by positivity
  -- a margin in the horizontal direction
  have hband : Icc (0 : ℝ) l ×ℂ Icc a (Real.pi - a) ⊆ strip := fun w hw =>
    ⟨ha.trans_le hw.2.1, hw.2.2.trans_lt (by linarith)⟩
  have hbandc : IsCompact (Icc (0 : ℝ) l ×ℂ Icc a (Real.pi - a)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨d, hd, hdu⟩ := Metric.uniformContinuousOn_iff.1
    (hbandc.uniformContinuousOn_of_continuous (hc.mono hband)) η hη0
  set δ := min (d / 2) (l / 3) with hδ
  have hδ0 : 0 < δ := lt_min (half_pos hd) (by positivity)
  have hδd : δ < d := (min_le_left _ _).trans_lt (half_lt_self hd)
  have hδl : δ ≤ l / 3 := min_le_right _ _
  set D := Icc δ (l - δ) ×ℂ Icc a (Real.pi - a) with hD
  have hDc : IsCompact D := isCompact_Icc.reProdIm isCompact_Icc
  have hDl : D ⊆ piece 0 l := fun w hw =>
    ⟨⟨hδ0.trans_le hw.1.1, hw.1.2.trans (by linarith)⟩, ha.trans_le hw.2.1,
      hw.2.2.trans_lt (by linarith)⟩
  have hDs : D ⊆ strip := fun w hw => (hDl hw).2
  -- the smooth map
  have hFD := hDc.image_of_continuousOn (hc.mono hDs)
  obtain ⟨r, hr, hvol⟩ : ∃ r > 0, volume (cthickening r (F '' D)) <
      volume (F '' D) + ENNReal.ofReal (η * Real.pi) := by
    have h := (tendsto_measure_cthickening_of_isCompact (μ := volume) hFD).eventually
      (gt_mem_nhds (ENNReal.lt_add_right hFD.measure_lt_top.ne
        (ENNReal.ofReal_pos.2 (by positivity : 0 < η * Real.pi)).ne'))
    obtain ⟨r, hr, hr'⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (α := ℝ) (a := 0) (s := Ioi 0))).exists
    exact ⟨r, hr', hr⟩
  obtain ⟨g, U, μ, hU, hDU, -, hg, hμ, hgi, -, hclose⟩ := hF D hDs hDc (min r η) (lt_min hr hη0)
  have hdiff : ∀ w ∈ D, HasFDerivWithinAt g (fderiv ℝ g w) D w := fun w hw =>
    ((hg.differentiableAt hU (hDU hw)).hasFDerivAt).hasFDerivWithinAt
  have harea : ∫⁻ w in D, ENNReal.ofReal |(fderiv ℝ g w).det| ≤
      ENNReal.ofReal |L| * ENNReal.ofReal Real.pi + ENNReal.ofReal (η * Real.pi) := by
    rw [lintegral_abs_det_fderiv_eq_addHaar_image volume hDc.isClosed.measurableSet hdiff
      (hgi.mono hDU)]
    refine (measure_mono ?_).trans (hvol.le.trans
      (add_le_add (volume_image_le hc hm hinj hl hL hper hDc hDl) le_rfl))
    rintro _ ⟨w, hw, rfl⟩
    exact mem_cthickening_of_dist_le _ (F w) r _ (mem_image_of_mem F hw)
      ((hclose w hw).le.trans (min_le_left _ _))
  have hlow : ∀ y ∈ Icc a (Real.pi - a), ENNReal.ofReal (|L| - 4 * η) ≤
      ∫⁻ x in Icc δ (l - δ), ENNReal.ofReal ‖fderiv ℝ g (x + y * I) 1‖ := fun y hy => by
    have hmem : ∀ x ∈ Icc δ (l - δ), (x + y * I : ℂ) ∈ D := fun x hx =>
      ⟨by simpa using hx, by simpa using hy⟩
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_le_lintegral_segment hU hg.contDiffOn
      (by linarith) fun x hx => hDU (hmem x hx))
    have hin : ∀ t ∈ Icc (0 : ℝ) l, (t + y * I : ℂ) ∈ Icc (0 : ℝ) l ×ℂ Icc a (Real.pi - a) :=
      fun t ht => ⟨by simpa using ht, by simpa using hy⟩
    have hmove : ∀ t ∈ Icc (0 : ℝ) l, ∀ t' ∈ Icc (0 : ℝ) l, dist t t' < d →
        ‖F (t + y * I) - F (t' + y * I)‖ < η := fun t ht t' ht' htt => by
      rw [← dist_eq_norm]
      exact hdu _ (hin t ht) _ (hin t' ht') (by
        rw [dist_add_right, isometry_ofReal.dist_eq]; exact htt)
    have h1 := hmove (l - δ) ⟨by linarith, by linarith⟩ l ⟨hl.le, le_rfl⟩
      (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ0]; exact hδd)
    have h2 := hmove δ ⟨hδ0.le, by linarith⟩ 0 ⟨le_rfl, hl.le⟩
      (by rwa [Real.dist_eq, sub_zero, abs_of_pos hδ0])
    have h3 : ‖g ((l - δ : ℝ) + y * I) - F ((l - δ : ℝ) + y * I)‖ ≤ η := by
      rw [← dist_eq_norm]
      exact (hclose _ (hmem _ ⟨by linarith, le_rfl⟩)).le.trans (min_le_right _ _)
    have h4 : ‖g ((δ : ℝ) + y * I) - F ((δ : ℝ) + y * I)‖ ≤ η := by
      rw [← dist_eq_norm]
      exact (hclose _ (hmem _ ⟨le_rfl, by linarith⟩)).le.trans (min_le_right _ _)
    have h5 : |L| = ‖F ((l : ℝ) + y * I) - F ((0 : ℝ) + y * I)‖ := by
      rw [ofReal_zero, zero_add, add_comm (l : ℂ), hper _ (hband (by simpa using hin 0 ⟨le_rfl, hl.le⟩))]
      simp
    have h6 : ∀ A B C D E G : ℂ, ‖A - B‖ ≤ ‖C - A‖ + ‖E - C‖ + ‖E - G‖ + ‖G - D‖ + ‖D - B‖ :=
      fun A B C D E G => by
        linarith [norm_sub_le_norm_sub_add_norm_sub A C B, norm_sub_le_norm_sub_add_norm_sub C E B,
          norm_sub_le_norm_sub_add_norm_sub E G B, norm_sub_le_norm_sub_add_norm_sub G D B,
          norm_sub_rev C A, norm_sub_rev C E]
    have := h6 (F ((l : ℝ) + y * I)) (F ((0 : ℝ) + y * I)) (F ((l - δ : ℝ) + y * I))
      (F ((δ : ℝ) + y * I)) (g ((l - δ : ℝ) + y * I)) (g ((δ : ℝ) + y * I))
    linarith [h5, h1.le, h2.le]
  set G : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal ‖fderiv ℝ g w 1‖
  have hgm : Measurable G := (measurable_fderiv_apply_const ℝ g 1).norm.ennreal_ofReal
  have hDeq : D = measurableEquivRealProd ⁻¹' (Icc δ (l - δ) ×ˢ Icc a (Real.pi - a)) := by
    ext w
    simp [D, Complex.mem_reProdIm, measurableEquivRealProd_apply]
    tauto
  have hlower : ENNReal.ofReal (|L| - 4 * η) * ENNReal.ofReal (Real.pi - 2 * a) ≤
      ∫⁻ w in D, G w := by
    have he := (volume_preserving_equiv_real_prod.symm measurableEquivRealProd).setLIntegral_comp_preimage
      hDc.isClosed.measurableSet hgm
    rw [← he, hDeq, ← preimage_comp, MeasurableEquiv.self_comp_symm, preimage_id,
      Measure.volume_eq_prod,
      setLIntegral_prod_symm (fun a => G (measurableEquivRealProd.symm a))
        (hgm.comp measurableEquivRealProd.symm.measurable).aemeasurable]
    calc ENNReal.ofReal (|L| - 4 * η) * ENNReal.ofReal (Real.pi - 2 * a)
        = ∫⁻ _ in Icc a (Real.pi - a), ENNReal.ofReal (|L| - 4 * η) := by
          rw [setLIntegral_const, Real.volume_Icc, show Real.pi - a - a = Real.pi - 2 * a by ring]
      _ ≤ _ := by
        refine setLIntegral_mono' measurableSet_Icc fun y hy => ?_
        refine (hlow y hy).trans (le_of_eq ?_)
        refine setLIntegral_congr_fun measurableSet_Icc fun x _ => ?_
        simp only [G]
        congr 4
        refine (Complex.ext ?_ ?_) <;> simp [measurableEquivRealProd]
  have hupper : ∫⁻ w in D, G w ≤ ENNReal.ofReal (1 / 2) *
      (ENNReal.ofReal |L| * ENNReal.ofReal Real.pi + ENNReal.ofReal (η * Real.pi)) +
      ENNReal.ofReal (K / 2) * (ENNReal.ofReal l * ENNReal.ofReal Real.pi) := by
    calc ∫⁻ w in D, G w
        ≤ ∫⁻ w in D, (ENNReal.ofReal (1 / 2) * ENNReal.ofReal |(fderiv ℝ g w).det| +
            ENNReal.ofReal (K / 2)) := by
          refine setLIntegral_mono' hDc.isClosed.measurableSet fun w hw => ?_
          rw [← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (le_of_le_of_eq
            (norm_apply_one_le hk hg (hDU hw) (hμ w (hDU hw))) (by ring))
      _ ≤ _ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            setLIntegral_const]
          gcongr
          exact (measure_mono hDl).trans_eq (by rw [volume_piece, sub_zero])
  have h := hlower.trans hupper
  rw [← ENNReal.ofReal_mul' (by linarith), ← ENNReal.ofReal_mul (abs_nonneg L),
    ← ENNReal.ofReal_mul hl.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have h7 : η * (4 * (Real.pi - 2 * a) + Real.pi / 2) ≤ e := by
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  nlinarith [h, h7, he]

/-- The inequality for a positive translation length. -/
theorem translation_le {k : ℝ} (h₀ : 0 ≤ k) (hk : k < 1) {F : ℂ → ℂ}
    (hF : IsDilatationLimit k F strip) (hc : ContinuousOn F strip) (hm : MapsTo F strip strip)
    (hinj : InjOn F strip) {l L : ℝ} (hl : 0 < l) (hper : ∀ w ∈ strip, F (w + l) = F w + L) :
    |L| ≤ (1 + k) / (1 - k) * l := by
  set K := (1 + k) / (1 - k)
  have hK : 0 ≤ K := div_nonneg (by linarith) (by linarith)
  rcases eq_or_ne L 0 with rfl | hL
  · simpa using mul_nonneg hK hl.le
  refine le_of_forall_pos_le_add fun e he => ?_
  set a := min (Real.pi / 4) (Real.pi * e / (4 * |L|)) with ha
  have ha0 : 0 < a := lt_min (by positivity) (by positivity)
  have h := band_translation_le h₀ hk hF hc hm hinj hl hL hper ha0
    ((min_le_left _ _).trans_lt (by linarith [Real.pi_pos]))
  have h' : a * (4 * |L|) ≤ Real.pi * e :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  nlinarith [Real.pi_pos, h, h']

/-- **Length distortion on the strip.**  A sense-preserving injective map of the strip with
dilatation at most `k` which carries the translation by `l` to the translation by `L` has
`|L| ≤ (1 + k) / (1 - k) * |l|`. -/
theorem abs_translation_le {k : ℝ} (h₀ : 0 ≤ k) (hk : k < 1) {F : ℂ → ℂ}
    (hF : IsDilatationLimit k F strip) (hc : ContinuousOn F strip) (hm : MapsTo F strip strip)
    (hinj : InjOn F strip) {l L : ℝ} (hl : l ≠ 0) (hper : ∀ w ∈ strip, F (w + l) = F w + L) :
    |L| ≤ (1 + k) / (1 - k) * |l| := by
  have hneg : ∀ w ∈ strip, F (w + (-l : ℝ)) = F w + (-L : ℝ) := fun w hw => by
    have h := hper (w + (-l : ℝ)) (by simpa [strip] using hw)
    rw [add_assoc, ← ofReal_add, neg_add_cancel, ofReal_zero, add_zero] at h
    rw [ofReal_neg L]
    linear_combination -h
  rcases lt_or_gt_of_ne hl with h | h
  · have := translation_le h₀ hk hF hc hm hinj (neg_pos.2 h) hneg
    rwa [abs_neg, ← abs_of_neg h] at this
  · have := translation_le h₀ hk hF hc hm hinj h hper
    rwa [← abs_of_pos h] at this

/-- **Wolpert's lemma.**  If an injective map of the upper half-plane, a limit of maps of
dilatation at most `k`, carries the dilation by `a` to the dilation by `b`, the lengths `|log a|`
and `|log b|` of their closed geodesics satisfy `|log b| ≤ (1 + k) / (1 - k) * |log a|`. -/
theorem abs_log_multiplier_le {k : ℝ} (h₀ : 0 ≤ k) (hk : k < 1) {f : ℂ → ℂ}
    (hf : IsDilatationLimit k f {z : ℂ | 0 < z.im}) (hc : ContinuousOn f {z : ℂ | 0 < z.im})
    (hm : MapsTo f {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im}) (hinj : InjOn f {z : ℂ | 0 < z.im})
    {a b : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hconj : ∀ z, 0 < z.im → f (a * z) = b * f z) :
    |Real.log b| ≤ (1 + k) / (1 - k) * |Real.log a| := by
  set H : Set ℂ := {z | 0 < z.im}
  have hH : IsOpen H := isOpen_lt continuous_const continuous_im
  have hlog : ∀ z ∈ H, z ∈ slitPlane := fun z hz => Or.inr hz.ne'
  have hexp : MapsTo exp strip H := fun w hw => by
    show 0 < (exp w).im
    rw [exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_mem_Ioo hw)
  have hlogH : MapsTo log H strip := fun z hz => by
    refine ⟨?_, ?_⟩ <;> rw [log_im]
    · exact (arg_nonneg_iff.2 hz.le).lt_of_ne fun h => hz.ne' (arg_eq_zero_iff.1 h.symm).2
    · exact arg_lt_pi_iff.2 (Or.inr hz.ne')
  have hloginj : InjOn log H := fun x hx y hy h => by
    rw [← exp_log (slitPlane_ne_zero (hlog x hx)), h, exp_log (slitPlane_ne_zero (hlog y hy))]
  have hexpinj : InjOn exp strip := fun x hx y hy h => by
    rw [← log_exp (by linarith [hx.1, Real.pi_pos]) hx.2.le, h,
      log_exp (by linarith [hy.1, Real.pi_pos]) hy.2.le]
  have hcl : ContinuousOn log H := fun z hz => (continuousAt_clog (hlog z hz)).continuousWithinAt
  have hb : 0 < b := by
    have hI : (0 : ℝ) < I.im := by simp
    have h1 : 0 < (f (a * I)).im := hm (show 0 < ((a : ℂ) * I).im by simpa using ha)
    rw [hconj I hI, im_ofReal_mul] at h1
    exact (pos_iff_pos_of_mul_pos h1).2 (hm hI)
  have hne : ∀ w : ℂ, deriv exp w ≠ 0 := fun w => by simp [exp_ne_zero]
  have hF : IsDilatationLimit k (log ∘ f ∘ exp) strip := by
    intro K hKs hK ε hε
    have hK' : IsCompact (exp '' K) := hK.image continuous_exp
    have hK'H : exp '' K ⊆ H := image_subset_iff.2 fun w hw => hexp (hKs hw)
    have hfK := hK'.image_of_continuousOn (hc.mono hK'H)
    obtain ⟨ε', hε', hε''⟩ := Metric.mem_uniformity_dist.1
      (hfK.uniformContinuousAt_of_continuousAt log
        (by rintro _ ⟨w, hw, rfl⟩; exact continuousAt_clog (hlog _ (hm (hK'H hw))))
        (Metric.dist_mem_uniformity hε))
    obtain ⟨g, U, μ, hU, hKU, hUH, hg, hμ, hgi, hgm, hclose⟩ := hf _ hK'H hK' ε' hε'
    let ν : ℂ → ℂ := fun w => μ (exp w) * starRingEnd ℂ (exp w) / exp w
    have hmU : MapsTo exp (strip ∩ exp ⁻¹' U) U := fun w hw => hw.2
    refine ⟨log ∘ (g ∘ exp), strip ∩ exp ⁻¹' U, ν, isOpen_strip.inter (hU.preimage continuous_exp),
      fun w hw => ⟨hKs hw, hKU (mem_image_of_mem exp hw)⟩, inter_subset_left, ?_, fun w hw => ?_,
      fun x hx y hy hxy => ?_, fun w hw => hlogH (hgm hw.2), fun w hw => ?_⟩
    · refine (hg.comp_right hU (isOpen_strip.inter (hU.preimage continuous_exp))
        differentiable_exp.differentiableOn (fun w _ => hne w) hmU fun w _ => ?_).comp_left
        (isOpen_strip.inter (hU.preimage continuous_exp)) hH
        (fun z hz => (differentiableAt_id.clog (hlog z hz)).differentiableWithinAt)
        (fun z hz => ?_) (hgm.comp hmU)
      · simp only [ν, Complex.deriv_exp]
        field_simp
      · rw [(hasStrictDerivAt_log (hlog z hz)).hasDerivAt.deriv]
        exact inv_ne_zero (slitPlane_ne_zero (hlog z hz))
    · simp only [ν, norm_div, norm_mul, RCLike.norm_conj]
      rw [mul_div_assoc, div_self (norm_ne_zero_iff.2 (exp_ne_zero w)), mul_one]
      exact hμ _ hw.2
    · exact hexpinj hx.1 hy.1 (hgi hx.2 hy.2 (hloginj (hgm hx.2) (hgm hy.2) hxy))
    · have h := hε'' (a := f (exp w)) (b := g (exp w))
        (by rw [dist_comm]; exact hclose _ (mem_image_of_mem exp hw))
        (mem_image_of_mem f (mem_image_of_mem exp hw))
      rw [dist_comm]
      exact h
  refine abs_translation_le h₀ hk hF (hcl.comp (hc.comp continuous_exp.continuousOn hexp)
    (hm.comp hexp)) (hlogH.comp (hm.comp hexp))
    (hloginj.comp (hinj.comp hexpinj hexp) (hm.comp hexp))
    (Real.log_ne_zero_of_pos_of_ne_one ha ha1) fun w hw => ?_
  simp only [Function.comp_apply, exp_add, ← ofReal_exp, Real.exp_log ha, mul_comm (exp w)]
  rw [hconj _ (hexp hw), log_ofReal_mul hb (slitPlane_ne_zero (hlog _ (hm (hexp hw))))]
  ring

end Kleinian.LengthDistortion
