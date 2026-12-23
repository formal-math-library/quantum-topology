/-
The disc bounded by a smooth Jordan curve, with two given points of the boundary.
-/
import Canon.Lemmas.FurtherTheory.CurveFloer.CellMap
import Canon.Lemmas.Jordan.AnnulusFilling
import Canon.Lemmas.Jordan.SmoothDisc

/-!
# Marked discs

The cell of a smooth Jordan curve is the image of the closed unit disc under a map that is smooth
near the disc, injective on it and keeps the orientation.  A linear fractional map of the disc puts
two given points of the curve at `1` and `-1`.

## Main definitions

* `FurtherTheory.CurveFloer.discShift`: the linear fractional maps of the disc that fix `1`, with
  derivative one there.

## Main results

* `FurtherTheory.CurveFloer.exists_markedDisc`: the disc with two given points of the boundary.
-/

open Set Metric Function Jordan FloerAnalysis.CPT
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FurtherTheory.CurveFloer

/-- The determinant of the differential of a holomorphic function. -/
theorem planeDet_fderiv_of_hasDerivAt {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) :
    planeDet (fderiv ℝ f z) = Complex.normSq f' := by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp [planeDet, Complex.normSq_apply]

/-- The disc automorphisms that fix `1` and have derivative one there. -/
def discShift (t : ℝ) (z : ℂ) : ℂ :=
  ((2 * Complex.I - t) * z + t) / (2 * Complex.I + t - t * z)

/-- The numerator and the denominator of a disc automorphism compare like the point and `1`. -/
theorem normSq_discShift_sub (t : ℝ) (z : ℂ) :
    Complex.normSq ((2 * Complex.I - t) * z + t) - Complex.normSq (2 * Complex.I + t - t * z) =
      4 * (Complex.normSq z - 1) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- The denominator of a disc automorphism has no zero in the closed disc. -/
theorem discShift_denom_ne_zero (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    2 * Complex.I + t - t * z ≠ 0 := fun h => by
  have h1 := normSq_discShift_sub t z
  have h2 : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  rw [h, map_zero, sub_zero] at h1
  have h3 : (2 * Complex.I - t) * z + t = 0 :=
    Complex.normSq_eq_zero.1 (le_antisymm (by linarith) (Complex.normSq_nonneg _))
  have h4 : (2 * Complex.I) * (z - 1) = 0 := by linear_combination h3 - h
  have h5 : z = 1 := by
    rcases mul_eq_zero.1 h4 with h5 | h5
    · simp at h5
    · exact sub_eq_zero.1 h5
  rw [h5] at h
  simp at h

/-- A disc automorphism maps the closed disc into itself, and only the circle to the circle. -/
theorem norm_discShift_le (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖discShift t z‖ ≤ 1 ∧ (‖discShift t z‖ = 1 ↔ ‖z‖ = 1) := by
  have h0 := discShift_denom_ne_zero t hz
  have h1 := normSq_discShift_sub t z
  have h2 : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have hsq : ∀ w : ℂ, (‖w‖ ≤ 1 ↔ Complex.normSq w ≤ 1) ∧ (‖w‖ = 1 ↔ Complex.normSq w = 1) :=
    fun w => by
      rw [Complex.normSq_eq_norm_sq]
      exact ⟨(sq_le_one_iff₀ (norm_nonneg w)).symm,
        (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).symm⟩
  have h3 : 0 < Complex.normSq (2 * Complex.I + t - t * z) := Complex.normSq_pos.2 h0
  rw [(hsq _).1, (hsq _).2, (hsq _).2, discShift, map_div₀, div_le_one h3, div_eq_one_iff_eq h3.ne']
  exact ⟨by linarith, ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- The disc automorphism of the opposite parameter is the inverse. -/
theorem discShift_neg_discShift (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    discShift (-t) (discShift t z) = z := by
  have h0 := discShift_denom_ne_zero t hz
  have h1 := discShift_denom_ne_zero (-t) (norm_discShift_le t hz).1
  rw [discShift, div_eq_iff h1]
  unfold discShift
  push_cast
  field_simp
  ring

/-- The disc automorphisms are maps of cells. -/
theorem isCellMap_discShift (t : ℝ) :
    IsCellMap (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) (discShift t) := by
  have hc : ∀ z ∈ cell (sphere (0 : ℂ) 1), ‖z‖ ≤ 1 := fun z hz => by
    rwa [cell_sphere one_pos, mem_closedBall_zero_iff] at hz
  have hO : IsOpen {z : ℂ | 2 * Complex.I + t - t * z ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  refine ⟨⟨_, hO, fun z hz => discShift_denom_ne_zero t (hc z hz), ?_⟩, fun z hz w hw e => ?_,
    fun z hz => ?_, Subset.antisymm ?_ fun w hw => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun z : ℂ => (2 * Complex.I - t) * z + t := by fun_prop
    have h2 : ContDiff ℝ ∞ fun z : ℂ => 2 * Complex.I + t - t * z := by fun_prop
    exact (h1.contDiffOn.mul (h2.contDiffOn.inv fun z hz => hz)).congr fun z _ => div_eq_mul_inv _ _
  · rw [← discShift_neg_discShift t (hc z hz), e, discShift_neg_discShift t (hc w hw)]
  · have h0 := discShift_denom_ne_zero t (hc z hz)
    have h1 : HasDerivAt (fun z : ℂ => (2 * Complex.I - t) * z + t) (2 * Complex.I - t) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 * Complex.I - t)).add_const (t : ℂ)
    have h2 : HasDerivAt (fun z : ℂ => 2 * Complex.I + t - t * z) (-t) z := by
      simpa using ((hasDerivAt_id z).const_mul (t : ℂ)).const_sub (2 * Complex.I + t)
    rw [planeDet_fderiv_of_hasDerivAt (f := discShift t) (h1.div h2 h0), Complex.normSq_pos]
    refine div_ne_zero ?_ (pow_ne_zero 2 h0)
    have : (2 * Complex.I - t) * (2 * Complex.I + t - t * z) -
        ((2 * Complex.I - t) * z + t) * -t = -4 := by
      linear_combination 4 * Complex.I_mul_I
    rw [this]
    norm_num
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz ⊢
    exact (norm_discShift_le t hz.le).2.2 hz
  · rw [mem_sphere_zero_iff_norm] at hw
    refine ⟨discShift (-t) w,
      mem_sphere_zero_iff_norm.2 ((norm_discShift_le (-t) hw.le).2.2 hw), ?_⟩
    simpa using discShift_neg_discShift (-t) hw.le

/-- Every point of the circle but `1` is the image of `-1` under a disc automorphism. -/
theorem exists_discShift_neg_one {c : ℂ} (hc : ‖c‖ = 1) (hc1 : c ≠ 1) :
    ∃ t : ℝ, discShift t (-1) = c := by
  have h1 : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 hc1.symm
  have hcc : conj c * c = 1 := by rw [Complex.conj_mul', hc]; simp
  have h2 : (1 : ℂ) - conj c ≠ 0 := fun h => h1 (by linear_combination -c * h - hcc)
  set w : ℂ := Complex.I * (1 + c) / (1 - c) with hw
  have hwr : ((w.re : ℝ) : ℂ) = w := Complex.conj_eq_iff_re.1 (by
    rw [hw, map_div₀, map_mul, map_add, map_sub, map_one, Complex.conj_I, div_eq_div_iff h2 h1]
    linear_combination (2 * Complex.I) * hcc)
  refine ⟨w.re, ?_⟩
  have h3 : w * (1 - c) = Complex.I * (1 + c) := div_mul_cancel₀ _ h1
  have h4 := discShift_denom_ne_zero w.re (z := -1) (by simp)
  rw [discShift, div_eq_iff h4, hwr]
  linear_combination 2 * h3

/-- The cell of a smooth Jordan curve is the image of the unit disc under a map of cells. -/
theorem exists_cellMap_sphere {γ : Circle → ℂ} (hγ : Continuous γ) (hinj : Injective γ)
    (hsm : ∀ p ∈ range γ, PlaneCurve.IsCurveAt (range γ) p) :
    ∃ β, IsCellMap (sphere 0 1) (range γ) β := by
  obtain ⟨β, O, hβ, hO, hbO, hi, hd, hs, -, -⟩ := PlaneCurve.exists_smoothDisc hγ hinj hsm
  have hcell : cell (sphere (0 : ℂ) 1) = closedBall 0 1 := cell_sphere one_pos
  have hne : ∀ z ∈ O, planeDet (fderiv ℝ β z) ≠ 0 := fun z hz =>
    planeDet_ne_zero_of_injective (hd z hz)
  have hcont : Continuous fun z => planeDet (fderiv ℝ β z) :=
    continuous_planeDet.comp (hβ.continuous_fderiv (by simp))
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have hpre : IsPreconnected (closedBall (0 : ℂ) 1) := (convex_closedBall 0 1).isPreconnected
  rcases (hne 0 (hbO h0)).lt_or_gt with hneg | hpos
  · have hall : ∀ z ∈ closedBall (0 : ℂ) 1, planeDet (fderiv ℝ β z) < 0 := fun z hz => by
      by_contra hz0
      obtain ⟨w, hw, hw0⟩ :=
        hpre.intermediate_value h0 hz hcont.continuousOn ⟨hneg.le, not_lt.1 hz0⟩
      exact hne w (hbO hw) hw0
    have hconj : ∀ z : ℂ, HasFDerivAt (fun z : ℂ => conj z) (Complex.conjCLE : ℂ →L[ℝ] ℂ) z :=
      fun z => Complex.conjCLE.hasFDerivAt
    have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, conj z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
      simpa using hz
    refine ⟨fun z => β (conj z), ⟨univ, isOpen_univ, subset_univ _,
      (hβ.comp Complex.conjCLE.contDiff).contDiffOn⟩, fun z hz w hw e => ?_, fun z hz => ?_, ?_⟩
    · rw [hcell] at hz hw
      exact (starRingEnd ℂ).injective (hi (hbO (hmem z hz)) (hbO (hmem w hw)) e)
    · rw [hcell] at hz
      have h1 := planeDet_fderiv_comp (F := β) (G := fun z : ℂ => conj z) (z := z)
        (hβ.differentiable (by simp) _) (hconj z).differentiableAt
      have h2 : planeDet (fderiv ℝ (fun z : ℂ => conj z) z) = -1 := by
        rw [(hconj z).fderiv]
        simp [planeDet]
      rw [show (fun z => β (conj z)) = β ∘ fun z : ℂ => conj z from rfl, h1, h2]
      linarith [hall _ (hmem z hz)]
    · rw [← hs, show (fun z => β (conj z)) = β ∘ fun z : ℂ => conj z from rfl, image_comp]
      congr 1
      ext z
      refine ⟨fun ⟨w, hw, hwz⟩ => hwz ▸ (by simpa using hw), fun hz => ⟨conj z, by simpa using hz,
        Complex.conj_conj z⟩⟩
  · refine ⟨β, ⟨O, hO, hcell ▸ hbO, hβ.contDiffOn⟩, hcell ▸ hi.mono hbO, fun z hz => ?_, hs⟩
    rw [hcell] at hz
    by_contra hz0
    obtain ⟨w, hw, hw0⟩ := hpre.intermediate_value hz h0 hcont.continuousOn ⟨not_lt.1 hz0, hpos.le⟩
    exact hne w (hbO hw) hw0

/-- **The disc of a smooth Jordan curve with two given points of the boundary.** -/
theorem exists_markedDisc {γ : Circle → ℂ} (hγ : Continuous γ) (hinj : Injective γ)
    (hsm : ∀ p ∈ range γ, PlaneCurve.IsCurveAt (range γ) p) {p q : ℂ} (hp : p ∈ range γ)
    (hq : q ∈ range γ) (hpq : p ≠ q) :
    ∃ β, IsCellMap (sphere 0 1) (range γ) β ∧ β 1 = p ∧ β (-1) = q := by
  obtain ⟨β, hβ⟩ := exists_cellMap_sphere hγ hinj hsm
  obtain ⟨a, ha, rfl⟩ := hβ.image_eq.symm.subset hp
  obtain ⟨b, hb, rfl⟩ := hβ.image_eq.symm.subset hq
  have ha1 : ‖a‖ = 1 := mem_sphere_zero_iff_norm.1 ha
  have hb1 : ‖b‖ = 1 := mem_sphere_zero_iff_norm.1 hb
  have ha0 : a ≠ 0 := norm_ne_zero_iff.1 (by rw [ha1]; exact one_ne_zero)
  obtain ⟨t, ht⟩ := exists_discShift_neg_one (c := b / a) (by rw [norm_div, ha1, hb1, div_one])
    fun h => hpq (by rw [(div_eq_one_iff_eq ha0).1 h])
  have hrot : IsCellMap (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) fun z => a * z := by
    refine ⟨⟨univ, isOpen_univ, subset_univ _, by fun_prop⟩,
      fun z _ w _ e => mul_left_cancel₀ ha0 e, fun z _ => ?_, ?_⟩
    · rw [planeDet_fderiv_of_hasDerivAt (f' := a) (by simpa using (hasDerivAt_id z).const_mul a)]
      exact Complex.normSq_pos.2 ha0
    · ext z
      refine ⟨fun ⟨w, hw, hwz⟩ => ?_, fun hz => ⟨a⁻¹ * z, ?_, mul_inv_cancel_left₀ ha0 z⟩⟩
      · rw [mem_sphere_zero_iff_norm] at hw ⊢
        rw [← hwz, norm_mul, ha1, hw, mul_one]
      · rw [mem_sphere_zero_iff_norm] at hz ⊢
        rw [norm_mul, norm_inv, ha1, hz, inv_one, mul_one]
  have hJ : IsJordanCurve (sphere (0 : ℂ) 1) := isJordanCurve_sphere one_pos
  refine ⟨_, hβ.comp (hrot.comp (isCellMap_discShift t) hJ) hJ, ?_, ?_⟩
  · have : discShift t 1 = 1 := by
      rw [discShift, mul_one, mul_one, sub_add_cancel, add_sub_cancel_right, div_self (by simp)]
    simp [this]
  · simp only [comp_apply, ht, mul_div_cancel₀ b ha0]

end FurtherTheory.CurveFloer
