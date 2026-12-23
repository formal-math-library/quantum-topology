/-
The turn of a rectangle in the coordinates of its strip.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOperators
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurn

/-!
# The turn in strip coordinates

On the half plane of the strip of a rectangle of height `k` the turn is `w ↦ 1 - e^{-πk} / w`, so
in strip coordinates it is the inverse coordinate at the puncture zero of the point moved down by
`k`.  The three forms of the weight at the height `k` go to linear combinations, with coefficients
`0`, `±1`, of those at the dual height, so the two weights agree up to the factor five, all the way
into the four ends.

## Main definitions

* `FloerTheory.RectangleSigns.turnStrip`, `FloerTheory.RectangleSigns.turnBack`: the turn and its
  inverse.

## Main results

* `FloerTheory.RectangleSigns.cornerExp_zero_turnStrip`: the turn on the half plane.
* `FloerTheory.RectangleSigns.density_turn_le`: the comparison of the weights.
* `FloerTheory.RectangleSigns.map_holoMap_le`: changes of the measures.
-/

open Complex Set MeasureTheory HeegaardFloer FloerAnalysis
open scoped Real ENNReal NNReal

noncomputable section

namespace FloerTheory.RectangleSigns

/-- The turn of the strip of the height `k` onto that of the dual height. -/
def turnStrip (k : ℝ) (z : ℂ) : ℂ :=
  cornerInv 0 (z - k * I)

/-- The inverse of the turn. -/
def turnBack (k : ℝ) (z : ℂ) : ℂ :=
  cornerMap 0 z + k * I

/-- The derivative of the turn. -/
def turnDeriv (k : ℝ) (z : ℂ) : ℂ :=
  -(1 + cornerDeriv k z)

variable {k : ℝ} {z : ℂ}

/-- Translations in the height keep the open strip. -/
theorem sub_mul_I_mem (hz : z ∈ complexStrip) (k : ℝ) : z - k * I ∈ complexStrip := by
  simpa [complexStrip] using hz

/-- The turn keeps the open strip. -/
theorem mapsTo_turnStrip : MapsTo (turnStrip k) complexStrip complexStrip := fun _ hz =>
  mapsTo_cornerInv (sub_mul_I_mem hz k)

/-- So does its inverse. -/
theorem mapsTo_turnBack : MapsTo (turnBack k) complexStrip complexStrip := fun _ hz => by
  simpa [complexStrip, turnBack] using mapsTo_cornerMap (c := 0) hz

/-- They are inverse to each other. -/
theorem turnBack_turnStrip : LeftInvOn (turnBack k) (turnStrip k) complexStrip := fun z hz => by
  rw [turnBack, turnStrip, cornerMap_cornerInv (sub_mul_I_mem hz k), sub_add_cancel]

/-- They are inverse on the other side too. -/
theorem turnStrip_turnBack : LeftInvOn (turnStrip k) (turnBack k) complexStrip := fun z hz => by
  rw [turnBack, turnStrip, add_sub_cancel_right, cornerInv_cornerMap hz]

/-- The exponential of the moved point is inverse to that at the height `k`. -/
theorem cexp_neg_eq_inv_cornerExp (k : ℝ) (z : ℂ) :
    cexp (-(π * I * (z - k * I))) = (cornerExp k z)⁻¹ := by
  rw [cornerExp, Complex.exp_neg]

/-- The points of the half plane at two heights differ by a positive factor. -/
theorem cornerExp_eq_mul (c : ℝ) (z : ℂ) :
    cornerExp c z = (Real.exp (π * c) : ℂ) * cornerExp 0 z := by
  rw [cornerExp, cornerExp, ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (-(π : ℂ) * c) * I_mul_I

/-- The points of the half plane in the open strip are neither zero nor one. -/
theorem cornerExp_sub_one_ne_zero {c : ℝ} (hz : z ∈ complexStrip) : cornerExp c z - 1 ≠ 0 :=
  fun h => by
    have := im_cornerExp_pos (c := c) hz
    rw [sub_eq_zero.1 h] at this
    simp at this

/-- **The turn on the half plane.** -/
theorem cornerExp_zero_turnStrip (hz : cornerExp k z ≠ 1) :
    cornerExp 0 (turnStrip k z) = 1 - (cornerExp k z)⁻¹ := by
  rw [turnStrip, cornerExp_cornerInv, cexp_neg_eq_inv_cornerExp]
  rw [cexp_neg_eq_inv_cornerExp]
  exact fun h => hz (inv_eq_one.1 h)

/-- The derivative of the turn. -/
theorem hasDerivAt_turnStrip (hz : z ∈ complexStrip) :
    HasDerivAt (turnStrip k) (turnDeriv k z) z := by
  have h := (hasDerivAt_cornerInv (c := 0) (sub_mul_I_mem hz k)).comp z
    ((hasDerivAt_id z).sub_const (k * I : ℂ))
  refine h.congr_deriv ?_
  have h1 := cornerExp_sub_one_ne_zero (c := k) hz
  have h2 : (1 : ℂ) - cornerExp k z ≠ 0 := fun e => h1 (by linear_combination -e)
  have h0 : cornerExp k z ≠ 0 := Complex.exp_ne_zero _
  rw [turnDeriv, cornerDeriv, cexp_neg_eq_inv_cornerExp]
  field_simp
  ring

/-- The derivative of its inverse. -/
theorem hasDerivAt_turnBack (hz : z ∈ complexStrip) :
    HasDerivAt (turnBack k) (cornerDeriv 0 z) z :=
  (hasDerivAt_cornerMap hz).add_const _

/-- The coordinate at zero of a turned point is the point moved down, so its derivative undoes
that of the turn. -/
theorem cornerDeriv_zero_mul_turnDeriv (hz : z ∈ complexStrip) :
    cornerDeriv 0 (turnStrip k z) * turnDeriv k z = 1 :=
  ((hasDerivAt_turnBack (k := k) (mapsTo_turnStrip hz)).comp z (hasDerivAt_turnStrip hz)).unique
    ((hasDerivAt_id z).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_complexStrip.mem_nhds hz) turnBack_turnStrip))

/-- The derivative at the dual height of a turned point. -/
theorem cornerDeriv_dual_mul_turnDeriv (hk : 0 < k) (hz : z ∈ complexStrip) :
    cornerDeriv (dualHeight k) (turnStrip k z) * turnDeriv k z = 1 + cornerDeriv 0 z := by
  have hE := cornerExp_sub_one_ne_zero (c := k) hz
  have hW := cornerExp_sub_one_ne_zero (c := 0) hz
  have hd := Real.exp_neg (π * dualHeight k)
  rw [exp_neg_dualHeight hk] at hd
  have hA : (Real.exp (π * dualHeight k) : ℂ) = (1 - (Real.exp (-(π * k)) : ℂ))⁻¹ := by
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_inv, hd, inv_inv]
  have hk1 : (1 : ℂ) - (Real.exp (-(π * k)) : ℂ) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]
    linarith [exp_neg_pi_mul_lt_one hk]
  have hw : cornerExp 0 z = (Real.exp (-(π * k)) : ℂ) * cornerExp k z := by
    rw [cornerExp_eq_mul k z, ← mul_assoc, ← ofReal_mul, ← Real.exp_add]
    simp
  have hne : (1 : ℂ) - cornerExp k z ≠ 0 := fun e => hE (by linear_combination -e)
  have hne0 : (1 : ℂ) - cornerExp 0 z ≠ 0 := fun e => hW (by linear_combination -e)
  have h0 : cornerExp k z ≠ 0 := Complex.exp_ne_zero _
  rw [turnDeriv, cornerDeriv, cornerDeriv, cornerDeriv, cornerExp_eq_mul (dualHeight k),
    cornerExp_zero_turnStrip (sub_ne_zero.1 hE), hA, hw]
  rw [hw] at hne0
  generalize (Real.exp (-(π * k)) : ℂ) = A at hk1 hne0 ⊢
  generalize cornerExp k z = E at hne h0 hne0 ⊢
  have hden' : 1 - (1 - A)⁻¹ * (1 - E⁻¹) = (1 - A * E) / (E * (1 - A)) := by
    field_simp
    ring
  rw [hden']
  field_simp
  ring

/-- The weight of the strip of a rectangle. -/
theorem puncturedDensity_pair {h : ℝ} (hh : 0 < h) (x : ℝ × ℝ) :
    puncturedDensity ({0, h} : Finset ℝ) x = 1 +
      (‖cornerDeriv 0 (equivRealProdCLM.symm x)‖ ^ 2 +
        ‖cornerDeriv h (equivRealProdCLM.symm x)‖ ^ 2) := by
  rw [puncturedDensity, Finset.sum_pair hh.ne]

/-- The weight of the dual height at the turned point times the squared modulus of the derivative
of the turn. -/
theorem density_turn_eq (hk : 0 < k) {x : ℝ × ℝ} (hx : x ∈ interior strip) :
    puncturedDensity ({0, dualHeight k} : Finset ℝ) (holoMap (turnStrip k) x) *
        ‖turnDeriv k (equivRealProdCLM.symm x)‖ ^ 2 =
      ‖1 + cornerDeriv k (equivRealProdCLM.symm x)‖ ^ 2 +
        (1 + ‖1 + cornerDeriv 0 (equivRealProdCLM.symm x)‖ ^ 2) := by
  have hz := mem_interior_strip_iff.1 hx
  rw [puncturedDensity_pair (dualHeight_pos hk), holoMap, ContinuousLinearEquiv.symm_apply_apply,
    add_mul, add_mul, ← mul_pow, ← mul_pow, ← norm_mul, ← norm_mul,
    cornerDeriv_zero_mul_turnDeriv hz, cornerDeriv_dual_mul_turnDeriv hk hz, norm_one, one_pow,
    one_mul, turnDeriv, norm_neg]

/-- **The two weights agree up to the factor five.** -/
theorem density_turn_le (hk : 0 < k) {x : ℝ × ℝ} (hx : x ∈ interior strip) :
    puncturedDensity ({0, dualHeight k} : Finset ℝ) (holoMap (turnStrip k) x) *
          ‖turnDeriv k (equivRealProdCLM.symm x)‖ ^ 2 ≤
        5 * puncturedDensity ({0, k} : Finset ℝ) x ∧
      puncturedDensity ({0, k} : Finset ℝ) x ≤
        5 * (puncturedDensity ({0, dualHeight k} : Finset ℝ) (holoMap (turnStrip k) x) *
          ‖turnDeriv k (equivRealProdCLM.symm x)‖ ^ 2) := by
  rw [density_turn_eq hk hx, puncturedDensity_pair hk]
  set a := cornerDeriv 0 (equivRealProdCLM.symm x)
  set b := cornerDeriv k (equivRealProdCLM.symm x)
  have key : ∀ u : ℂ, ‖1 + u‖ ^ 2 ≤ 2 + 2 * ‖u‖ ^ 2 ∧ ‖u‖ ^ 2 ≤ 2 + 2 * ‖1 + u‖ ^ 2 :=
    fun u => by
      have h₁ : ‖1 + u‖ ≤ 1 + ‖u‖ := by simpa using norm_add_le (1 : ℂ) u
      have h₂ : ‖u‖ ≤ 1 + ‖1 + u‖ := by simpa [add_comm] using norm_sub_le (1 + u) 1
      constructor <;>
        nlinarith [sq_nonneg (‖u‖ - 1), sq_nonneg (‖1 + u‖ - 1), norm_nonneg u,
          norm_nonneg (1 + u)]
  constructor <;>
    nlinarith [key a, key b, sq_nonneg ‖a‖, sq_nonneg ‖b‖, sq_nonneg ‖1 + a‖, sq_nonneg ‖1 + b‖]

/-- **Changes of the measures.**  A holomorphic injection of the open strip into itself carries one
weighted measure to at most `M` times the other when the weights are so related. -/
theorem map_holoMap_le {C C' : Finset ℝ} {T T' : ℂ → ℂ}
    (hT : ∀ w ∈ complexStrip, HasDerivAt T (T' w) w) (hm : MapsTo T complexStrip complexStrip)
    (hi : InjOn T complexStrip) {M : ℝ≥0}
    (hM : ∀ x ∈ interior strip, puncturedDensity C x ≤
      M * (puncturedDensity C' (holoMap T x) * ‖T' (equivRealProdCLM.symm x)‖ ^ 2)) :
    Measure.map (holoMap T) ((puncturedMeasure C).restrict (interior strip)) ≤
      (M : ℝ≥0∞) • puncturedMeasure C' := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hd : ∀ x ∈ interior strip,
      HasFDerivAt (holoMap T) (planeMul (T' (equivRealProdCLM.symm x))) x := fun x hx =>
    hasFDerivAt_holoMap (hT _ (mem_interior_strip_iff.1 hx))
  have hA : MeasurableSet (interior (strip : Set (ℝ × ℝ))) := isOpen_interior.measurableSet
  have hae : AEMeasurable (holoMap T) ((puncturedMeasure C).restrict (interior strip)) :=
    ContinuousOn.aemeasurable (fun x hx => (hd x hx).continuousAt.continuousWithinAt) hA
  refine Measure.le_iff.2 fun s hs => ?_
  obtain ⟨t, htA, htm, hts⟩ : ∃ t, t ⊆ interior strip ∩ holoMap T ⁻¹' s ∧ MeasurableSet t ∧
      (puncturedMeasure C).restrict (interior strip) (holoMap T ⁻¹' s) = puncturedMeasure C t := by
    obtain ⟨t, hts, ht, hte⟩ := (hae.nullMeasurable hs).exists_measurable_subset_ae_eq
    refine ⟨interior strip ∩ t, inter_subset_inter_right _ hts, hA.inter ht, ?_⟩
    rw [← measure_congr hte, Measure.restrict_apply ht, inter_comm]
  have hinj : InjOn (holoMap T) t := fun x hx x' hx' he =>
    equivRealProdCLM.symm.injective (hi (mem_interior_strip_iff.1 (htA hx).1)
      (mem_interior_strip_iff.1 (htA hx').1) (equivRealProdCLM.injective he))
  rw [Measure.map_apply_of_aemeasurable hae hs, hts, Measure.smul_apply, smul_eq_mul,
    puncturedMeasure, withDensity_apply _ htm, Measure.restrict_restrict_of_subset
      fun x hx => interior_subset (htA hx).1]
  calc ∫⁻ x in t, ENNReal.ofReal (puncturedDensity C x)
      ≤ ∫⁻ x in t, (M : ℝ≥0∞) *
          (ENNReal.ofReal |(planeMul (T' (equivRealProdCLM.symm x))).det| *
            ENNReal.ofReal (puncturedDensity C' (holoMap T x))) := by
        refine setLIntegral_mono' htm fun x hx => ?_
        rw [det_planeMul, abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
          ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul M.coe_nonneg,
          mul_comm (‖_‖ ^ 2)]
        exact ENNReal.ofReal_le_ofReal (hM x (htA hx).1)
    _ = (M : ℝ≥0∞) * ∫⁻ y in holoMap T '' t, ENNReal.ofReal (puncturedDensity C' y) := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          lintegral_image_eq_lintegral_abs_det_fderiv_mul volume htm
            (fun x hx => (hd x (htA hx).1).hasFDerivWithinAt) hinj]
    _ ≤ _ := by
        refine mul_le_mul_right ?_ _
        rw [puncturedMeasure, withDensity_apply _ hs, Measure.restrict_restrict hs]
        refine lintegral_mono_set (image_subset_iff.2 fun x hx => ⟨(htA hx).2, interior_subset ?_⟩)
        rw [mem_interior_strip_iff, holoMap, ContinuousLinearEquiv.symm_apply_apply]
        exact hm (mem_interior_strip_iff.1 (htA hx).1)

/-- The weights agree up to five under the inverse turn too. -/
theorem density_turnBack_le (hk : 0 < k) {y : ℝ × ℝ} (hy : y ∈ interior strip) :
    puncturedDensity ({0, k} : Finset ℝ) (holoMap (turnBack k) y) *
          ‖cornerDeriv 0 (equivRealProdCLM.symm y)‖ ^ 2 ≤
        5 * puncturedDensity ({0, dualHeight k} : Finset ℝ) y ∧
      puncturedDensity ({0, dualHeight k} : Finset ℝ) y ≤
        5 * (puncturedDensity ({0, k} : Finset ℝ) (holoMap (turnBack k) y) *
          ‖cornerDeriv 0 (equivRealProdCLM.symm y)‖ ^ 2) := by
  have hy' := mem_interior_strip_iff.1 hy
  have hx : holoMap (turnBack k) y ∈ interior strip := by
    rw [mem_interior_strip_iff, holoMap, ContinuousLinearEquiv.symm_apply_apply]
    exact mapsTo_turnBack hy'
  have h := density_turn_le hk hx
  have hinv : holoMap (turnStrip k) (holoMap (turnBack k) y) = y := by
    simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply, turnStrip_turnBack hy',
      ContinuousLinearEquiv.apply_symm_apply]
  have hm := cornerDeriv_zero_mul_turnDeriv (k := k) (mapsTo_turnBack (k := k) hy')
  rw [turnStrip_turnBack hy'] at hm
  have hn : ‖cornerDeriv 0 (equivRealProdCLM.symm y)‖ ^ 2 *
      ‖turnDeriv k (turnBack k (equivRealProdCLM.symm y))‖ ^ 2 = 1 := by
    rw [← mul_pow, ← norm_mul, hm, norm_one, one_pow]
  rw [hinv, holoMap, ContinuousLinearEquiv.symm_apply_apply] at h
  obtain ⟨h₁, h₂⟩ := h
  rw [holoMap]
  set u := ‖cornerDeriv 0 (equivRealProdCLM.symm y)‖ ^ 2
  set v := ‖turnDeriv k (turnBack k (equivRealProdCLM.symm y))‖ ^ 2
  set A := puncturedDensity ({0, dualHeight k} : Finset ℝ) y
  set B := puncturedDensity ({0, k} : Finset ℝ)
    (equivRealProdCLM (turnBack k (equivRealProdCLM.symm y)))
  have hu : 0 ≤ u := sq_nonneg _
  have e : A = A * v * u := by linear_combination (-A) * hn
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_right h₂ hu],
    by nlinarith [mul_le_mul_of_nonneg_right h₁ hu]⟩

end FloerTheory.RectangleSigns

end
