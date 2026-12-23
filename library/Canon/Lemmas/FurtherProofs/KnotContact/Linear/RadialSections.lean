/-
Sections that decay at infinity up to a multiple of the radial vector.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.EndWeight
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugeIndex
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Spaces
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Targets
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.AddedSection

/-!
# Sections with a radial limit

In the spaces whose weight lets sections grow at infinity the linear problem of a disc has the index
of the spaces whose weight makes them decay there, with one more dimension: a section that tends to
the radial vector.  So a section of the first kind whose image decays is one of the second kind up
to a multiple of that section.

## Main results

* `KnotContact.DiscProblem.IsMarkedBy.exists_section`: admitted sections in the weighted spaces.
* `KnotContact.DiscProblem.IsGaugedBy.exists_eq_add_smul`: sections with images that decay.
* `KnotContact.DiscProblem.IsGaugedBy.exists_isInvertible_iff`: bordered operators on both spaces.
-/

open MeasureTheory Set Filter Asymptotics Topology
open scoped ContDiff
open Bornology (cobounded)
open ScaledHalfPlane (BorderedOperator area jet scale)

noncomputable section

namespace KnotContact

open Gluing (endWeight isWeight_endWeight)

/-- At a puncture the jet of a section that decays exponentially is at most a power of the
distance. -/
private theorem exists_isBigO_jet {P : DiscProblem} {X : Finset ℂ} (hX : P.IsMarkedBy X)
    {ξ : ℂ → Vec} (hξ : ContDiffOn ℝ ∞ ξ (puncturedHalf P.puncture)) (i : Fin P.arity)
    (h : IsExpDecaying (-1) fun w => ξ (P.puncture i + Complex.exp w)) :
    ∃ κ > (0 : ℝ), jet X ξ =O[𝓝[upperHalf \ X] (P.puncture i : ℂ)]
      fun z => ‖z - P.puncture i‖ ^ κ := by
  have ha : (P.puncture i : ℂ) ∈ X := (hX.2 _).2 ⟨i, rfl⟩
  obtain ⟨R, hR⟩ := exists_contDiffOn_end hξ i
  obtain ⟨κ, hκ, C, N, hC⟩ := h.prodMk_fderivWithin hR 0
  refine ⟨κ, hκ, .of_bound C ?_⟩
  have h1 : Tendsto (fun z : ℂ => ‖z - P.puncture i‖) (𝓝[upperHalf \ X] (P.puncture i : ℂ))
      (𝓝 0) := ((by fun_prop : Continuous fun z : ℂ => ‖z - P.puncture i‖).tendsto' _ _
        (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, h1.eventually_lt_const (Real.exp_pos (-max N (R + 1)))]
    with z hz hz1
  obtain ⟨w, hw, hzw, hwr⟩ := exists_exp_eq hz.1 (x := P.puncture i) fun h => hz.2 (h ▸ ha)
  rw [hwr, Real.exp_lt_exp] at hz1
  have h2 : N ≤ -1 * w.re := by linarith [le_max_left N (R + 1)]
  have h3 : R < -1 * w.re := by linarith [le_max_right N (R + 1)]
  have h4 := hC w hw h2
  rw [norm_iteratedFDerivWithin_zero, ← hzw] at h4
  have h5 : C * Real.exp (-κ * (-1 * w.re)) = C * ‖‖z - P.puncture i‖ ^ κ‖ := by
    rw [Real.norm_of_nonneg (by positivity), hwr, ← Real.exp_mul]
    ring_nf
  have h6 (b : ℂ) (hb : ‖b‖ = 1) : ‖scale X z • fderivWithin ℝ ξ upperHalf z b‖ ≤
      ‖fderivWithin ℝ (fun w => ξ (P.puncture i + Complex.exp w)) endStrip w‖ := by
    have h7 := fderivWithin_comp_exp hw
      ((contDiffWithinAt_of_end hR hw h3).differentiableWithinAt (by simp)) ((Complex.exp w)⁻¹ * b)
    rw [mul_inv_cancel_left₀ (Complex.exp_ne_zero w), ← hzw] at h7
    have h8 : 0 < ‖z - P.puncture i‖ := hwr ▸ Real.exp_pos _
    have h9 : ‖(Complex.exp w)⁻¹ * b‖ = ‖z - P.puncture i‖⁻¹ := by
      rw [norm_mul, hb, mul_one, norm_inv, Complex.norm_exp, hwr]
    rw [← h7, norm_smul, Real.norm_of_nonneg (ScaledHalfPlane.scale_pos hX.1.1 hz.2).le]
    calc _ ≤ ‖z - P.puncture i‖ * (_ * ‖(Complex.exp w)⁻¹ * b‖) :=
          mul_le_mul (ScaledHalfPlane.scale_le ha fun h => hz.2 (h ▸ ha))
            (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) h8.le
      _ = _ := by rw [h9, mul_comm, mul_assoc, inv_mul_cancel₀ h8.ne', mul_one]
  rw [← h5]
  refine (max_le ?_ (max_le ?_ ?_)).trans h4
  · exact le_max_left _ _
  · exact (h6 1 (by simp)).trans (le_max_right _ _)
  · exact (h6 Complex.I (by simp)).trans (le_max_right _ _)

/-- The jet of an admitted section is bounded. -/
private theorem exists_norm_jet_le {P : DiscProblem} {X : Finset ℂ} (hX : P.IsMarkedBy X)
    {η : ℂ → Vec} (hη : η ∈ P.sections) : ∃ C, ∀ z ∈ upperHalf \ X, ‖jet X η z‖ ≤ C := by
  obtain ⟨-, hs, -, hi, a, ha⟩ := hη
  obtain ⟨C, hC⟩ := hX.exists_norm_fderiv_le (hX.sdiff_eq ▸ hs) fun e => by
    obtain ⟨R, hR⟩ := exists_mapsTo_endPoint P.puncture e
    have h1 := hs.comp (contDiff_endPoint _ e).contDiffOn hR
    cases e with
    | none =>
      refine IsExpDecaying.isEndBounded_of_sub (.inl rfl) (T := fun _ => a • P.radial) ?_
        contDiffOn_const h1
      simpa only [endPoint_none, endSign, Option.elim_none] using ha
    | some i => exact (hi i).isEndBounded (.inr rfl) h1
  have h2 (z) (hz : z ∈ upperHalf \ (X : Set ℂ)) (b : ℂ) (hb : ‖b‖ = 1) :
      ‖scale X z • fderivWithin ℝ η upperHalf z b‖ ≤ C := by
    have h3 := ScaledHalfPlane.scale_pos hX.1.1 hz.2
    rw [norm_smul, Real.norm_of_nonneg h3.le]
    exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.unit_le_opNorm _ _ hb.le) h3.le).trans
      (hC z hz).2
  exact ⟨C, fun z hz => max_le (hC z hz).1 (max_le (h2 z hz 1 (by simp)) (h2 z hz Complex.I
    (by simp)))⟩

/-- An admitted section lies in the weighted spaces for small weights that let sections grow at
infinity. -/
theorem DiscProblem.IsMarkedBy.exists_section {P : DiscProblem} {X : Finset ℂ} (hX : P.IsMarkedBy X)
    {η : ℂ → Vec} (hη : η ∈ P.sections) : ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ δ' : ℝ, 2 * δ' < δ →
      ∃ ξ : ScaledHalfPlane.sections X (endWeight X δ δ') fun s => (P.frame s).range,
        ξ.1 =ᵐ[area X (endWeight X δ δ')] jet X η := by
  have hs' : ContDiffOn ℝ ∞ η (upperHalf \ X) := hX.sdiff_eq ▸ hη.2.1
  choose κ hκ hκη using fun i => exists_isBigO_jet hX hη.2.1 i (hη.2.2.2.1 i)
  obtain ⟨C, hC⟩ := exists_norm_jet_le hX hη
  obtain ⟨δ₀, hδ₀, h⟩ : ∃ δ₀ > 0, ∀ i, δ₀ ≤ κ i := by
    obtain h | h := isEmpty_or_nonempty (Fin P.arity)
    · exact ⟨1, one_pos, h.elim⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min κ
      exact ⟨κ i, hκ i, hi⟩
  refine ⟨δ₀, hδ₀, fun δ hδ δ' hδ' => ScaledHalfPlane.exists_section hX.1 hs' (fun s hs =>
    hη.2.2.1 s fun i hi => hs ((hX.2 s).2 ⟨i, hi⟩)) (Gluing.memLp_endWeight hX.1
      (ScaledHalfPlane.continuousOn_jet hX.1 hs') (fun a ha => ?_) ⟨0, by linarith, ?_⟩)⟩
  · obtain ⟨i, rfl⟩ := (hX.2 a).1 ha
    exact ⟨κ i, hδ.2.trans_le (h i), hκη i⟩
  · refine .of_bound C ?_
    filter_upwards [mem_inf_of_left (Bornology.isBounded_def.1 X.finite_toSet.isBounded),
      mem_inf_of_right (mem_principal_self _)] with z h1 h2
    simpa using hC z ⟨h2, h1⟩

/-- Weights that make sections decay at infinity grow there. -/
private theorem tendsto_endWeight {X : Finset ℂ} (hX : X.Nonempty) {δ δ' : ℝ} (hδ : 0 ≤ δ)
    (h : δ < 2 * δ') : Tendsto (endWeight X δ δ') (cobounded ℂ) atTop := by
  obtain ⟨a, ha⟩ := hX
  have h1 : Tendsto (fun z : ℂ => 2 ^ (-δ) * ‖z‖ ^ (2 * δ' - δ)) (cobounded ℂ) atTop :=
    ((tendsto_rpow_atTop (sub_pos.2 h)).comp tendsto_norm_cobounded_atTop).const_mul_atTop
      (by positivity)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop ‖a‖,
    Bornology.isBounded_def.1 X.finite_toSet.isBounded] with z hz hzX
  have h2 : 0 < ‖z‖ := (norm_nonneg a).trans_lt hz
  have h3 : scale X z ≤ 2 * ‖z‖ := (ScaledHalfPlane.scale_le ha
    (ne_of_mem_of_not_mem ha hzX).symm).trans (by linarith [norm_sub_le z a])
  have h4 := ScaledHalfPlane.scale_pos ⟨a, ha⟩ hzX
  calc 2 ^ (-δ) * ‖z‖ ^ (2 * δ' - δ) = (2 * ‖z‖) ^ (-δ) * (‖z‖ ^ 2) ^ δ' := by
        rw [Real.mul_rpow zero_le_two h2.le, ← Real.rpow_natCast, ← Real.rpow_mul h2.le, mul_assoc,
          ← Real.rpow_add h2, Nat.cast_ofNat, neg_add_eq_sub]
    _ ≤ endWeight X δ δ' z := mul_le_mul (Real.rpow_le_rpow_of_nonpos h4 h3 (neg_nonpos.2 hδ))
        (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) (by positivity)
        (Real.rpow_nonneg h4.le _)

namespace DiscProblem.IsGaugedBy

variable {P : DiscProblem} {Φ : ℂ → Vec →L[ℂ] Vec} {T : Option (Fin P.arity) → ℝ → Vec →L[ℝ] Vec}
  {X : Finset ℂ} {n : Option (Fin P.arity) → ℤ} {U Q : Type*} [Fintype U] [Fintype Q]

/-- The data of the two spaces: a section with a limit is not one of those that decay. -/
private theorem exists_spaces (h : P.IsGaugedBy Φ T) (hX : P.IsMarkedBy X)
    (hT : ∀ e, IsSlowEnd (T e) (n e)) {η : ℂ → Vec} {r : Vec} (hη : η ∈ P.sections) (hr : r ≠ 0)
    (hηr : IsExpDecaying 1 fun w => η (Complex.exp w) - r) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ e ∈ Ioo (0 : ℝ) δ₀, ∀ e' ∈ Ioo (0 : ℝ) δ₀,
      let w := endWeight X δ ((δ + e) / 2)
      let w' := endWeight X δ ((δ - e') / 2)
      let F s := (P.frame s).range
      let A := ScaledHalfPlane.operator X w F P.potential
      let A' := ScaledHalfPlane.operator X w' F P.potential
      (∀ z ∈ upperHalf \ X, w' z ≤ 1 * w z) ∧ A.IsFredholm ∧ A'.IsFredholm ∧
        A'.toLinearMap.index = A.toLinearMap.index + 1 ∧
        ∃ ξ : ScaledHalfPlane.sections X w' F, ξ.1 =ᵐ[area X w'] jet X η ∧
          ∀ ζ : ScaledHalfPlane.sections X w F, ¬ζ.1 =ᵐ[volume.restrict upperHalf] ξ.1 := by
  have hη' : ContDiffOn ℝ ∞ η (upperHalf \ X) := hX.sdiff_eq ▸ hη.2.1
  obtain ⟨δ₁, hδ₁, h1⟩ := h.exists_index hX hT
  obtain ⟨δ₂, hδ₂, h2⟩ := hX.exists_section hη
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ e he e' he' => ?_⟩
  simp only [mem_Ioo, lt_min_iff] at hδ he he'
  obtain ⟨c, hw⟩ := isWeight_endWeight hX.1 δ ((δ + e) / 2)
  obtain ⟨c', hw'⟩ := isWeight_endWeight hX.1 δ ((δ - e') / 2)
  obtain ⟨ξ, hξ⟩ := h2 δ ⟨hδ.1, hδ.2.2⟩ ((δ - e') / 2) (by linarith)
  obtain ⟨h4, h5⟩ := h1 δ ⟨hδ.1, hδ.2.1⟩ ((δ + e) / 2) (by
    rw [mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_left, abs_of_pos he.1]; exact he.2.1)
      (by linarith)
  obtain ⟨h6, h7⟩ := h1 δ ⟨hδ.1, hδ.2.1⟩ ((δ - e') / 2) (by
    rw [mul_div_cancel₀ _ two_ne_zero, sub_sub_cancel_left, abs_neg, abs_of_pos he'.1]
    exact he'.2.1) (by linarith)
  refine ⟨fun z hz => ?_, h4, h6, ?_, ξ, hξ, fun ζ hζ => ?_⟩
  · rw [one_mul]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖z‖])
      (by linarith)) (Real.rpow_nonneg (ScaledHalfPlane.scale_pos hX.1.1 hz.2).le _)
  · rw [h7, h5, if_pos (by linarith), if_neg (by linarith)]
    ring
  · obtain ⟨K, -, hK⟩ := ScaledHalfPlane.exists_representative 3 X.card c
    obtain ⟨u, hu, -, hζu, hKu, -⟩ := hK X _ hX.1 le_rfl hw _ ζ
    have h8 : EqOn u η (upperHalf \ X) := ScaledHalfPlane.eqOn_of_ae_eq hX.1 hw hu hη'.continuousOn
      (by
        rw [Filter.EventuallyEq, ScaledHalfPlane.ae_area_iff hX.1 hw]
        filter_upwards [(ScaledHalfPlane.ae_area_iff hX.1 hw).1 hζu, hζ,
          (ScaledHalfPlane.ae_area_iff hX.1 hw').1 hξ] with z h8 h9 h10
        rw [← h8, h9, h10]
        rfl)
    obtain ⟨N, hN⟩ := hηr.exists_norm_lt (half_pos (norm_pos_iff.2 hr))
    have h9 : Tendsto (fun t : ℝ => Complex.exp t) atTop (cobounded ℂ) :=
      tendsto_norm_atTop_iff_cobounded.1 (by simpa [Complex.norm_exp] using Real.tendsto_exp_atTop)
    obtain ⟨t, ht1, ht2, ht3⟩ := ((eventually_ge_atTop N).and (((tendsto_endWeight hX.1.1 hδ.1.le
      (by linarith : δ < 2 * ((δ + e) / 2))).comp h9).eventually_gt_atTop
        (K * ‖ζ‖ / (‖r‖ / 2)) |>.and (h9 (Bornology.isBounded_def.1
          X.finite_toSet.isBounded)))).exists
    have h10 : Complex.exp t ∈ upperHalf \ (X : Set ℂ) :=
      ⟨by simp [upperHalf, ← Complex.ofReal_exp], ht3⟩
    have h11 := hKu _ h10
    have h12 := hN t (by simp [endStrip, Real.pi_pos.le]) (by simpa using ht1)
    rw [h8 h10] at h11
    rw [Function.comp_apply, div_lt_iff₀ (by positivity)] at ht2
    have h13 := norm_sub_norm_le r (r - η (Complex.exp t))
    rw [sub_sub_cancel, norm_sub_rev] at h13
    have h14 := mul_le_mul_of_nonneg_left (show ‖r‖ / 2 ≤ ‖η (Complex.exp t)‖ by linarith)
      (hw.pos _ h10).le
    linarith

/-- The operator is bounded. -/
private theorem isBoundedField (h : P.IsGaugedBy Φ T) (hX : P.IsMarkedBy X) (w : ℂ → ℝ) :
    FloerAnalysis.GLUA.IsBoundedField (area X w) (ScaledHalfPlane.symbol X P.potential) := by
  obtain ⟨C, hC⟩ := h.exists_norm_potential_le hX
  exact ScaledHalfPlane.isBoundedField_symbol hX.1
    (hX.sdiff_eq ▸ h.contDiffOn_potential.continuousOn) hC

/-- The operator in the scaled jet. -/
private theorem symbol_jet (hX : P.IsMarkedBy X) (η : ℂ → Vec) {z : ℂ} (hz : z ∈ upperHalf \ X) :
    ScaledHalfPlane.symbol X P.potential z (jet X η z) = scale X z • P.operator η z := by
  have hz' : z ∈ puncturedHalf P.puncture := hX.sdiff_eq ▸ hz
  rw [ScaledHalfPlane.symbol_apply, operator, dbarOperator, if_pos hz', add_comm]
  change scale X z • _ + Complex.I • scale X z • _ + scale X z • P.potential z (η z) = _
  rw [smul_comm Complex.I, ← smul_add, ← smul_add]

/-- **Sections with a radial limit.**  A section that may grow at infinity decays there up to a
multiple of a section with a limit, if its image does. -/
theorem exists_eq_add_smul (h : P.IsGaugedBy Φ T) (hX : P.IsMarkedBy X)
    (hT : ∀ e, IsSlowEnd (T e) (n e)) {η : ℂ → Vec} {r : Vec} (hη : η ∈ P.sections) (hr : r ≠ 0)
    (hηr : IsExpDecaying 1 fun w => η (Complex.exp w) - r)
    (hLη : P.operator η ∈ discTargets P.puncture) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ e ∈ Ioo (0 : ℝ) δ₀, ∀ e' ∈ Ioo (0 : ℝ) δ₀,
      let w := endWeight X δ ((δ + e) / 2)
      let w' := endWeight X δ ((δ - e') / 2)
      let F s := (P.frame s).range
      ∀ (ξ' : ScaledHalfPlane.sections X w' F) (g : Lp Vec 4 (area X w)),
        ScaledHalfPlane.operator X w' F P.potential ξ' =ᵐ[volume.restrict upperHalf] g →
          ∃ (ξ : ScaledHalfPlane.sections X w F) (s : ℝ),
            ξ'.1 =ᵐ[volume.restrict upperHalf] fun z => ξ.1 z + s • jet X η z := by
  obtain ⟨δ₁, hδ₁, h1⟩ := h.exists_spaces hX hT hη hr hηr
  obtain ⟨δ₂, hδ₂, h2⟩ := exists_memLp_scale_smul hX hLη
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ e he e' he' => ?_⟩
  simp only [mem_Ioo, lt_min_iff] at hδ he he'
  intro w w' F ξ' g hg
  obtain ⟨h3, h4, h5, h6, ξ, hξ, h7⟩ := h1 δ ⟨hδ.1, hδ.2.1⟩ e ⟨he.1, he.2.1⟩ e' ⟨he'.1, he'.2.1⟩
  obtain ⟨c, hw⟩ := isWeight_endWeight hX.1 δ ((δ + e) / 2)
  obtain ⟨c', hw'⟩ := isWeight_endWeight hX.1 δ ((δ - e') / 2)
  have hm := h2 δ ⟨hδ.1, hδ.2.2⟩ ((δ + e) / 2) (by
    rw [abs_of_pos (by linarith)]
    linarith)
  obtain ⟨i, j, hi, hj, hi', hj', hij⟩ := ScaledHalfPlane.exists_inclusion_add hX.1 hw hw' h3
    (h.isBoundedField hX _) (h.isBoundedField hX _) (ξ := ξ) (g := hm.toLp) (by
      filter_upwards [(ScaledHalfPlane.ae_area_iff hX.1 hw').1
        (ScaledHalfPlane.coeFn_operator (h.isBoundedField hX _) ξ),
        (ScaledHalfPlane.ae_area_iff hX.1 hw').1 hξ,
        (ScaledHalfPlane.ae_area_iff hX.1 hw).1 hm.coeFn_toLp,
        ScaledHalfPlane.ae_restrict_mem_diff X] with z h8 h9 h10 hz
      rw [h8, h9, h10, symbol_jet hX η hz]) h7
  obtain ⟨h8, h9⟩ := ScaledHalfPlane.isFredholm_coprod h4 (.toSpanSingleton ℝ hm.toLp)
  obtain ⟨⟨ζ, s⟩, rfl, -⟩ := ScaledHalfPlane.exists_eq_of_nested h8 h5
    (by rw [h9, h6, Module.finrank_self, Nat.cast_one]) hi hj (fun x => hij x.1 x.2) (x' := ξ')
    (y := g) (Lp.ext ((ScaledHalfPlane.ae_area_iff hX.1 hw').2 (hg.trans (hj' g).symm)))
  refine ⟨ζ, s, ?_⟩
  filter_upwards [hi' ζ s, (ScaledHalfPlane.ae_area_iff hX.1 hw').1 hξ] with z h10 h11
  rw [h10, h11]

/-- **Sections with a radial limit.**  The problem with the added unknowns `v` and equations `f` is
invertible in the spaces of sections that may grow at infinity, if and only if it is so in those of
sections that decay there, with one more unknown for a section with a limit. -/
theorem exists_isInvertible_iff (h : P.IsGaugedBy Φ T) (hX : P.IsMarkedBy X)
    (hT : ∀ e, IsSlowEnd (T e) (n e)) {η : ℂ → Vec} {r : Vec} (hη : η ∈ P.sections) (hr : r ≠ 0)
    (hηr : IsExpDecaying 1 fun w => η (Complex.exp w) - r)
    (hLη : P.operator η ∈ discTargets P.puncture) {v : U → ℂ → Vec}
    (hv : ∀ j, v j ∈ discTargets P.puncture) {f : Q → ℂ →₀ (Vec →L[ℝ] ℝ)}
    (hf : ∀ i, ∀ z ∈ (f i).support, z ∈ upperHalf \ X)
    (h0 : ∀ i, ((f i).sum fun z ℓ => ℓ (η z)) = 0) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ e ∈ Ioo (0 : ℝ) δ₀, ∀ e' ∈ Ioo (0 : ℝ) δ₀,
      (∃ M, (⟨X, endWeight X δ ((δ + e) / 2), fun s => (P.frame s).range, P.potential,
        Sum.elim v fun _ => P.operator η, f⟩ : BorderedOperator 3 (U ⊕ Unit) Q).IsInvertible M) ↔
      ∃ M, (⟨X, endWeight X δ ((δ - e') / 2), fun s => (P.frame s).range, P.potential, v, f⟩ :
        BorderedOperator 3 U Q).IsInvertible M := by
  obtain ⟨δ₁, hδ₁, h1⟩ := h.exists_spaces hX hT hη hr hηr
  obtain ⟨δ₂, hδ₂, h2⟩ : ∃ δ₂ > 0, ∀ δ ∈ Ioo 0 δ₂, ∀ δ', |δ'| < δ₂ → ∀ j, MemLp (fun z =>
      scale X z • (Sum.elim v fun _ : Unit => P.operator η) j z) 4 (area X (endWeight X δ δ')) := by
    choose κ hκ h3 using fun j : U ⊕ Unit => exists_memLp_scale_smul hX
      (f := (Sum.elim v fun _ : Unit => P.operator η) j) (by cases j; exacts [hv _, hLη])
    obtain ⟨j₀, hj₀⟩ := Finite.exists_min κ
    exact ⟨κ j₀, hκ j₀, fun δ hδ δ' hδ' j => h3 j δ ⟨hδ.1, hδ.2.trans_le (hj₀ j)⟩ δ'
      (hδ'.trans_le (hj₀ j))⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ e he e' he' => ?_⟩
  simp only [mem_Ioo, lt_min_iff] at hδ he he'
  obtain ⟨h3, h4, h5, h6, ξ, hξ, h7⟩ := h1 δ ⟨hδ.1, hδ.2.1⟩ e ⟨he.1, he.2.1⟩ e' ⟨he'.1, he'.2.1⟩
  obtain ⟨c, hw⟩ := isWeight_endWeight hX.1 δ ((δ + e) / 2)
  obtain ⟨c', hw'⟩ := isWeight_endWeight hX.1 δ ((δ - e') / 2)
  exact BorderedOperator.isInvertible_iff_addSection (⟨X, endWeight X δ ((δ - e') / 2),
    fun s => (P.frame s).range, P.potential, v, f⟩ : BorderedOperator 3 U Q) hX.1 hw hw' h3
    (h.isBoundedField hX _) (h.isBoundedField hX _) hf (hX.sdiff_eq ▸ hη.2.1.continuousOn) hξ
    (fun z hz => symbol_jet hX η hz) (h2 δ ⟨hδ.1, hδ.2.2⟩ _ (by
      rw [abs_of_pos (by linarith)]
      linarith)) h0 h7 h4 h5 h6

end DiscProblem.IsGaugedBy

end KnotContact

end
