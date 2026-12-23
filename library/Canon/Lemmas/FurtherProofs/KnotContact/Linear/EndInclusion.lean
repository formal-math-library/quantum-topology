/-
The weighted spaces of the half plane for weights with different exponents at the ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugeEquiv
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Spaces
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Targets
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Inclusion

/-!
# Weights with different exponents

The weights are exponential in the strip coordinates of the ends.  So a map lies in a weighted space
if its values at the ends are small enough, and sections for larger exponents are ones for smaller
exponents.  An admitted section lies in the spaces of sections that decay slowly at the punctures
and may grow at infinity.

## Main results

* `KnotContact.exists_inclusion_endWeight`: the inclusions of weighted spaces.
* `KnotContact.DiscProblem.IsMarkedBy.memLp_endWeight`: maps that are small at the ends.
* `KnotContact.DiscProblem.IsMarkedBy.eventually_exists_section`: admitted sections.
-/

open MeasureTheory Set Filter Topology Bornology Asymptotics
open scoped ContDiff
open ScaledHalfPlane (area scale jet IsMarking)
open FloerAnalysis (GLUA.IsBoundedField)

noncomputable section

namespace KnotContact

open Gluing (endWeight)

/-- Weights with larger exponents are larger. -/
theorem exists_endWeight_le_mul {X : Finset ℂ} (hX : IsMarking X) {δ δ' d d' : ℝ} (hd : d ≤ δ)
    (hd' : 2 * d' - d ≤ 2 * δ' - δ) :
    ∃ c, 1 ≤ c ∧ ∀ z ∈ upperHalf \ (X : Set ℂ), endWeight X d d' z ≤ c * endWeight X δ δ' z := by
  obtain ⟨a, ha⟩ := hX.1
  have hK : 1 ≤ 2 * (1 + ‖a‖ ^ 2) := by nlinarith [sq_nonneg ‖a‖]
  refine ⟨(2 * (1 + ‖a‖ ^ 2)) ^ ((δ - d) / 2), Real.one_le_rpow hK (by linarith), fun z hz => ?_⟩
  have hs := ScaledHalfPlane.scale_pos hX.1 (z := z) hz.2
  have hN : 1 ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
  have h1 : scale X z ^ 2 ≤ 2 * (1 + ‖a‖ ^ 2) * (1 + ‖z‖ ^ 2) := by
    have h2 : scale X z ≤ ‖z‖ + ‖a‖ :=
      (ScaledHalfPlane.scale_le ha (by rintro rfl; exact hz.2 ha)).trans (norm_sub_le z a)
    nlinarith [sq_nonneg (‖z‖ - ‖a‖), mul_nonneg (sq_nonneg ‖a‖) (sq_nonneg ‖z‖)]
  have h2 : scale X z ^ (-d) = scale X z ^ (-δ) * (scale X z ^ 2) ^ ((δ - d) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]
    congr 1
    push_cast
    ring
  calc endWeight X d d' z
      ≤ scale X z ^ (-δ) * (2 * (1 + ‖a‖ ^ 2) * (1 + ‖z‖ ^ 2)) ^ ((δ - d) / 2) *
        (1 + ‖z‖ ^ 2) ^ d' := by
        rw [endWeight, h2]
        gcongr
    _ = (2 * (1 + ‖a‖ ^ 2)) ^ ((δ - d) / 2) *
        (scale X z ^ (-δ) * (1 + ‖z‖ ^ 2) ^ ((δ - d) / 2 + d')) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_add (by positivity)]
        ring
    _ ≤ _ := by
        rw [endWeight]
        gcongr
        linarith

/-- Sections and right-hand sides for a weight with larger exponents are ones for the weight with
the smaller ones. -/
theorem exists_inclusion_endWeight {X : Finset ℂ} (hX : IsMarking X) {δ δ' d d' : ℝ} (hd : d ≤ δ)
    (hd' : 2 * d' - d ≤ 2 * δ' - δ) (F : ℝ → Submodule ℝ Vec) :
    ∃ (i : ScaledHalfPlane.sections X (endWeight X δ δ') F →L[ℝ]
          ScaledHalfPlane.sections X (endWeight X d d') F)
      (j : Lp Vec 4 (area X (endWeight X δ δ')) →L[ℝ] Lp Vec 4 (area X (endWeight X d d'))),
      Function.Injective i ∧ DenseRange j ∧
      (∀ ξ, ((i ξ).1 : ℂ → _) =ᵐ[volume.restrict upperHalf] ξ.1) ∧
      (∀ f, (j f : ℂ → _) =ᵐ[volume.restrict upperHalf] f) ∧
      ∀ B, (∀ w, GLUA.IsBoundedField (area X w) (ScaledHalfPlane.symbol X B)) → ∀ ξ,
        ScaledHalfPlane.operator X (endWeight X d d') F B (i ξ) =
          j (ScaledHalfPlane.operator X (endWeight X δ δ') F B ξ) := by
  obtain ⟨c, hc, hcw⟩ := exists_endWeight_le_mul hX hd hd'
  obtain ⟨C, hw⟩ := Gluing.isWeight_endWeight hX δ δ'
  obtain ⟨C', hw'⟩ := Gluing.isWeight_endWeight hX d d'
  have hs {z : ℂ} (hz : z ∈ upperHalf \ (X : Set ℂ)) := ScaledHalfPlane.scale_pos hX.1 hz.2
  have hae := ScaledHalfPlane.ae_restrict_mem_diff X
  obtain ⟨i, j, hi, hj, hi', hj', hij⟩ := ScaledHalfPlane.exists_inclusion hX hX hw hw' hc
    (fun z hz => by
      rw [Finset.union_self] at hz
      exact ⟨hcw z hz, le_mul_of_one_le_left (hs hz).le hc, le_mul_of_one_le_left (hs hz).le hc⟩) F
  refine ⟨i, j, hi, hj, fun ξ => ?_, fun f => ?_, fun B hB ξ => hij B (hB _) (hB _) ξ⟩
  · filter_upwards [hi' ξ, hae] with z e hz
    rw [e, div_self (hs hz).ne', one_smul]
  · filter_upwards [hj' f, hae] with z e hz
    rw [e, div_self (hs hz).ne', one_smul]

namespace DiscProblem.IsMarkedBy

variable {P : DiscProblem} {X : Finset ℂ} (hX : P.IsMarkedBy X)
include hX

/-- Maps that are small at the ends, or do not grow too fast there, lie in the weighted spaces. -/
theorem memLp_endWeight {E : Type*} [NormedAddCommGroup E] {g : ℂ → E}
    (hg : ContinuousOn g (upperHalf \ X)) {δ δ' : ℝ}
    (h : ∀ e, ∃ κ > (e.elim (2 * δ' - δ) fun _ => δ : ℝ), ∃ C R : ℝ, ∀ w ∈ endStrip,
      R ≤ endSign e * w.re →
        ‖g (endPoint P.puncture e w)‖ ≤ C * Real.exp (-κ * (endSign e * w.re))) :
    MemLp g 4 (area X (endWeight X δ δ')) := by
  refine Gluing.memLp_endWeight hX.1 hg (fun a ha => ?_) ?_
  · obtain ⟨i, rfl⟩ := (hX.2 a).1 ha
    obtain ⟨κ, hκ, C, R, hC⟩ := h (some i)
    refine ⟨κ, hκ, IsBigO.of_bound C ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds (P.puncture i : ℂ) (Real.exp_pos (-R)))] with z hz hzR
    obtain ⟨w, hw, hzw, hn⟩ := exists_exp_eq hz.1 (x := P.puncture i) fun h => hz.2 (h ▸ ha)
    rw [mem_closedBall_iff_norm, hn, Real.exp_le_exp] at hzR
    have h1 := hC w hw (by rw [endSign, Option.elim_some]; linarith)
    rw [endPoint, Option.elim_some, ← hzw, endSign, Option.elim_some] at h1
    rw [Real.norm_of_nonneg (by positivity), hn, ← Real.exp_mul]
    refine h1.trans_eq ?_
    ring_nf
  · obtain ⟨κ, hκ, C, R, hC⟩ := h none
    refine ⟨κ, hκ, IsBigO.of_bound C ?_⟩
    filter_upwards [mem_inf_of_right (mem_principal_self _), mem_inf_of_left
      (tendsto_norm_cobounded_atTop.eventually_ge_atTop (Real.exp R))] with z hz hzR
    have hz0 : z ≠ (0 : ℝ) := by
      rintro rfl
      rw [Complex.ofReal_zero, norm_zero] at hzR
      exact (Real.exp_pos R).not_ge hzR
    obtain ⟨w, hw, hzw, hn⟩ := exists_exp_eq hz hz0
    rw [Complex.ofReal_zero, zero_add] at hzw
    rw [Complex.ofReal_zero, sub_zero] at hn
    rw [hn, Real.exp_le_exp] at hzR
    have h1 := hC w hw (by rwa [endSign, Option.elim_none, one_mul])
    rw [endPoint_none, ← hzw, endSign, Option.elim_none, one_mul] at h1
    rw [Real.norm_of_nonneg (by positivity), hn, ← Real.exp_mul]
    refine h1.trans_eq ?_
    ring_nf

/-- The scaled jet at an end in the strip coordinate. -/
theorem exists_norm_jet_le {v : ℂ → Vec} (hv : ContDiffOn ℝ ∞ v (upperHalf \ X))
    (e : Option (Fin P.arity)) : ∃ R, ∀ w ∈ endStrip, R ≤ endSign e * w.re →
      ‖jet X v (endPoint P.puncture e w)‖ ≤ 2 * ‖(v (endPoint P.puncture e w),
        fderivWithin ℝ (fun w => v (endPoint P.puncture e w)) endStrip w)‖ := by
  obtain ⟨R, hR⟩ := hX.exists_scale_le e
  obtain ⟨R', hR'⟩ := exists_mapsTo_endPoint P.puncture e
  refine ⟨max R (R' + 1), fun w hw hN => ?_⟩
  have hw' : R' < endSign e * w.re := by linarith [le_of_max_le_right hN]
  have h1 : endPoint P.puncture e w ∈ upperHalf \ X := hX.sdiff_eq ▸ hR' ⟨hw, hw'⟩
  have hs := ScaledHalfPlane.scale_pos hX.1.1 h1.2
  have h2 : DifferentiableWithinAt ℝ (fun w => v (endPoint P.puncture e w)) endStrip w :=
    (((hX.sdiff_eq ▸ hv).comp (contDiff_endPoint _ _).contDiffOn hR' w
      ⟨hw, hw'⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _
        ((isOpen_endSide _ _).mem_nhds hw'))).differentiableWithinAt (by simp)
  set D := fderivWithin ℝ (fun w => v (endPoint P.puncture e w)) endStrip w
  have h3 : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖scale X (endPoint P.puncture e w) •
      fderivWithin ℝ v upperHalf (endPoint P.puncture e w) ζ‖ ≤ 2 * ‖D‖ := fun ζ hζ => by
    have h4 := fderivWithin_comp_exp (x := e.elim 0 P.puncture) hw h2 ((Complex.exp w)⁻¹ * ζ)
    rw [mul_inv_cancel_left₀ (Complex.exp_ne_zero w)] at h4
    have h5 : fderivWithin ℝ v upperHalf (endPoint P.puncture e w) ζ =
      D ((Complex.exp w)⁻¹ * ζ) := h4.symm
    have h6 := D.le_opNorm ((Complex.exp w)⁻¹ * ζ)
    rw [norm_mul, norm_inv, hζ, mul_one] at h6
    have h7 : 0 < ‖Complex.exp w‖ := norm_pos_iff.2 (Complex.exp_ne_zero w)
    rw [norm_smul, Real.norm_of_nonneg hs.le, h5]
    calc _ ≤ 2 * ‖Complex.exp w‖ * (‖D‖ * ‖Complex.exp w‖⁻¹) := by
          gcongr
          exact hR w (le_of_max_le_left hN)
      _ = 2 * ‖D‖ := by field_simp
  have h4 := norm_fst_le (v (endPoint P.puncture e w), D)
  have h5 := norm_snd_le (v (endPoint P.puncture e w), D)
  refine max_le (h4.trans ?_) (max_le ((h3 1 norm_one).trans ?_)
    ((h3 _ Complex.norm_I).trans ?_))
  · linarith [norm_nonneg (v (endPoint P.puncture e w), D)]
  all_goals exact mul_le_mul_of_nonneg_left h5 zero_le_two

/-- An admitted section lies in the spaces of sections that decay slowly at the punctures and may
grow at infinity. -/
theorem eventually_exists_section {v : ℂ → Vec} (hv : v ∈ P.sections) : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∀ δ', 2 * δ' < δ → ∃ ξ : ScaledHalfPlane.sections X (endWeight X δ δ')
      (fun s => (P.frame s).range), (ξ.1 : ℂ → _) =ᵐ[area X (endWeight X δ δ')] jet X v := by
  obtain ⟨-, hvs, hvF, hve, a, hvt⟩ := hv
  have hvs' : ContDiffOn ℝ ∞ v (upperHalf \ X) := hX.sdiff_eq ▸ hvs
  have he : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ κ > δ, ∃ C R : ℝ, ∀ w ∈ endStrip,
      R ≤ endSign (some i) * w.re → ‖jet X v (endPoint P.puncture (some i) w)‖ ≤
        C * Real.exp (-κ * (endSign (some i) * w.re)) := fun i => by
    obtain ⟨R, hR⟩ := hX.exists_norm_jet_le hvs' (some i)
    obtain ⟨R', hR'⟩ := exists_contDiffOn_end hvs i
    obtain ⟨κ, hκ, C, N, hC⟩ := (hve i).prodMk_fderivWithin hR' 0
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hκ)] with δ hδ
    refine ⟨κ, hδ, 2 * C, max R N, fun w hw hN => ?_⟩
    have h1 := hC w hw (le_of_max_le_right hN)
    rw [norm_iteratedFDerivWithin_zero] at h1
    refine (hR w hw (le_of_max_le_left hN)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 zero_le_two
  filter_upwards [eventually_all.2 he] with δ hδ δ' hδ'
  refine ScaledHalfPlane.exists_section hX.1 hvs' (fun s hs => hvF s fun i hi =>
    hs ((hX.2 s).2 ⟨i, hi⟩)) (hX.memLp_endWeight (ScaledHalfPlane.continuousOn_jet hX.1 hvs')
      fun e => ?_)
  cases e with
  | some i => exact hδ i
  | none =>
    obtain ⟨R, hR⟩ := hX.exists_norm_jet_le hvs' none
    obtain ⟨R', hR'⟩ := exists_contDiffOn_top hvs
    obtain ⟨N, hN⟩ := (hvt.prodMk_fderivWithin (hR'.sub contDiffOn_const)).exists_norm_lt one_pos
    refine ⟨0, by rw [Option.elim_none]; linarith, 2 * (1 + ‖a • P.radial‖), max R N,
      fun w hw hw' => (hR w hw (le_of_max_le_left hw')).trans ?_⟩
    rw [neg_zero, zero_mul, Real.exp_zero, mul_one, endPoint_none]
    have h1 := hN w hw (le_of_max_le_right hw')
    rw [fderivWithin_sub_const] at h1
    have h2 := norm_add_le (v (Complex.exp w) - a • P.radial,
      fderivWithin ℝ (fun w => v (Complex.exp w)) endStrip w) (a • P.radial, 0)
    rw [Prod.mk_add_mk, sub_add_cancel, add_zero, Prod.norm_mk (a • P.radial), norm_zero,
      max_eq_left (norm_nonneg _)] at h2
    linarith

end DiscProblem.IsMarkedBy

end KnotContact

end
