/-
Small changes of the structure and of the map.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.LinearEdge
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.LinearData
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.NearCurve
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Estimate
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.NearInvertible
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.NearOperators

/-!
# Small changes of the structure

A map of the half plane whose linearised equation is invertible keeps this property under small
changes of the almost complex structure and of the map.

## Main results

* `KnotContact.Gluing.exists_eventually_isInvertible`,
  `KnotContact.Gluing.exists_eventually_isInvertible_of_scaled`: the linearised equation stays
  invertible.
-/

open MeasureTheory Set Filter Topology Bornology
open scoped ContDiff ENNReal

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target IsFamily IsLagrangianCone TendstoTarget relDist)
open ScaledHalfPlane (IsMarking IsWeight area scale)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {U : Type} [Fintype U]
  {T : ℕ → Target} {T₀ : Target} {X : Finset ℂ} {Z : Finset ℝ} {u₀ : ℂ → Phase} {u : ℕ → ℂ → Phase}
  {m : Motion U} {k : ℕ} {C M : ℝ}

/-- The parts of motions are in `L⁴`. -/
theorem Motion.IsMotion.memLp_part (hm : m.IsMotion Z) (hXZ : ∀ a : ℝ, (a : ℂ) ∈ X → a ∈ Z)
    {w : ℂ → ℝ} (hX : IsMarking X) (hw : IsWeight X C w) (q : U → ℝ) :
    MemLp (fun z => m.part z q) 4 (area X w) := by
  obtain ⟨K, hK, hKZ, h0⟩ := hm.support
  have hc : Continuous fun z => m.part z q := hm.continuous_part.clm_apply continuous_const
  have h1 : ContinuousOn (fun z => (w z * (√(scale X z))⁻¹) • m.part z q) upperHalf := by
    intro z hz
    by_cases hzX : z ∈ X
    · have h2 : (z.re : ℂ) = z := Complex.ext rfl (le_antisymm hz (hX.2 z hzX))
      have h3 : z ∉ K := h2 ▸ hKZ _ (hXZ _ (h2.symm ▸ hzX))
      refine (continuousWithinAt_const (b := 0)).congr_of_eventuallyEq ?_ (by simp [h0 z h3])
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds h3)] with y hy
      simp [h0 y hy]
    · refine ContinuousWithinAt.mono_of_mem_nhdsWithin (t := upperHalf \ X) ?_
        (ScaledHalfPlane.nhdsWithin_sdiff hzX ▸ self_mem_nhdsWithin)
      have h2 : √(scale X z) ≠ 0 :=
        (Real.sqrt_pos.2 (ScaledHalfPlane.scale_pos hX.1 hzX)).ne'
      exact ((hw.contDiffOn.continuousOn z ⟨hz, hzX⟩).mul
        ((ScaledHalfPlane.continuousOn_scale hX z ⟨hz, hzX⟩).sqrt.inv₀ h2)).smul
          hc.continuousWithinAt
  refine ⟨(ScaledHalfPlane.aestronglyMeasurable_of_continuousOn (X := X) hc.continuousOn).mono_ac
    (ScaledHalfPlane.area_absolutelyContinuous X w), ?_⟩
  rw [ScaledHalfPlane.eLpNorm_area hX hw]
  exact (ScaledHalfPlane.memLp_of_support h1 hK fun z _ hz => by simp [h0 z hz]).2

/-- The bounds of a map near a bounded one, up to the scalings of the covectors. -/
theorem _root_.KnotContact.IsBoundedMap.of_jetDist_le (hu₀ : IsBoundedMap L X C u₀)
    {u : ℂ → Phase} (hu : ContDiffOn ℝ ∞ u (upperHalf \ X)) (huL : ∀ s : ℝ, (s : ℂ) ∉ X → u s ∈ L)
    (h : ∀ z ∈ upperHalf \ X, ∃ s : ℝ, 0 < s ∧
      jetDist (scale X z) (fun y => scaleFibre s (u₀ y)) u z ≤ 1 / 4) {C' : ℝ}
    (hC : 2 * C + 1 ≤ C') : IsBoundedMap L X C' u := by
  have hr (z) : 0 ≤ scale X z := inv_nonneg.2 (Real.sqrt_nonneg _)
  refine ⟨hu, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, huL⟩ <;>
    obtain ⟨s, hs, h⟩ := h z hz <;>
    set v : ℂ → Phase := fun y => scaleFibre s (u₀ y) <;>
    have hv : (v z).2 ≠ 0 := smul_ne_zero hs.ne' (hu₀.fibre_ne_zero z hz) <;>
    have hrel : relDist (u z) (v z) ≤ 1 / 4 :=
      (le_add_of_nonneg_right (mul_nonneg (hr z) (by positivity))).trans h
  · exact snd_ne_zero_of_relDist_le hv hrel
  · have h1 : ‖(u z).1 - (u₀ z).1‖ ≤ 1 / 4 := (le_add_of_nonneg_right (by positivity)).trans hrel
    have h2 := norm_sub_norm_le (u z).1 (u₀ z).1
    have h3 := hu₀.norm_le z hz
    linarith [norm_nonneg (u₀ z).1]
  · have hp : 0 < ‖(v z).2‖ := norm_pos_iff.2 hv
    have h1 : ‖(v z).2‖⁻¹ * ‖(u z).2 - (v z).2‖ ≤ 1 / 4 :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans hrel
    rw [inv_mul_le_iff₀ hp] at h1
    have h2 := norm_sub_norm_le (v z).2 (u z).2
    rw [norm_sub_rev] at h2
    have h3 : ‖(u z).2‖⁻¹ ≤ 2 * ‖(v z).2‖⁻¹ := by
      rw [← inv_inv (2 : ℝ), ← mul_inv]
      exact inv_anti₀ (by positivity) (by linarith)
    have h4 (P : Phase →L[ℝ] Space) : ‖P.comp (fderivWithin ℝ u upperHalf z)‖ ≤
        ‖P.comp (fderivWithin ℝ v upperHalf z)‖ +
          ‖P.comp (fderivWithin ℝ u upperHalf z - fderivWithin ℝ v upperHalf z)‖ := by
      refine le_trans (le_of_eq ?_) (norm_add_le _ _)
      rw [← ContinuousLinearMap.comp_add, add_sub_cancel]
    have h5 := mul_le_mul h3 (h4 (.snd ℝ Space Space)) (norm_nonneg _) (by positivity)
    have h6 := h4 (.fst ℝ Space Space)
    have h7 := (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (by positivity))).trans h
    have h8 := hu₀.gradient_le z hz
    rw [← Compactness.gradientSize_scale uniqueDiffOn_upperHalf hs hz.1] at h8
    unfold Compactness.gradientSize at h8 ⊢
    refine (mul_le_mul_of_nonneg_left (add_le_add h6 h5) (hr z)).trans ?_
    linarith [mul_nonneg (hr z) (norm_nonneg ((ContinuousLinearMap.fst ℝ Space Space).comp
      (fderivWithin ℝ v upperHalf z))), mul_nonneg (hr z) (norm_nonneg ((ContinuousLinearMap.fst ℝ
        Space Space).comp (fderivWithin ℝ u upperHalf z - fderivWithin ℝ v upperHalf z)))]

/-- Maps that tend to `u₀` do so up to the scalings of the covectors. -/
theorem eventually_exists_jetDist_le
    (h : ∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ upperHalf \ X, jetDist (scale X z) u₀ (u n) z ≤ η) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ n in atTop, ∀ z ∈ upperHalf \ X, ∃ s : ℝ, 0 < s ∧
      jetDist (scale X z) (fun y => scaleFibre s (u₀ y)) (u n) z ≤ η :=
  (h η hη).mono fun n hn z hz => ⟨1, one_pos, by simpa [scaleFibre] using hn z hz⟩

variable [DecidableEq U]

/-- **Framed maps stay framed.**  Let the targets `T n` tend to `T₀` at all scales, and the maps
`u n` to `u₀` up to the scalings of the covectors, at all points and with their derivatives.  If the
linearised equation at `u₀` with its border is invertible, so are those at `u n` for large `n`, with
one bound. -/
theorem exists_eventually_isInvertible_of_scaled {Q : Type} [Fintype Q] {w : ℂ → ℝ}
    {f : Q → ℂ →₀ (Vec →L[ℝ] ℝ)} (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L) (hN : IsRetraction L N)
    (hT : ∀ n, T n ∈ 𝒯) (hT₀ : T₀ ∈ 𝒯)
    (hlim : ∀ s : ℕ → ℝ, (∀ n, 0 < s n) → TendstoTarget (fun n => (T n).scale (s n)) T₀)
    (hm : m.IsMotion Z) (hXZ : ∀ a : ℝ, (a : ℂ) ∈ X → a ∈ Z) (hu₀ : IsBoundedMap L X C u₀)
    (hadm : (linearised N T₀.acs X w u₀ m f).IsAdmissible k C)
    (hinv : (linearised N T₀.acs X w u₀ m f).IsInvertible M)
    (hu : ∀ n, ContDiffOn ℝ ∞ (u n) (upperHalf \ X))
    (huL : ∀ n, ∀ s : ℝ, (s : ℂ) ∉ X → u n s ∈ L)
    (hlim' : ∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ upperHalf \ X, ∃ s : ℝ, 0 < s ∧
      jetDist (scale X z) (fun y => scaleFibre s (u₀ y)) (u n) z ≤ η) :
    ∃ C' M' : ℝ, ∀ᶠ n in atTop, IsBoundedMap L X C' (u n) ∧
      (linearised N (T n).acs X w (u n) m f).IsAdmissible k C' ∧
      (linearised N (T n).acs X w (u n) m f).IsInvertible M' := by
  have hX : IsMarking X := hadm.isMarking
  have hw : IsWeight X C w := hadm.isWeight
  have hr (z) : 0 ≤ scale X z := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hC : 0 ≤ C := (norm_nonneg _).trans (hu₀.norm_le Complex.I
    ⟨by simp [upperHalf], fun h => by simpa using (hX.2 _ h).trans_lt one_pos⟩)
  obtain ⟨η, M', hη, hM'⟩ := ScaledHalfPlane.BorderedOperator.exists_isInvertible_of_isNear
    (U := U) (Q := Q) 3 k (C + 1) 1 M
  let S : ℝ := ∑ j, (eLpNorm (fun z => m.part z (Pi.single j 1)) 4 (area X w)).toReal
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  obtain ⟨ε, hε, hε1, hεη, hεS⟩ : ∃ ε > 0, ε ≤ 1 / 2 ∧ ε ≤ η ∧ 2 * ε * S ≤ min η 1 := by
    refine ⟨min (min (1 / 2) η) (min η 1 / (2 * S + 1)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    rw [mul_comm 2, mul_assoc]
    refine (mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)).trans_eq
      (div_mul_cancel₀ (b := 2 * S + 1) _ (by positivity))
  refine ⟨max (2 * C + 1) (C + 1), M', ?_⟩
  filter_upwards [hN.eventually_dataDist_le h𝒯 hT hT₀ hlim hu₀ hlim' hε,
    hlim' (1 / 4) (by norm_num)] with n hn hn'
  have hb := hu₀.of_jetDist_le (hu n) (huL n) hn' (le_max_left _ (C + 1))
  obtain ⟨G, hG, hGL, hG'⟩ := hN.exists_field_of_dataDist_le h𝒯 hL hT₀ (hT n) hu₀.contDiffOn (hu n)
    hu₀.fibre_ne_zero hb.fibre_ne_zero hu₀.boundary (huL n) (hε1.trans_lt (by norm_num)) hn
  set P := linearised N T₀.acs X w u₀ m f with hP
  set R := linearised N (T n).acs X w (u n) m f with hR
  have hv (j : U) : eLpNorm (fun z => scale X z • (R.vector j z - P.vector j z)) 4 (area X w) ≤
      ENNReal.ofReal (min η 1) := by
    have h1 : ∀ᵐ z ∂area X w, ‖scale X z • (R.vector j z - P.vector j z)‖ ≤
        2 * ε * ‖m.part z (Pi.single j 1)‖ := by
      filter_upwards [ScaledHalfPlane.ae_mem_area X w] with z hz
      have h2 := (le_dataDist (linearData N T₀.acs (phaseJet X u₀ z))
        (linearData N (T n).acs (phaseJet X (u n) z))).2.2.2.trans (hn z hz)
      set p := m.part z (Pi.single j 1)
      have h3 : scale X z • (R.vector j z - P.vector j z) = (Complex.I * p.1 - p.2) •
          ((linearData N (T n).acs (phaseJet X (u n) z)).2.2.2 -
            (linearData N T₀.acs (phaseJet X u₀ z)).2.2.2) := by
        simp only [linearData, phaseJet, map_smul]
        rw [← smul_sub, smul_comm]
        exact congrArg _ (smul_sub _ _ _).symm
      have h4 : ‖Complex.I * p.1 - p.2‖ ≤ 2 * ‖p‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, one_mul]
        linarith [norm_fst_le p, norm_snd_le p]
      rw [h3, norm_smul]
      refine (mul_le_mul h4 h2 (norm_nonneg _) (by positivity)).trans_eq ?_
      ring
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul h1 4).trans ?_
    rw [← ENNReal.ofReal_toReal (hm.memLp_part hXZ hX hw (Pi.single j 1)).2.ne,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (hεS.trans' (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    exact Finset.single_le_sum (f := fun j => (eLpNorm (fun z => m.part z (Pi.single j 1)) 4
      (area X w)).toReal) (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)
  have hi (z) (hz : z ∈ upperHalf \ X) : (complexFrame (T n).acs (u n z)).IsInvertible :=
    isInvertible_complexFrame h𝒯 (hT n) (hb.fibre_ne_zero z hz)
  have hvc (j : U) : ContinuousOn (R.vector j) (upperHalf \ X) := by
    have h1 : Continuous fun z => m.part z (Pi.single j 1) :=
      hm.continuous_part.clm_apply continuous_const
    exact ((continuous_const.mul h1.fst).sub h1.snd).continuousOn.smul
      ((contDiffOn_inverse_frame (h𝒯.contDiffOn_acs _ (hT n)) (hu n) hb.fibre_ne_zero
        hi).continuousOn.clm_apply ((ScaledHalfPlane.continuousOn_fderivWithin (hu n)).clm_apply
          continuousOn_const))
  have hRa : R.IsAdmissible k (C + 1) := {
    isMarking := hX
    card_le := hadm.card_le
    isWeight := (hadm.mono le_rfl (by linarith)).isWeight
    continuousOn_term := (contDiffOn_linearTerm hN.contDiffOn (h𝒯.contDiffOn_acs _ (hT n)) (hu n)
      hb.fibre_ne_zero hi).continuousOn
    norm_term_le z hz := by
      have h1 : scale X z * ‖R.term z - P.term z‖ ≤ ε := (hG' z hz).2.2
      have h2 : scale X z * ‖P.term z‖ ≤ C := hadm.norm_term_le z hz
      have h3 := mul_le_mul_of_nonneg_left (norm_sub_norm_le (R.term z) (P.term z)) (hr z)
      rw [mul_sub] at h3
      exact (by linarith : scale X z * ‖R.term z‖ ≤ C + 1)
    continuousOn_vector := hvc
    eLpNorm_vector_le j := by
      have hms {v : ℂ → Vec} (hv : ContinuousOn v (upperHalf \ X)) :
          AEStronglyMeasurable (fun z => scale X z • v z) (area X w) :=
        (ScaledHalfPlane.aestronglyMeasurable_of_continuousOn
          ((ScaledHalfPlane.continuousOn_scale hX).smul hv)).mono_ac
            (ScaledHalfPlane.area_absolutelyContinuous X w)
      have h1 := (eLpNorm_add_le (hms (hadm.continuousOn_vector j))
        (hms ((hvc j).sub (hadm.continuousOn_vector j))) (p := 4) (by norm_num)).trans
          (add_le_add (hadm.eLpNorm_vector_le j) (hv j))
      rw [← ENNReal.ofReal_add hC (by positivity)] at h1
      refine (h1.trans (ENNReal.ofReal_le_ofReal
        (add_le_add_right (min_le_right _ _) C))).trans_eq' ?_
      congr 1
      funext z
      simp [smul_sub, R, linearised]
    form_mem := hadm.form_mem
    sum_form_le := (hadm.mono le_rfl (by linarith)).sum_form_le }
  refine ⟨hb, hRa.mono le_rfl (le_max_right _ _), hM' P R (hadm.mono le_rfl (by linarith)) hRa hinv
    ⟨fun z _ => by simp [P, R, linearised], G, ?_, fun s hs => hGL s hs.2, fun z hz => ?_⟩
    (fun j => (hv j).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) rfl⟩
  · rwa [univ_inter]
  · rw [univ_inter] at hz
    obtain ⟨h1, h2, h3⟩ := hG' z hz
    exact ⟨h1.trans hεη, h2.trans hεη, h3.trans hεη⟩

/-- **Framed maps stay framed**, if the maps `u n` tend to `u₀` itself. -/
theorem exists_eventually_isInvertible {Q : Type} [Fintype Q] {w : ℂ → ℝ}
    {f : Q → ℂ →₀ (Vec →L[ℝ] ℝ)} (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L) (hN : IsRetraction L N)
    (hT : ∀ n, T n ∈ 𝒯) (hT₀ : T₀ ∈ 𝒯)
    (hlim : ∀ s : ℕ → ℝ, (∀ n, 0 < s n) → TendstoTarget (fun n => (T n).scale (s n)) T₀)
    (hm : m.IsMotion Z) (hXZ : ∀ a : ℝ, (a : ℂ) ∈ X → a ∈ Z) (hu₀ : IsBoundedMap L X C u₀)
    (hadm : (linearised N T₀.acs X w u₀ m f).IsAdmissible k C)
    (hinv : (linearised N T₀.acs X w u₀ m f).IsInvertible M)
    (hu : ∀ n, ContDiffOn ℝ ∞ (u n) (upperHalf \ X))
    (huL : ∀ n, ∀ s : ℝ, (s : ℂ) ∉ X → u n s ∈ L)
    (hlim' : ∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ upperHalf \ X, jetDist (scale X z) u₀ (u n) z ≤ η) :
    ∃ C' M' : ℝ, ∀ᶠ n in atTop, IsBoundedMap L X C' (u n) ∧
      (linearised N (T n).acs X w (u n) m f).IsAdmissible k C' ∧
      (linearised N (T n).acs X w (u n) m f).IsInvertible M' :=
  exists_eventually_isInvertible_of_scaled h𝒯 hL hN hT hT₀ hlim hm hXZ hu₀ hadm hinv hu huL
    fun _ => eventually_exists_jetDist_le hlim'

end KnotContact.Gluing

end
