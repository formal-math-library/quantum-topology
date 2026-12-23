/-
The linearised equation near a map is bounded at the scale.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Coefficients

/-!
# Bounds for the linearised equation

The term of order zero of the equation linearised at a map is continuous off the marked points, and
at the scale it is bounded by a constant that depends on the size of the map in the cylindrical
metric only.  So the linearised equation is a bounded operator on weighted sections.

## Main result

* `KnotContact.IsRetraction.exists_norm_linearTerm_le`
-/

open Set Metric Topology Filter
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness (Target IsFamily)
open ScaledHalfPlane (IsMarking scale scale_pos)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {J : Phase → Phase →L[ℝ] Phase}
  {X : Finset ℂ} {u : ℂ → Phase} {C : ℝ} {z : ℂ}

/-- Short vectors in the complex frames of a family stay off the zero covectors. -/
theorem exists_fibre_ne_zero (h𝒯 : IsFamily 𝒯) (R : ℝ) : ∃ ρ > 0, ∀ T ∈ 𝒯, ∀ x : Phase,
    x.2 ≠ 0 → ‖x.1‖ ≤ R → ∀ v : Vec, ‖v‖ ≤ ρ → (x + complexFrame T.acs x v).2 ≠ 0 := by
  obtain ⟨C, hC, h⟩ := exists_complexFrame_bound h𝒯 R
  refine ⟨(2 * C)⁻¹, by positivity, fun T hT x hx hxR v hv h0 => ?_⟩
  have h1 := ((h T hT x hx hxR).2 v).2
  have h2 : (complexFrame T.acs x v).2 = -x.2 := (neg_eq_of_add_eq_zero_right h0).symm
  rw [h2, norm_neg, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)] at h1
  have h3 : C * ‖v‖ ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left hv hC.le).trans_eq ?_
    field_simp
  linarith [norm_nonneg (complexFrame T.acs x v).1]

private theorem exists_scaled_terms (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N) (R : ℝ) :
    ∃ ρ > 0, FloerAnalysis.HasUniformDerivBounds ⊤ (fun T : 𝒯 => bothTerms N T.1.acs)
      (unitDomain R ρ) ∧ ∀ T ∈ 𝒯, ∀ a : (Phase × Phase × Phase) × ℂ × Vec, a.1.1.2 ≠ 0 →
        ‖a.1.1.1‖ ≤ R → ‖a.2.2‖ ≤ ρ → ∀ c > 0,
          bothTerms N T.acs (scaleTerms c a) = bothTerms N (T.scale c).acs a := by
  obtain ⟨ρ, hρ, h⟩ := hN.exists_hasUniformDerivBounds h𝒯 R
  obtain ⟨ρ', hρ', h'⟩ := exists_fibre_ne_zero h𝒯 R
  refine ⟨min ρ ρ', lt_min hρ hρ', h.mono (fun a ha => ?_) (isOpen_unitDomain _ _).uniqueDiffOn
    (isOpen_unitDomain R ρ).uniqueDiffOn, fun T hT a ha haR hav c hc =>
      terms_scaleTerms hN (h𝒯.contDiffOn_acs T hT) hc ha
        (h' _ (h𝒯.scale_mem T hT c hc) a.1.1 ha haR a.2.2 (hav.trans (min_le_right _ _)))⟩
  exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1,
    ha.2.2.2.2.2.2.trans_le (min_le_left _ _)⟩

/-- The linearised term of order zero at the scale, as a derivative of the coefficients. -/
theorem smul_linearTerm_eq (hd : DifferentiableAt ℝ (fun b => bothTerms N J (pointData X u z, b))
    (Complex.I, 0)) : scale X z • linearTerm N J u z =
      (ContinuousLinearMap.snd ℝ (Vec →L[ℝ] Vec) Vec).comp
        ((fderiv ℝ (fun b => bothTerms N J (pointData X u z, b)) (Complex.I, 0)).comp
          (ContinuousLinearMap.inr ℝ ℂ Vec)) := by
  have h1 : HasFDerivAt (fun v : Vec => bothTerms N J (pointData X u z, Complex.I, v)) _ 0 :=
    hd.hasFDerivAt.comp (0 : Vec) (hasFDerivAt_prodMk_right (𝕜 := ℝ) Complex.I (0 : Vec))
  have h2 := hasFDerivAt_snd.comp (0 : Vec) h1
  have h3 : (Prod.snd ∘ fun v : Vec => bothTerms N J (pointData X u z, Complex.I, v)) =
      scale X z • lowTerm N J (u z) (fderivWithin ℝ u upperHalf z 1)
        (fderivWithin ℝ u upperHalf z Complex.I) Complex.I := by
    funext v
    simp only [Function.comp_apply, bothTerms, lowTerm, pointData, Pi.smul_apply, map_smul,
      smul_add, map_add]
  rw [h3] at h2
  rw [linearTerm, ← h2.fderiv, fderiv_const_smul_field]
  rfl

/-- **The linearised equation** along a bounded map has a term of order zero that is continuous and
bounded at the scale. -/
theorem IsRetraction.exists_norm_linearTerm_le (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N) (C : ℝ) :
    ∃ M : ℝ, ∀ T ∈ 𝒯, ∀ (X : Finset ℂ) (u : ℂ → Phase), IsMarking X → IsBoundedMap L X C u →
      ContinuousOn (linearTerm N T.acs u) (upperHalf \ X) ∧
        ∀ z ∈ upperHalf \ X, scale X z * ‖linearTerm N T.acs u z‖ ≤ M := by
  set R := max C 1 + 1
  have hR : C < R := (le_max_left _ _).trans_lt (lt_add_one _)
  obtain ⟨ρ, hρ, hd, hs⟩ := exists_scaled_terms h𝒯 hN R
  obtain ⟨M, hM, hb⟩ := exists_terms_bounds hd
  have hi : ((Complex.I, 0) : ℂ × Vec) ∈ ball (0 : ℂ) R ×ˢ ball (0 : Vec) ρ :=
    ⟨mem_ball_zero_iff.2 (Complex.norm_I.trans_lt ((le_max_right C 1).trans_lt (lt_add_one _))),
      mem_ball_self hρ⟩
  refine ⟨M, fun T hT X u hX hu => ?_⟩
  have hsm {z : ℂ} (hz : z ∈ upperHalf \ X) := contDiffAt_terms h𝒯 hd hs hT
    (hu.mem_pointDomain hz hR hi)
  have hfd {z : ℂ} (hz : z ∈ upperHalf \ X) : HasFDerivAt
      (fun b => bothTerms N T.acs (pointData X u z, b))
      ((fderiv ℝ (bothTerms N T.acs) (pointData X u z, Complex.I, 0)).comp
        (ContinuousLinearMap.inr ℝ (Phase × Phase × Phase) (ℂ × Vec))) (Complex.I, 0) :=
    ((hsm hz).differentiableAt (by simp)).hasFDerivAt.comp ((Complex.I, 0) : ℂ × Vec)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (pointData X u z) ((Complex.I, 0) : ℂ × Vec))
  refine ⟨?_, fun z hz => ?_⟩
  · have h1 : ContinuousOn (fun z => fderiv ℝ (bothTerms N T.acs) (pointData X u z, Complex.I, 0))
        (upperHalf \ X) := fun z hz =>
      ContinuousAt.comp_continuousWithinAt (g := fderiv ℝ (bothTerms N T.acs))
        (f := fun z => (pointData X u z, Complex.I, 0))
        ((hsm hz).fderiv_right (m := ∞) (by simp)).continuousAt
        ((hu.continuousOn_pointData hX z hz).prodMk continuousWithinAt_const)
    have h2 := ((ScaledHalfPlane.continuousOn_scale hX).inv₀ fun z hz =>
      (scale_pos hX.1 hz.2).ne').smul ((continuousOn_const
        (c := ContinuousLinearMap.snd ℝ (Vec →L[ℝ] Vec) Vec)).clm_comp ((h1.clm_comp
          (continuousOn_const (c := ContinuousLinearMap.inr ℝ (Phase × Phase × Phase)
            (ℂ × Vec)))).clm_comp (continuousOn_const (c := ContinuousLinearMap.inr ℝ ℂ Vec))))
    refine h2.congr fun z hz => ?_
    have h3 := smul_linearTerm_eq (hfd hz).differentiableAt
    rw [(hfd hz).fderiv] at h3
    exact (inv_smul_smul₀ (scale_pos hX.1 hz.2).ne' _).symm.trans
      (congrArg ((scale X z)⁻¹ • ·) h3)
  · obtain ⟨T', hT', x, hx, hyx⟩ := exists_unit_terms h𝒯 hs hT (y := pointData X u z)
      (hu.fibre_ne_zero z hz) fun b hb => hu.mem_pointDomain hz hR hb
    have h1 : (fun b => bothTerms N T.acs (pointData X u z, b)) =ᶠ[𝓝 (Complex.I, 0)]
        fun b => bothTerms N T'.acs (x, b) :=
      eventually_of_mem ((isOpen_ball.prod isOpen_ball).mem_nhds hi) hyx
    have h2 := (hb T' hT' x hx _ hi).2.2.1
    have h3 := congrArg norm (smul_linearTerm_eq (hfd hz).differentiableAt)
    rw [norm_smul, Real.norm_of_nonneg (scale_pos hX.1 hz.2).le, h1.fderiv_eq] at h3
    rw [h3]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (ContinuousLinearMap.norm_snd_le ..)).trans ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ..)).trans
          h2)))

end KnotContact

end
