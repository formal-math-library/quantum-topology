/-
The Picard set has finite hyperbolic volume.
-/
import Canon.Lemmas.Hyperbolic.PicardAction
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Finite volume of the Picard set

The Picard set `|Re z| ≤ 1/2`, `|Im z| ≤ 1/2`, `|z|² + t² ≥ 1` of the upper half-space is closed and
has finite hyperbolic volume: it lies in the product of a square with the half-line `t ≥ 1/2`, on
which `1 / t³` is integrable.
-/

open MeasureTheory Complex Set

namespace Hyperbolic.Picard

open UpperHalfSpace

/-- The product of the square `|Re z| ≤ 1/2`, `|Im z| ≤ 1/2` with the half-line `t ≥ 1/2` has
finite measure for the density `1 / t³`. -/
theorem cusp_box_measure_lt_top :
    ((volume : Measure (ℂ × ℝ)).withDensity fun q => ENNReal.ofReal (1 / q.2 ^ 3))
      {q : ℂ × ℝ | |q.1.re| ≤ 1 / 2 ∧ |q.1.im| ≤ 1 / 2 ∧ 1 / 2 ≤ q.2} < ⊤ := by
  set A : Set ℂ := {z | |z.re| ≤ 1 / 2 ∧ |z.im| ≤ 1 / 2} with hA
  set C : Set ℝ := Ici (1 / 2) with hC
  have hset : {q : ℂ × ℝ | |q.1.re| ≤ 1 / 2 ∧ |q.1.im| ≤ 1 / 2 ∧ 1 / 2 ≤ q.2} = A ×ˢ C := by
    ext q
    simp [hA, hC, and_assoc]
  have hAm : MeasurableSet A := by
    refine (IsClosed.inter ?_ ?_).measurableSet
    · exact isClosed_le (continuous_abs.comp continuous_re) continuous_const
    · exact isClosed_le (continuous_abs.comp continuous_im) continuous_const
  have hCm : MeasurableSet C := measurableSet_Ici
  have hAfin : volume A < ⊤ := by
    apply Bornology.IsBounded.measure_lt_top
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun z hz => ?_⟩
    rw [mem_closedBall_zero_iff, Complex.norm_def, Real.sqrt_le_one, normSq_apply]
    obtain ⟨h1, h2⟩ := hz
    rw [abs_le] at h1 h2
    nlinarith
  have hI : ∫⁻ t in C, ENNReal.ofReal (1 / t ^ 3) < ⊤ := by
    have h1 : IntegrableOn (fun t : ℝ => t ^ (-3 : ℝ)) (Ioi (1 / 2)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
    have h2 : IntegrableOn (fun t : ℝ => 1 / t ^ 3) (Ici (1 / 2)) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
      have ht0 : (0 : ℝ) < t := lt_trans (by norm_num) ht
      show t ^ (-3 : ℝ) = 1 / t ^ 3
      rw [Real.rpow_neg ht0.le, one_div]
      norm_cast
    exact h2.lintegral_lt_top
  rw [hset, withDensity_apply _ (hAm.prod hCm)]
  have hprod : (volume : Measure (ℂ × ℝ)).restrict (A ×ˢ C) =
      (volume.restrict A).prod (volume.restrict C) := by
    rw [Measure.prod_restrict]; rfl
  rw [hprod, lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact ENNReal.mul_lt_top hI hAfin

/-- The Picard set is closed in the upper half-space. -/
theorem isClosed_fundSet : IsClosed fundSet := by
  have h : fundSet = coords ⁻¹'
      {q : ℂ × ℝ | |q.1.re| ≤ 1 / 2 ∧ |q.1.im| ≤ 1 / 2 ∧ 1 ≤ normSq q.1 + q.2 ^ 2} := rfl
  rw [h]
  refine IsClosed.preimage continuous_coords ?_
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_le (continuous_abs.comp (continuous_re.comp continuous_fst)) continuous_const
  · exact isClosed_le (continuous_abs.comp (continuous_im.comp continuous_fst)) continuous_const
  · exact isClosed_le continuous_const
      ((continuous_normSq.comp continuous_fst).add (continuous_snd.pow 2))

/-- The Picard set has finite hyperbolic volume. -/
theorem volume_fundSet_lt_top : volume fundSet < ⊤ := by
  rw [volume_eq_withDensity]
  refine lt_of_le_of_lt (measure_mono ?_) cusp_box_measure_lt_top
  rintro _ ⟨p, ⟨h1, h2, h3⟩, rfl⟩
  refine ⟨h1, h2, ?_⟩
  show 1 / 2 ≤ p.t
  have ht := p.t_pos
  rw [abs_le] at h1 h2
  rw [normSq_apply] at h3
  nlinarith

/-- Each translate of the Picard set in `coverSet` is closed. -/
theorem isClosed_smul_fundSet (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    IsClosed ((fun p : UpperHalfSpace => g • p) '' fundSet) :=
  (moebius g).toHomeomorph.isClosed_image.mpr isClosed_fundSet

/-- The set `coverSet`, a finite union of translates of the Picard set, is measurable. -/
theorem measurableSet_coverSet : MeasurableSet coverSet := by
  have := Gamma_finite_quotient
  exact MeasurableSet.iUnion fun q => (isClosed_smul_fundSet _).measurableSet

/-- The set `coverSet`, a finite union of translates of the Picard set by elements of the Picard
group, has finite hyperbolic volume. -/
theorem volume_coverSet_lt_top : volume coverSet < ⊤ := by
  have := Gamma_finite_quotient
  have := Fintype.ofFinite (Matrix.SpecialLinearGroup (Fin 2) GaussianInt ⧸ Gamma)
  refine lt_of_le_of_lt (measure_iUnion_le _) ?_
  rw [tsum_fintype]
  refine ENNReal.sum_lt_top.mpr fun q _ => ?_
  have h := volume_image_isometryEquiv (moebius (toSL (Quotient.out q))) fundSet
  exact lt_of_le_of_lt h.le volume_fundSet_lt_top

end Hyperbolic.Picard
