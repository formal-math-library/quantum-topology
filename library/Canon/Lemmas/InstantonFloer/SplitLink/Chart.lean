/-
A map that carries a neighbourhood of the split link with its arc to the Hopf model.
-/
import Canon.Lemmas.InstantonFloer.HopfModel.Pullback
import Canon.Lemmas.InstantonFloer.SplitLink.Basic

/-!
# From the split link to the Hopf link

The smooth map `SingularInstanton.splitChart : ℍ → ℂ × ℂ` has, near the split link with its arc,
first coordinate zero exactly on the circle `x₀ = -3/5`, second coordinate zero exactly on the
circle `x₀ = 3/5`, and both coordinates positive reals exactly on the arc.  Away from them it
has further zeros, on the closed set `SingularInstanton.splitBad`.
-/

open scoped Quaternion ContDiff
open Metric

noncomputable section

namespace SingularInstanton

/-- The imaginary part of the first coordinate of the chart. -/
def chartImOne (x : ℍ[ℝ]) : ℝ := (3 / 5 - x.re) * x.imK + (3 / 5 + x.re) * x.imJ

/-- The imaginary part of the second coordinate of the chart. -/
def chartImTwo (x : ℍ[ℝ]) : ℝ := -((3 / 5 + x.re) * x.imK) + (3 / 5 - x.re) * x.imJ

/-- The chart around the split link with its arc. -/
def splitChart (x : ℍ[ℝ]) : ℂ × ℂ :=
  (((3 / 5 + x.re) * (3 / 5 - x.re + x.imI)) • (1 : ℂ) + chartImOne x • Complex.I,
    ((3 / 5 - x.re) * (3 / 5 + x.re + x.imI)) • (1 : ℂ) + chartImTwo x • Complex.I)

/-- The chart in coordinates. -/
theorem splitChart_coords (x : ℍ[ℝ]) :
    ((splitChart x).1.re = (3 / 5 + x.re) * (3 / 5 - x.re + x.imI) ∧
      (splitChart x).1.im = chartImOne x) ∧
    (splitChart x).2.re = (3 / 5 - x.re) * (3 / 5 + x.re + x.imI) ∧
      (splitChart x).2.im = chartImTwo x := by
  simp [splitChart]

/-- The four coordinates are smooth functions. -/
theorem contDiff_coords : ContDiff ℝ ∞ (fun x : ℍ[ℝ] => x.re) ∧
    ContDiff ℝ ∞ (fun x : ℍ[ℝ] => x.imI) ∧ ContDiff ℝ ∞ (fun x : ℍ[ℝ] => x.imJ) ∧
    ContDiff ℝ ∞ fun x : ℍ[ℝ] => x.imK := by
  have h : ∀ q : ℍ[ℝ], ContDiff ℝ ∞ fun x : ℍ[ℝ] => inner ℝ q x := fun q =>
    (innerSL ℝ q).contDiff
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [inner_eq_components] using h 1
  · simpa [inner_eq_components, imUnit_coords, re_imUnit] using h (imUnit 0)
  · simpa [inner_eq_components, imUnit_coords, re_imUnit] using h (imUnit 1)
  · simpa [inner_eq_components, imUnit_coords, re_imUnit] using h (imUnit 2)

/-- The chart is smooth. -/
theorem contDiff_splitChart : ContDiff ℝ ∞ splitChart := by
  obtain ⟨h0, h1, h2, h3⟩ := contDiff_coords
  unfold splitChart chartImOne chartImTwo
  fun_prop

/-- The set of the further zeros of the chart on the sphere. -/
def splitBad : Set ℍ[ℝ] :=
  {x | ‖x‖ = 1 ∧ (x.imI = x.re - 3 / 5 ∧ chartImOne x = 0 ∨
    x.imI = -x.re - 3 / 5 ∧ chartImTwo x = 0)}

/-- The further zeros form a closed set. -/
theorem isClosed_splitBad : IsClosed splitBad := by
  obtain ⟨h0, h1, h2, h3⟩ := contDiff_coords
  have hI : Continuous chartImOne := by unfold chartImOne; fun_prop
  have hJ : Continuous chartImTwo := by unfold chartImTwo; fun_prop
  exact (isClosed_eq continuous_norm continuous_const).and
    (((isClosed_eq h1.continuous (h0.continuous.sub continuous_const)).and
      (isClosed_eq hI continuous_const)).union
      ((isClosed_eq h1.continuous (h0.continuous.neg.sub continuous_const)).and
        (isClosed_eq hJ continuous_const)))

/-- The further zeros miss the link and the arc. -/
theorem disjoint_splitBad : Disjoint splitArcLink.singularSet splitBad := by
  rw [Set.disjoint_left]
  rintro x hsing ⟨hx, hbad⟩
  have hn : x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hx, mul_one]
  have h : ¬ (¬(x.re ^ 2 = 9 / 25 ∧ x.imK = 0) ∧
      ¬(x.imJ = 0 ∧ x.imK = 0 ∧ |x.re| ≤ 3 / 5 ∧ 0 ≤ x.imI)) :=
    fun h => (mem_complement_splitArcLink_iff.2 ⟨hx, h.1, h.2⟩).2 hsing
  rcases not_and_or.1 h with h | h <;> replace h := not_not.1 h
  · obtain ⟨h0, hK⟩ := h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h0.trans (by norm_num : (9 / 25 : ℝ) = (3 / 5) ^ 2))
      with e | e <;> rcases hbad with ⟨hI, hz⟩ | ⟨hI, hz⟩ <;>
      simp only [chartImOne, chartImTwo, hK, e] at hz hI <;>
      simp only [hK, e, hI] at hn <;> nlinarith
  · obtain ⟨hJ, hK, h0, hI0⟩ := h
    rw [abs_le] at h0
    rcases hbad with ⟨hI, -⟩ | ⟨hI, -⟩ <;> rw [hJ, hK, hI] at hn <;> nlinarith

/-- Off the link, the arc and the further zeros the chart takes values in the domain of the
potential. -/
theorem splitChart_mem_twoCone {x : ℍ[ℝ]} (hx : x ∈ splitArcLink.complement)
    (hbad : x ∉ splitBad) : splitChart x ∈ twoCone := by
  obtain ⟨hx1, hlink, harc⟩ := mem_complement_splitArcLink_iff.1 hx
  have hn : x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hx1, mul_one]
  obtain ⟨⟨r1, i1⟩, r2, i2⟩ := splitChart_coords x
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have hr : (3 / 5 + x.re) * (3 / 5 - x.re + x.imI) = 0 := by rw [← r1, h]; rfl
    have hi : chartImOne x = 0 := by rw [← i1, h]; rfl
    rcases mul_eq_zero.1 hr with e | e
    · simp only [chartImOne, e, zero_mul, add_zero] at hi
      exact hlink ⟨by nlinarith, (mul_eq_zero.1 hi).resolve_left (by linarith)⟩
    · exact hbad ⟨hx1, Or.inl ⟨by linarith, hi⟩⟩
  · have hr : (3 / 5 - x.re) * (3 / 5 + x.re + x.imI) = 0 := by rw [← r2, h]; rfl
    have hi : chartImTwo x = 0 := by rw [← i2, h]; rfl
    rcases mul_eq_zero.1 hr with e | e
    · simp only [chartImTwo, e, zero_mul, add_zero, neg_eq_zero] at hi
      exact hlink ⟨by nlinarith, (mul_eq_zero.1 hi).resolve_left (by linarith)⟩
    · exact hbad ⟨hx1, Or.inr ⟨by linarith, hi⟩⟩
  · by_contra h
    simp only [not_or, not_not, not_lt, r1, i1, r2, i2] at h
    obtain ⟨h1, hr1, h2, hr2⟩ := h
    simp only [chartImOne, chartImTwo] at h1 h2
    have hd : 0 < (3 / 5 - x.re) ^ 2 + (3 / 5 + x.re) ^ 2 := by nlinarith
    have hK : x.imK = 0 := by
      refine (mul_eq_zero.1 (?_ : ((3 / 5 - x.re) ^ 2 + (3 / 5 + x.re) ^ 2) * x.imK = 0)).resolve_left
        hd.ne'
      linear_combination (3 / 5 - x.re) * h1 - (3 / 5 + x.re) * h2
    have hJ : x.imJ = 0 := by
      refine (mul_eq_zero.1 (?_ : ((3 / 5 - x.re) ^ 2 + (3 / 5 + x.re) ^ 2) * x.imJ = 0)).resolve_left
        hd.ne'
      linear_combination (3 / 5 + x.re) * h1 + (3 / 5 - x.re) * h2
    rw [hJ, hK] at hn
    have hnl : x.re ^ 2 ≠ 9 / 25 := fun e => hlink ⟨e, hK⟩
    have hI : -1 ≤ x.imI ∧ x.imI ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    rcases lt_or_gt_of_ne hnl with hlt | hgt
    · have ha : -(3 / 5) < x.re ∧ x.re < 3 / 5 := ⟨by nlinarith, by nlinarith⟩
      have h5 : 0 ≤ 3 / 5 - x.re + x.imI := nonneg_of_mul_nonneg_right hr1 (by linarith)
      have h6 : 0 ≤ 3 / 5 + x.re + x.imI := nonneg_of_mul_nonneg_right hr2 (by linarith)
      refine harc ⟨hJ, hK, abs_le.2 ⟨ha.1.le, ha.2.le⟩, ?_⟩
      by_contra hneg
      nlinarith [not_le.1 hneg]
    · rcases le_total 0 x.re with h0 | h0
      · have h5 : 3 / 5 + x.re + x.imI ≤ 0 := by
          by_contra hc
          nlinarith [not_le.1 hc]
        nlinarith
      · have h5 : 3 / 5 - x.re + x.imI ≤ 0 := by
          by_contra hc
          nlinarith [not_le.1 hc]
        nlinarith

/-- The chart does not vanish at a point of the link or the arc. -/
theorem ofCoordPair_splitChart_ne_zero {x : ℍ[ℝ]} (hx : x ∈ splitArcLink.singularSet) :
    ofCoordPair (splitChart x) ≠ 0 := by
  intro h
  have h' : splitChart x = 0 := by rw [← coordPair_ofCoordPair (splitChart x), h, map_zero]
  obtain ⟨⟨r1, i1⟩, r2, i2⟩ := splitChart_coords x
  rw [h'] at r1 r2 i1 i2
  simp only [chartImOne, chartImTwo] at i1 i2
  simp at r1 r2 i1 i2
  rcases hx with ⟨i, t, rfl⟩ | ⟨s, hs, rfl⟩
  · have hre : (toQuaternion (splitArcLink.link i t)).re = splitHeight i := rfl
    have hI : (toQuaternion (splitArcLink.link i t)).imI = 4 / 5 * Real.cos t := rfl
    have hJ : (toQuaternion (splitArcLink.link i t)).imJ = 4 / 5 * Real.sin t := rfl
    have hK : (toQuaternion (splitArcLink.link i t)).imK = 0 := rfl
    rw [hre, hI] at r1 r2
    rw [hre, hJ, hK] at i1 i2
    fin_cases i <;> norm_num [splitHeight] at r1 r2 i1 i2 <;>
      nlinarith [Real.sin_sq_add_cos_sq t]
  · obtain ⟨-, -, h0, hI0, hn⟩ := mem_splitArc_iff.1 ⟨s, hs, rfl⟩
    rw [abs_le] at h0
    have hre : (toQuaternion (splitArcLink.arcCoe s)).re = splitArc s 0 := rfl
    have hI : (toQuaternion (splitArcLink.arcCoe s)).imI = splitArc s 1 := rfl
    rw [hre, hI] at r1 r2
    rcases r1 with e | e <;> rcases r2 with e' | e' <;> nlinarith

end SingularInstanton
