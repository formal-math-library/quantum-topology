/-
The chamber of the right-angled reflection group has finite hyperbolic volume.
-/
import Canon.Lemmas.Hyperbolic.Borromean.Group
import Canon.Lemmas.Hyperbolic.CuspEnds

/-!
# Finite volume of the chamber

The chamber of `Canon/Lemmas/Hyperbolic/Borromean/Group.lean` is not compact: it reaches the
sphere at infinity at the three points `∞`, `1` and `i`.  Its hyperbolic volume is nevertheless
finite.  Above the height `1 / 2` the chamber lies over the unit square.  Below that height a
point `(z, t)` of the chamber is close to one of the two corners `w = 1` or `w = i` of the square,
with `|z - w| < t²`; the Möbius transformation `z ↦ -1 / (z - w)` moves `w` to infinity and
carries such a point to a point of height more than `1 / 4` over the unit disc.  So the chamber
is covered by three copies, under isometries, of the region over the disc `|z| ≤ 2` above the
height `1 / 4`, and this region has finite volume.

* `Hyperbolic.Borromean.cuspMatrix`: the matrix of `z ↦ -1 / (z - w)`.
* `Hyperbolic.Borromean.cuspBox`: the region over the disc `|z| ≤ 2` above the height `1 / 4`.
* `Hyperbolic.Borromean.volume_chamber_lt_top`: the chamber has finite volume.
-/

open MeasureTheory Complex Set Metric Matrix

noncomputable section

namespace Hyperbolic

namespace Borromean

open UpperHalfSpace

/-- An inequality between real numbers: if `a` and `b` lie in `[0, 1 / 2]`, the number `A` lies
in `(0, 1 / 4]`, and both `2 a` and `2 b` are at most `A + a² + b²`, then `a² + b² < A²`.  Here
`a` and `b` are the distances of a point of the unit square to two sides through a corner and
`A` is the square of the height of a point of the chamber above it. -/
theorem sq_add_sq_lt_sq_of_two_mul_le {a b A : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (hb0 : 0 ≤ b)
    (hb : b ≤ 1 / 2) (hA0 : 0 < A) (hA : A ≤ 1 / 4) (h1 : 2 * a ≤ A + (a ^ 2 + b ^ 2))
    (h2 : 2 * b ≤ A + (a ^ 2 + b ^ 2)) : a ^ 2 + b ^ 2 < A ^ 2 := by
  have hM1 : a ^ 2 + b ^ 2 ≤ 1 / 2 := by nlinarith
  have hq : 2 * (a ^ 2 + b ^ 2) ≤ (A + (a ^ 2 + b ^ 2)) ^ 2 := by
    have e1 := mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ 2 * a) h1
    have e2 := mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ 2 * b) h2
    nlinarith
  by_contra h
  rw [not_lt] at h
  generalize a ^ 2 + b ^ 2 = M at hM1 hq h
  have e3 : 0 ≤ (M - A ^ 2) * (1 / 2 - M) := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hM1)
  have e4 : (A ^ 2 + 2 * A - 3 / 2) * M ≤ (A ^ 2 + 2 * A - 3 / 2) * A ^ 2 :=
    mul_le_mul_of_nonpos_left h (by nlinarith)
  have e5 : 0 < A ^ 2 * (1 - 2 * A - A ^ 2) := mul_pos (by positivity) (by nlinarith)
  linarith

/-- The matrix `[[0, -1], [1, -w]]` of `SL(2, ℂ)`.  Its Möbius transformation
`z ↦ -1 / (z - w)` sends the point `w` of the plane to infinity. -/
def cuspMatrix (w : ℂ) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![0, -1; 1, -w], by simp [Matrix.det_fin_two]⟩

/-- The denominator of the Poincaré extension of `z ↦ -1 / (z - w)` at the point `(z, t)` is
`|z - w|² + t²`. -/
theorem denom_cuspMatrix (w : ℂ) (p : UpperHalfSpace) :
    denom (cuspMatrix w) p = normSq (p.z - w) + p.t ^ 2 := by
  simp [denom, cuspMatrix, sub_eq_add_neg]

/-- The height of the image of `(z, t)` under the Poincaré extension of `z ↦ -1 / (z - w)` is
`t / (|z - w|² + t²)`. -/
theorem cuspMatrix_smul_t (w : ℂ) (p : UpperHalfSpace) :
    (cuspMatrix w • p).t = p.t / (normSq (p.z - w) + p.t ^ 2) := by
  rw [smul_t, denom_cuspMatrix]

/-- The complex coordinate of the image of `(z, t)` under the Poincaré extension of
`z ↦ -1 / (z - w)` has absolute value `|z - w| / (|z - w|² + t²)`. -/
theorem norm_cuspMatrix_smul_z (w : ℂ) (p : UpperHalfSpace) :
    ‖(cuspMatrix w • p).z‖ = ‖p.z - w‖ / (normSq (p.z - w) + p.t ^ 2) := by
  have hd : 0 < normSq (p.z - w) + p.t ^ 2 := by
    rw [← denom_cuspMatrix]
    exact denom_pos _ _
  have e : (cuspMatrix w 0 0 * p.z + cuspMatrix w 0 1) *
      (starRingEnd ℂ) (cuspMatrix w 1 0 * p.z + cuspMatrix w 1 1) +
      cuspMatrix w 0 0 * (starRingEnd ℂ) (cuspMatrix w 1 0) * (p.t : ℂ) ^ 2 =
      -(starRingEnd ℂ) (p.z - w) := by
    simp [cuspMatrix, sub_eq_add_neg]
  rw [smul_z, denom_cuspMatrix, norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le, e,
    norm_neg, Complex.norm_conj]

/-- The region of hyperbolic 3-space over the closed disc of radius `2` around `0` and above
the height `1 / 4`. -/
def cuspBox : Set UpperHalfSpace :=
  {p | p.z ∈ closedBall (0 : ℂ) 2 ∧ 1 / 4 < p.t}

/-- The region `cuspBox` is measurable. -/
theorem measurableSet_cuspBox : MeasurableSet cuspBox :=
  measurableSet_setOf_z_mem_and_lt_t measurableSet_closedBall _

/-- The region `cuspBox` has finite hyperbolic volume. -/
theorem volume_cuspBox_lt_top : volume cuspBox < ⊤ := by
  rw [cuspBox, volume_setOf_z_mem_and_lt_t measurableSet_closedBall (by norm_num)]
  exact ENNReal.mul_lt_top measure_closedBall_lt_top ENNReal.ofReal_lt_top

/-- A point `(z, t)` of height at most `1 / 2` with `|z - w|² ≤ t⁴` is carried into `cuspBox` by
the Poincaré extension of `z ↦ -1 / (z - w)`. -/
theorem cuspMatrix_smul_mem_cuspBox {w : ℂ} {p : UpperHalfSpace} (ht : p.t ≤ 1 / 2)
    (h : normSq (p.z - w) ≤ (p.t ^ 2) ^ 2) : cuspMatrix w • p ∈ cuspBox := by
  have ht0 := p.t_pos
  have hA0 : 0 < p.t ^ 2 := by positivity
  have hM0 : 0 ≤ normSq (p.z - w) := normSq_nonneg _
  have hd : 0 < normSq (p.z - w) + p.t ^ 2 := by positivity
  have hn : ‖p.z - w‖ ≤ p.t ^ 2 := by
    rw [← Real.sqrt_sq hA0.le, Complex.norm_def]
    exact Real.sqrt_le_sqrt h
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_cuspMatrix_smul_z, div_le_iff₀ hd]
    nlinarith
  · have h1 : p.t ^ 2 ≤ 1 / 4 := by nlinarith
    have h2 : (p.t ^ 2) ^ 2 ≤ 1 / 4 * p.t ^ 2 := by nlinarith
    have h3 : p.t ^ 2 ≤ 1 / 2 * p.t := by nlinarith
    rw [cuspMatrix_smul_t, lt_div_iff₀ hd]
    linarith

/-- A point `(z, t)` of the chamber of height at most `1 / 2` is close to one of the corners `1`
and `i` of the unit square: `|z - 1|² < t⁴` or `|z - i|² < t⁴`. -/
theorem normSq_sub_lt_of_mem_chamber {p : UpperHalfSpace} (hp : p ∈ chamber) (ht : p.t ≤ 1 / 2) :
    normSq (p.z - 1) < (p.t ^ 2) ^ 2 ∨ normSq (p.z - I) < (p.t ^ 2) ^ 2 := by
  obtain ⟨hx0, hx1, hy0, hy1, h0, h1⟩ := hp
  have ht0 := p.t_pos
  rw [normSq_apply] at h0 h1
  simp only [sub_re, sub_im, add_re, add_im, one_re, one_im, I_re, I_im] at h0 h1
  have hA0 : 0 < p.t ^ 2 := by positivity
  have hA : p.t ^ 2 ≤ 1 / 4 := by nlinarith
  rcases le_total p.z.re (1 / 2) with hx | hx <;> rcases le_total p.z.im (1 / 2) with hy | hy
  · nlinarith
  · right
    have key := sq_add_sq_lt_sq_of_two_mul_le (a := p.z.re) (b := 1 - p.z.im) (A := p.t ^ 2)
      hx0 hx (by linarith) (by linarith) hA0 hA (by nlinarith) (by nlinarith)
    rw [normSq_apply]
    simp only [sub_re, sub_im, I_re, I_im]
    nlinarith
  · left
    have key := sq_add_sq_lt_sq_of_two_mul_le (a := 1 - p.z.re) (b := p.z.im) (A := p.t ^ 2)
      (by linarith) (by linarith) hy0 hy hA0 hA (by nlinarith) (by nlinarith)
    rw [normSq_apply]
    simp only [sub_re, sub_im, one_re, one_im]
    nlinarith
  · nlinarith

/-- The chamber is covered by `cuspBox` and its preimages under the Poincaré extensions of
`z ↦ -1 / (z - 1)` and `z ↦ -1 / (z - i)`. -/
theorem chamber_subset_cuspBox_union :
    chamber ⊆ cuspBox ∪
      (moebius (cuspMatrix 1) ⁻¹' cuspBox ∪ moebius (cuspMatrix I) ⁻¹' cuspBox) := by
  intro p hp
  by_cases ht : 1 / 2 ≤ p.t
  · refine Or.inl ⟨?_, by linarith⟩
    obtain ⟨hx0, hx1, hy0, hy1, -, -⟩ := hp
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_nonneg hx0, abs_of_nonneg hy0]
    linarith
  · rw [not_le] at ht
    rcases normSq_sub_lt_of_mem_chamber hp ht.le with h | h
    · exact Or.inr (Or.inl (cuspMatrix_smul_mem_cuspBox ht.le h.le))
    · exact Or.inr (Or.inr (cuspMatrix_smul_mem_cuspBox ht.le h.le))

/-- The chamber has finite hyperbolic volume. -/
theorem volume_chamber_lt_top : MeasureTheory.volume chamber < ⊤ := by
  have hpre : ∀ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, volume (g ⁻¹' cuspBox) < ⊤ := fun g => by
    rw [(measurePreserving_isometryEquiv g).measure_preimage
      measurableSet_cuspBox.nullMeasurableSet]
    exact volume_cuspBox_lt_top
  refine (measure_mono chamber_subset_cuspBox_union).trans_lt ?_
  refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨volume_cuspBox_lt_top, ?_⟩)
  exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hpre _, hpre _⟩)

end Borromean

end Hyperbolic
