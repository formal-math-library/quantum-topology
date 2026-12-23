/-
The covering of the plane without two points on which z and 1 - z have square roots.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Plane
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CoverProduct
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The covering of the plane without two points

The square roots of `z` and `1 - z` are the cosine and the sine of a complex number `w`.  Its real
part and the hyperbolic sine of its imaginary part are coordinates in which the parts of the
covering with bounded time are easily seen to be connected.

## Main definition

* `FurtherProofs.PropertyP.planeRoots`: the two functions.

## Main result

* `FurtherProofs.PropertyP.pathConnectedSpace_planeRoots`: the parts are path connected.
-/

open Set Real

noncomputable section

namespace FurtherProofs.PropertyP

/-- The functions `z` and `1 - z` on the plane without two points. -/
def planeRoots : RootData (Fin 2) pants where
  toFun i z := ![(z : ℂ), 1 - z] i
  continuous_toFun i := by
    fin_cases i
    exacts [continuous_subtype_val, continuous_const.sub continuous_subtype_val]
  ne_zero i z := by
    have h := mem_pants.1 z.2
    fin_cases i
    exacts [h.1, sub_ne_zero.2 h.2.symm]

theorem pantsHeight_nonpos {k : Fin 3} {z : ℂ} (h : 1 / 4 ≤ ‖pantsMap k z‖) :
    pantsHeight k z ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (log_nonneg (by linarith))) two_pi_pos.le

/-- The time is constant off the ends. -/
theorem pantsTime_eq_neg_one {z : ℂ} (h : ∀ k, 1 / 4 ≤ ‖pantsMap k z‖) : pantsTime z = -1 := by
  rw [pantsTime, Finset.sum_eq_zero fun k _ => by
    rw [lateTime_of_nonpos (pantsHeight_nonpos (h k)), neg_add_cancel], zero_sub]

theorem neg_one_le_lateTime (t : ℝ) : -1 ≤ lateTime t :=
  (lateTime_of_nonpos (min_le_right t 0)).symm.trans_le (monotone_lateTime (min_le_left t 0))

theorem neg_one_le_pantsTime (z : ℂ) : -1 ≤ pantsTime z := by
  have h : 0 ≤ ∑ k, (lateTime (pantsHeight k z) + 1) := Finset.sum_nonneg fun k _ => by
    linarith [neg_one_le_lateTime (pantsHeight k z)]
  rw [pantsTime]
  linarith

/-- The time is smaller further from the ends. -/
theorem pantsTime_le_of_norm_le {z w : ℂ} (hz : z ∈ pants)
    (h : ∀ k, min ‖pantsMap k z‖ (1 / 4) ≤ ‖pantsMap k w‖) : pantsTime w ≤ pantsTime z := by
  refine sub_le_sub_right (Finset.sum_le_sum fun k _ => add_le_add_left ?_ 1) 1
  have h1 : 0 < ‖pantsMap k z‖ := norm_pos_iff.2 (mem_pants.1 (pantsMap_mem hz k)).1
  rcases min_le_iff.1 (h k) with h3 | h3
  · exact monotone_lateTime (div_le_div_of_nonneg_right (neg_le_neg
      (log_le_log (by positivity) (by linarith))) two_pi_pos.le)
  · rw [lateTime_of_nonpos (pantsHeight_nonpos h3)]
    exact neg_one_le_lateTime _

/-- The complex number with given real part and hyperbolic sine of the imaginary part. -/
def planeAngle (p : ℝ × ℝ) : ℂ := p.1 + arsinh p.2 * Complex.I

theorem continuous_planeAngle : Continuous planeAngle :=
  (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp (continuous_arsinh.comp continuous_snd)).mul continuous_const)

theorem exists_planeAngle_eq (w : ℂ) : ∃ p, planeAngle p = w :=
  ⟨(w.re, sinh w.im), by rw [planeAngle, arsinh_sinh, Complex.re_add_im]⟩

theorem norm_cos_planeAngle_sq (p : ℝ × ℝ) :
    ‖Complex.cos (planeAngle p) ^ 2‖ = cos p.1 ^ 2 + p.2 ^ 2 := by
  have h1 : Complex.cos (planeAngle p) = (cos p.1 * cosh (arsinh p.2) : ℝ) +
      (-(sin p.1 * p.2) : ℝ) * Complex.I := by
    rw [planeAngle, Complex.cos_add_mul_I, ← Complex.ofReal_sinh, sinh_arsinh]
    push_cast
    ring
  rw [norm_pow, h1, Complex.sq_norm, Complex.normSq_add_mul_I, mul_pow, cosh_sq, sinh_arsinh]
  linear_combination p.2 ^ 2 * sin_sq_add_cos_sq p.1

theorem norm_sin_planeAngle_sq (p : ℝ × ℝ) :
    ‖Complex.sin (planeAngle p) ^ 2‖ = sin p.1 ^ 2 + p.2 ^ 2 := by
  have h1 : Complex.sin (planeAngle p) = (sin p.1 * cosh (arsinh p.2) : ℝ) +
      (cos p.1 * p.2 : ℝ) * Complex.I := by
    rw [planeAngle, Complex.sin_add_mul_I, ← Complex.ofReal_sinh, sinh_arsinh]
    push_cast
    ring
  rw [norm_pow, h1, Complex.sq_norm, Complex.normSq_add_mul_I, mul_pow, cosh_sq, sinh_arsinh]
  linear_combination p.2 ^ 2 * sin_sq_add_cos_sq p.1

/-- **The parts of the covering with bounded time are path connected.** -/
theorem pathConnectedSpace_planeRoots {r : ℝ} (hr : -1 < r) :
    PathConnectedSpace (planeRoots.restrict {z | pantsTime z < r}).Cover := by
  let D : Set (ℝ × ℝ) := {p | Complex.cos (planeAngle p) ^ 2 ∈ pants ∧
    pantsTime (Complex.cos (planeAngle p) ^ 2) < r}
  have hsc : ∀ p, 1 - Complex.cos (planeAngle p) ^ 2 = Complex.sin (planeAngle p) ^ 2 := fun p => by
    rw [← Complex.sin_sq_add_cos_sq (planeAngle p), add_sub_cancel_right]
  have hn : ∀ (p : ℝ × ℝ) k, ‖pantsMap k (Complex.cos (planeAngle p) ^ 2)‖ =
      ![cos p.1 ^ 2 + p.2 ^ 2, sin p.1 ^ 2 + p.2 ^ 2, (cos p.1 ^ 2 + p.2 ^ 2)⁻¹] k := fun p k => by
    fin_cases k
    · exact norm_cos_planeAngle_sq p
    · exact (congrArg norm (hsc p)).trans (norm_sin_planeAngle_sq p)
    · exact (norm_inv _).trans (congrArg _ (norm_cos_planeAngle_sq p))
  have hmem : ∀ p : ℝ × ℝ, 0 < cos p.1 ^ 2 + p.2 ^ 2 → 0 < sin p.1 ^ 2 + p.2 ^ 2 →
      Complex.cos (planeAngle p) ^ 2 ∈ pants := fun p h0 h1 => by
    rw [← norm_cos_planeAngle_sq, norm_pos_iff] at h0
    rw [← norm_sin_planeAngle_sq, norm_pos_iff, ← hsc] at h1
    exact mem_pants.2 ⟨h0, fun h => h1 (sub_eq_zero.2 h.symm)⟩
  -- points off the ends
  have hD1 : ∀ p : ℝ × ℝ, 1 / 4 ≤ cos p.1 ^ 2 + p.2 ^ 2 → 1 / 4 ≤ sin p.1 ^ 2 + p.2 ^ 2 →
      p.2 ^ 2 ≤ 1 → p ∈ D := fun p h0 h1 h2 => by
    refine ⟨hmem p (by linarith) (by linarith), ?_⟩
    rwa [pantsTime_eq_neg_one fun k => ?_]
    rw [hn]
    fin_cases k
    · exact h0
    · exact h1
    · show 1 / 4 ≤ (cos p.1 ^ 2 + p.2 ^ 2)⁻¹
      rw [one_div]
      exact inv_anti₀ (by linarith) (by linarith [cos_sq_le_one p.1])
  -- the segments on which the first coordinate is constant
  have hD2 : ∀ p ∈ D, ∀ s : ℝ, min (p.2 ^ 2) 1 ≤ s ^ 2 → s ^ 2 ≤ max (p.2 ^ 2) 1 →
      (p.1, s) ∈ D := fun p hp s h1 h2 => by
    have h3 : ∀ k, 0 < ‖pantsMap k (Complex.cos (planeAngle p) ^ 2)‖ := fun k =>
      norm_pos_iff.2 (mem_pants.1 (pantsMap_mem hp.1 k)).1
    have h4 : 0 < cos p.1 ^ 2 + p.2 ^ 2 := (h3 0).trans_eq (hn p 0)
    have h5 : 0 < sin p.1 ^ 2 + p.2 ^ 2 := (h3 1).trans_eq (hn p 1)
    have h6 := sq_nonneg (cos p.1)
    have h7 := sq_nonneg (sin p.1)
    rcases le_total (p.2 ^ 2) 1 with h | h
    · rw [min_eq_left h] at h1
      rw [max_eq_right h] at h2
      refine ⟨hmem (p.1, s) (by linarith) (by linarith),
        (pantsTime_le_of_norm_le hp.1 fun k => ?_).trans_lt hp.2⟩
      rw [hn, hn]
      fin_cases k
      · exact (min_le_left _ _).trans (add_le_add_right h1 _)
      · exact (min_le_left _ _).trans (add_le_add_right h1 _)
      · refine (min_le_right _ _).trans ?_
        show 1 / 4 ≤ (cos p.1 ^ 2 + s ^ 2)⁻¹
        rw [one_div]
        exact inv_anti₀ (by linarith) (by linarith [cos_sq_le_one p.1])
    · rw [min_eq_right h] at h1
      rw [max_eq_left h] at h2
      refine ⟨hmem (p.1, s) (by linarith) (by linarith),
        (pantsTime_le_of_norm_le hp.1 fun k => ?_).trans_lt hp.2⟩
      rw [hn, hn]
      fin_cases k
      · exact (min_le_right _ _).trans (show 1 / 4 ≤ cos p.1 ^ 2 + s ^ 2 by linarith)
      · exact (min_le_right _ _).trans (show 1 / 4 ≤ sin p.1 ^ 2 + s ^ 2 by linarith)
      · exact (min_le_left _ _).trans (inv_anti₀ (by linarith) (add_le_add_right h2 _))
  have hD : IsPathConnected D := by
    refine ⟨(π / 4, 0), hD1 _ ?_ ?_ ?_, fun {p} hp => ?_⟩
    · norm_num [cos_pi_div_four, div_pow]
    · norm_num [sin_pi_div_four, div_pow]
    · norm_num
    · obtain ⟨ε, hε, hεp⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ 0 ≤ ε * p.2 := by
        rcases le_total 0 p.2 with h | h
        exacts [⟨1, one_pow 2, by linarith⟩, ⟨-1, by norm_num, by linarith⟩]
      have h1 : JoinedIn D (π / 4, 0) (π / 4, ε) := JoinedIn.of_segment_subset (by
        rintro _ ⟨a, b, ha, hb, hab, rfl⟩
        have h1 : a • (π / 4, (0 : ℝ)) + b • (π / 4, ε) = (π / 4, b * ε) :=
          Prod.ext (show a * (π / 4) + b * (π / 4) = π / 4 by linear_combination π / 4 * hab)
            (show a * 0 + b * ε = b * ε by ring)
        have h2 : 0 ≤ (b * ε) ^ 2 := sq_nonneg _
        rw [h1]
        refine hD1 _ ?_ ?_ ?_
        · norm_num [cos_pi_div_four, div_pow]
          linarith
        · norm_num [sin_pi_div_four, div_pow]
          linarith
        · show (b * ε) ^ 2 ≤ 1
          rw [mul_pow, hε]
          nlinarith)
      have h2 : JoinedIn D (π / 4, ε) (p.1, ε) := JoinedIn.of_segment_subset (by
        rintro _ ⟨a, b, ha, hb, hab, rfl⟩
        have h1 : (a • (π / 4, ε) + b • (p.1, ε) : ℝ × ℝ).2 ^ 2 = 1 := by
          show (a * ε + b * ε) ^ 2 = 1
          rw [← add_mul, hab, one_mul, hε]
        refine hD1 _ ?_ ?_ h1.le <;> rw [h1]
        · linarith [sq_nonneg (cos (a • (π / 4, ε) + b • (p.1, ε) : ℝ × ℝ).1)]
        · linarith [sq_nonneg (sin (a • (π / 4, ε) + b • (p.1, ε) : ℝ × ℝ).1)])
      have h3 : JoinedIn D (p.1, ε) p := JoinedIn.of_segment_subset (by
        rintro _ ⟨a, b, ha, hb, hab, rfl⟩
        have h1 : a • (p.1, ε) + b • p = (p.1, a * ε + b * p.2) :=
          Prod.ext (show a * p.1 + b * p.1 = p.1 by linear_combination p.1 * hab) rfl
        have h2 : (a * ε + b * p.2) ^ 2 = (a + b * (ε * p.2)) ^ 2 := by
          linear_combination (a ^ 2 - b ^ 2 * p.2 ^ 2) * hε
        have h3 : p.2 ^ 2 = (ε * p.2) ^ 2 := by linear_combination -p.2 ^ 2 * hε
        rw [h1]
        refine hD2 p hp _ ?_ ?_ <;> rw [h2, h3] <;> rcases le_total (ε * p.2) 1 with h | h
        · exact (min_le_left _ _).trans (pow_le_pow_left₀ hεp (by nlinarith) 2)
        · exact (min_le_right _ _).trans (one_le_pow₀ (by nlinarith))
        · exact (pow_le_one₀ (by positivity) (by nlinarith)).trans (le_max_right _ _)
        · exact (pow_le_pow_left₀ (by positivity) (by nlinarith) 2).trans (le_max_left _ _))
      exact h1.trans (h2.trans h3)
  have := isPathConnected_iff_pathConnectedSpace.1 hD
  let Φ : D → (planeRoots.restrict {z | pantsTime z < r}).Cover := fun p =>
    ⟨(⟨⟨Complex.cos (planeAngle p) ^ 2, p.2.1⟩, p.2.2⟩,
      ![Complex.cos (planeAngle p), Complex.sin (planeAngle p)]), fun i => by
        fin_cases i
        exacts [rfl, (hsc p).symm]⟩
  have ha : Continuous fun p : D => planeAngle p :=
    continuous_planeAngle.comp continuous_subtype_val
  have hΦ : Continuous Φ := by
    refine RootData.isClosedEmbedding_val.isInducing.continuous_iff.2 (Continuous.prodMk
      (Continuous.subtype_mk (Continuous.subtype_mk ((Complex.continuous_cos.comp ha).pow 2) _) _)
      (continuous_pi fun i => ?_))
    fin_cases i
    exacts [Complex.continuous_cos.comp ha, Complex.continuous_sin.comp ha]
  refine Function.Surjective.pathConnectedSpace (f := Φ) (fun x => ?_) hΦ
  have h0 := RootData.root_sq 0 x
  have h1 := RootData.root_sq 1 x
  obtain ⟨w, hw0, hw1⟩ : ∃ w, Complex.cos w = RootData.root _ 0 x ∧
      Complex.sin w = RootData.root _ 1 x := by
    obtain ⟨w, hw⟩ := Complex.cos_surjective (RootData.root _ 0 x)
    have h2 : Complex.sin w ^ 2 = RootData.root _ 1 x ^ 2 := by
      rw [h1, Complex.sin_sq, hw, h0]
      rfl
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
    · exact ⟨w, hw, h3⟩
    · exact ⟨-w, by rw [Complex.cos_neg, hw], by rw [Complex.sin_neg, h3, neg_neg]⟩
  obtain ⟨p, rfl⟩ := exists_planeAngle_eq w
  have h2 : Complex.cos (planeAngle p) ^ 2 = (RootData.proj _ x).1.1 := by
    rw [hw0, h0]
    rfl
  refine ⟨⟨p, h2 ▸ (RootData.proj _ x).1.2, ?_⟩, RootData.Cover.ext
    (Subtype.ext (Subtype.ext h2)) fun i => ?_⟩
  · rw [h2]
    exact (RootData.proj _ x).2
  · fin_cases i
    exacts [hw0, hw1]

end FurtherProofs.PropertyP
