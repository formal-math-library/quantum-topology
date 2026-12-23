/-
A deformation of the disc that shrinks a boundary arc to an end.
-/
import Canon.HeegaardFloer.Holomorphic.WhitneyDisk
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Shrinking an arc

The closed disc is deformed, through maps that fix the arc of non-negative real part and keep the
other one, to a map that sends the quarter from `i` to `-1` to the point `i`.  So every Whitney
disc is homotopic through Whitney discs to one that is constant on that quarter.

## Main definitions

* `FloerTheory.AbsoluteGrading.arcShrink`: the deformation.

## Main results

* `FloerTheory.AbsoluteGrading.exists_homotopic_constant_quarter`: the representative.
-/

noncomputable section

open Set Metric Filter Topology HeegaardFloer

namespace FloerTheory.AbsoluteGrading

/-- The parameter cut to the unit interval. -/
def unitCut (r : ℝ) : ℝ := max 0 (min 1 r)

/-- The parameter cut lies between zero and one. -/
theorem unitCut_mem (r : ℝ) : 0 ≤ unitCut r ∧ unitCut r ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The direction of the image of a point. -/
def shrinkDir (r : ℝ) (z : ℂ) : ℂ :=
  (((1 - unitCut r) * z.re +
      unitCut r * (max z.re 0 - min (max (-z.re) 0) (max (-z.im) 0)) : ℝ) : ℂ) +
    ((z.im + unitCut r * max (-z.re) 0 : ℝ) : ℂ) * Complex.I

/-- The deformation, of the norm of the point and in that direction. -/
def arcShrink (r : ℝ) (z : ℂ) : ℂ := (‖z‖ : ℂ) * (shrinkDir r z / ‖shrinkDir r z‖)

/-- The direction is continuous. -/
theorem continuous_shrinkDir : Continuous fun x : ℝ × ℂ => shrinkDir x.1 x.2 := by
  unfold shrinkDir unitCut
  fun_prop

/-- The direction vanishes only at the origin. -/
theorem shrinkDir_ne_zero (r : ℝ) {z : ℂ} (hz : z ≠ 0) : shrinkDir r z ≠ 0 := fun h => by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [shrinkDir] at h1 h2
  obtain ⟨t0, t1⟩ := unitCut_mem r
  set t := unitCut r
  rcases le_or_gt 0 z.re with hp | hp
  · rw [max_eq_left hp, max_eq_right (by linarith : -z.re ≤ 0),
      min_eq_left (le_max_right (-z.im) 0)] at h1
    rw [max_eq_right (by linarith : -z.re ≤ 0)] at h2
    exact hz (Complex.ext (by simp only [Complex.zero_re]; linarith)
      (by simp only [Complex.zero_im]; linarith))
  · rw [max_eq_right hp.le, max_eq_left (by linarith : 0 ≤ -z.re), zero_sub] at h1
    rw [max_eq_left (by linarith : 0 ≤ -z.re)] at h2
    have hm : 0 ≤ min (-z.re) (max (-z.im) 0) := le_min (by linarith) (le_max_right _ _)
    have ht : t = 1 := by nlinarith [mul_nonneg t0 hm]
    rw [ht] at h1 h2
    have hm0 : min (-z.re) (max (-z.im) 0) = 0 := by linarith
    have : z.im < 0 := by linarith
    rw [max_eq_left (by linarith : 0 ≤ -z.im)] at hm0
    linarith [lt_min (by linarith : 0 < -z.re) (by linarith : 0 < -z.im)]

/-- The deformation does not increase norms. -/
theorem norm_arcShrink_le (r : ℝ) (z : ℂ) : ‖arcShrink r z‖ ≤ ‖z‖ := by
  rw [arcShrink, norm_mul, Complex.norm_real, norm_norm, norm_div, Complex.norm_real, norm_norm]
  exact mul_le_of_le_one_right (norm_nonneg z) (div_self_le_one _)

/-- The deformation is continuous. -/
theorem continuous_arcShrink : Continuous fun x : ℝ × ℂ => arcShrink x.1 x.2 := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne x.2 0 with hx | hx
  · rw [ContinuousAt, show arcShrink x.1 x.2 = 0 by simp [arcShrink, hx]]
    refine squeeze_zero_norm (fun y => norm_arcShrink_le y.1 y.2) ?_
    simpa [hx] using (continuous_snd.norm : Continuous fun y : ℝ × ℂ => ‖y.2‖).tendsto x
  · unfold arcShrink
    refine ((Complex.continuous_ofReal.comp continuous_snd.norm).continuousAt).mul
      (continuous_shrinkDir.continuousAt.div
        (Complex.continuous_ofReal.comp continuous_shrinkDir.norm).continuousAt ?_)
    simpa using shrinkDir_ne_zero x.1 hx

/-- On the circle the norm is one. -/
theorem norm_arcShrink (r : ℝ) {z : ℂ} (hz : ‖z‖ = 1) : ‖arcShrink r z‖ = 1 := by
  have h := shrinkDir_ne_zero r (z := z) fun e => by simp [e] at hz
  rw [arcShrink, norm_mul, Complex.norm_real, norm_norm, norm_div, Complex.norm_real, norm_norm,
    hz, one_mul, div_self (norm_ne_zero_iff.2 h)]

/-- The arc of non-negative real part is fixed. -/
theorem arcShrink_of_nonneg (r : ℝ) {z : ℂ} (hz : ‖z‖ = 1) (hp : 0 ≤ z.re) :
    arcShrink r z = z := by
  have : shrinkDir r z = z := by
    rw [shrinkDir, max_eq_left hp, max_eq_right (by linarith : -z.re ≤ 0),
      min_eq_left (le_max_right (-z.im) 0)]
    apply Complex.ext <;> simp
    ring
  rw [arcShrink, this, hz]
  simp

/-- The arc of non-positive real part is kept. -/
theorem re_arcShrink_nonpos (r : ℝ) {z : ℂ} (hp : z.re ≤ 0) : (arcShrink r z).re ≤ 0 := by
  obtain ⟨t0, t1⟩ := unitCut_mem r
  have hm : 0 ≤ min (max (-z.re) 0) (max (-z.im) 0) := le_min (le_max_right _ _) (le_max_right _ _)
  have hre : (shrinkDir r z).re ≤ 0 := by
    simp [shrinkDir, max_eq_right hp]
    nlinarith [mul_nonneg t0 hm, mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - unitCut r) hp]
  rw [arcShrink, Complex.re_ofReal_mul, Complex.div_ofReal_re]
  exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg z)
    (div_nonpos_of_nonpos_of_nonneg hre (norm_nonneg _))

/-- At time zero it is the identity on the circle and inside. -/
theorem arcShrink_zero (z : ℂ) : arcShrink 0 z = z := by
  have : shrinkDir 0 z = z := by
    apply Complex.ext <;> simp [shrinkDir, unitCut]
  rcases eq_or_ne z 0 with rfl | hz
  · simp [arcShrink]
  rw [arcShrink, this, mul_div_assoc', mul_div_cancel_left₀]
  exact_mod_cast norm_ne_zero_iff.2 hz

/-- At time one the quarter from `i` to `-1` goes to `i`. -/
theorem arcShrink_one {z : ℂ} (hz : ‖z‖ = 1) (hp : z.re ≤ 0) (hq : 0 ≤ z.im) :
    arcShrink 1 z = Complex.I := by
  have hdir : shrinkDir 1 z = ((z.im - z.re : ℝ) : ℂ) * Complex.I := by
    rw [shrinkDir, unitCut, min_self, max_eq_right zero_le_one, max_eq_right hp,
      max_eq_left (by linarith : 0 ≤ -z.re), max_eq_right (by linarith : -z.im ≤ 0),
      min_eq_right (by linarith : (0 : ℝ) ≤ -z.re)]
    apply Complex.ext <;> simp
    ring
  have hpos : 0 < z.im - z.re := by
    rcases (sub_nonneg.2 (hp.trans hq) : 0 ≤ z.im - z.re).eq_or_lt with h | h
    · have h1 : z.re = 0 := by linarith
      have h2 : z.im = 0 := by linarith
      exfalso
      rw [show z = 0 from Complex.ext h1 h2] at hz
      simp at hz
    · exact h
  rw [arcShrink, hdir, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hpos, hz, Complex.ofReal_one, one_mul, mul_div_cancel_left₀]
  exact_mod_cast hpos.ne'

/-- Every Whitney disc is homotopic through Whitney discs to one constant on the quarter from `i`
to `-1`. -/
theorem exists_homotopic_constant_quarter {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X}
    {x y : X} {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Tα Tβ x y u) :
    ∃ u' : C(closedBall (0 : ℂ) 1, X), IsWhitneyDisk Tα Tβ x y u' ∧
      u.HomotopicWith u' (IsWhitneyDisk Tα Tβ x y) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → 0 ≤ (z : ℂ).im → u' z = y := by
  have hmem : ∀ (r : ℝ) (z : closedBall (0 : ℂ) 1), arcShrink r z ∈ closedBall (0 : ℂ) 1 :=
    fun r z => mem_closedBall_zero_iff.2
      ((norm_arcShrink_le r z).trans (mem_closedBall_zero_iff.1 z.2))
  set D : C(unitInterval × closedBall (0 : ℂ) 1, X) :=
    ⟨fun x => u ⟨arcShrink (x.1 : ℝ) x.2, hmem _ _⟩, u.continuous.comp
      ((continuous_arcShrink.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _)⟩ with hD
  have hW : ∀ r : unitInterval, IsWhitneyDisk Tα Tβ x y (D.curry r) := by
    intro r
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hn hre => ?_, fun z hn hre => ?_⟩
    · refine hu.1 ⟨_, hmem _ z⟩ ?_
      show arcShrink (r : ℝ) z = _
      rw [arcShrink_of_nonneg _ (by simp [hz]) (by simp [hz]), hz]
    · refine hu.2.1 ⟨_, hmem _ z⟩ ?_
      show arcShrink (r : ℝ) z = _
      rw [arcShrink_of_nonneg _ (by simp [hz]) (by simp [hz]), hz]
    · refine hu.2.2.1 ⟨_, hmem _ z⟩ (norm_arcShrink _ hn) ?_
      show 0 ≤ (arcShrink (r : ℝ) z).re
      rwa [arcShrink_of_nonneg _ hn hre]
    · exact hu.2.2.2 ⟨_, hmem _ z⟩ (norm_arcShrink _ hn) (re_arcShrink_nonpos _ hre)
  refine ⟨D.curry 1, hW 1, ⟨{ toHomotopy := ⟨D, fun z => ?_, fun _ => rfl⟩
                              prop' := hW }⟩, fun z hz hp hq => ?_⟩
  · exact congrArg u (Subtype.ext (arcShrink_zero _))
  · exact hu.2.1 ⟨_, hmem _ z⟩ (arcShrink_one hz hp hq)

end FloerTheory.AbsoluteGrading
