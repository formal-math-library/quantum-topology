/-
The coordinates of a tube of a knot as smooth functions, and a level function of its exterior.
-/
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The coordinates of a tube of a knot

The parametrisation `(t, w)` of a tube of a knot gives, on the open set that it covers, the
smooth functions `exp (i t)` and `w`.  A function of `‖w‖² - 1` continued by `1` is a smooth
function on the whole manifold which is non-negative exactly on the exterior and vanishes,
regularly, exactly on the boundary torus.

## Main definitions and results

* `GaugeAnalysis.KnotExterior.angleCoord`, `GaugeAnalysis.KnotExterior.discCoord`: the coordinates.
* `GaugeAnalysis.KnotExterior.levelFn`: the level function, with its zeros, sign and regularity.
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.KnotExterior

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)

/-- The point `exp (i t)` of the circle at the point `T (t, w)`; `1` off the tube. -/
def angleCoord : M → Circle := extend (T 0) (fun p => Circle.exp p.1) fun _ => 1

/-- The disc coordinate `w` at the point `T (t, w)`; `0` off the tube. -/
def discCoord : M → ℂ := extend (T 0) Prod.snd fun _ => 0

/-- The circle coordinate of `T (t, w)` is `exp (i t)`. -/
theorem angleCoord_apply (t : ℝ) (w : ℂ) : angleCoord T (T 0 (t, w)) = Circle.exp t := by
  refine FactorsThrough.extend_apply ?_ _ (t, w)
  rintro ⟨s, v⟩ ⟨s', v'⟩ h
  obtain ⟨k, hk⟩ := T.exists_int_of_apply_eq h
  exact Circle.exp_eq_exp.2 ⟨k, by simp only; linarith⟩

/-- The disc coordinate of `T (t, w)` is `w`. -/
theorem discCoord_apply (t : ℝ) (w : ℂ) : discCoord T (T 0 (t, w)) = w := by
  refine FactorsThrough.extend_apply ?_ _ (t, w)
  rintro ⟨s, v⟩ ⟨s', v'⟩ h
  exact T.disc_eq_of_apply_eq h

variable [IsManifold (𝓡 3) ∞ M]

/-- On the tube a function of its parameters is smooth as soon as it is so in the parameters. -/
theorem contMDiffAt_of_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {f : M → N} {F : ℝ × ℂ → N} (hF : ContMDiff 𝓘(ℝ, ℝ × ℂ) J ∞ F)
    (h : ∀ p, f (T 0 p) = F p) {y : M} (hy : y ∈ range (T 0)) :
    ContMDiffAt (𝓡 3) J ∞ f y := by
  obtain ⟨p, rfl⟩ := hy
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T 0) p :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun q => (T.contMDiff_self 0).contMDiffAt)
      (T.mfderiv_self_bijective 0 p)
  have hg : ContMDiffAt (𝓡 3) J ∞ (F ∘ hloc.localInverse) (T 0 p) :=
    (hF.contMDiffAt).comp _ (hloc.contmdiffOn_localInverse.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source))
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source] with z hz
  simp only [Function.comp_apply]
  rw [← h, hloc.localInverse_right_inv hz]

/-- The circle coordinate is smooth on the tube. -/
theorem contMDiffAt_angleCoord {y : M} (hy : y ∈ range (T 0)) :
    ContMDiffAt (𝓡 3) (𝓡 1) ∞ (angleCoord T) y :=
  contMDiffAt_of_comp T (contMDiff_circleExp.comp contDiff_fst.contMDiff)
    (fun p => angleCoord_apply T p.1 p.2) hy

/-- The disc coordinate is smooth on the tube. -/
theorem contMDiffAt_discCoord {y : M} (hy : y ∈ range (T 0)) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (discCoord T) y :=
  contMDiffAt_of_comp T contDiff_snd.contMDiff (fun p => discCoord_apply T p.1 p.2) hy

/-- The profile of the level function: the identity up to `1` and the constant `1` from `2`,
positive in between. -/
def profile (s : ℝ) : ℝ := s + (1 - s) * Real.smoothTransition (s - 1)

/-- The profile is smooth. -/
theorem contDiff_profile : ContDiff ℝ ∞ profile :=
  contDiff_id.add ((contDiff_const.sub contDiff_id).mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

/-- The profile is the identity up to `1`. -/
theorem profile_of_le {s : ℝ} (h : s ≤ 1) : profile s = s := by
  simp [profile, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]

/-- The profile is `1` from `2`. -/
theorem profile_of_two_le {s : ℝ} (h : 2 ≤ s) : profile s = 1 := by
  simp [profile, Real.smoothTransition.one_of_one_le (show 1 ≤ s - 1 by linarith)]

/-- The profile is positive exactly on positive numbers. -/
theorem profile_pos_iff {s : ℝ} : 0 < profile s ↔ 0 < s := by
  rcases le_or_gt s 1 with h | h
  · rw [profile_of_le h]
  · refine iff_of_true ?_ (zero_lt_one.trans h)
    have h0 := Real.smoothTransition.nonneg (s - 1)
    have h1 := Real.smoothTransition.le_one (s - 1)
    have e : profile s = (1 - Real.smoothTransition (s - 1)) * s +
        Real.smoothTransition (s - 1) := by unfold profile; ring
    rw [e]
    rcases h0.eq_or_lt with e' | e'
    · rw [← e']; linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (zero_le_one.trans h.le)]

/-- The profile vanishes at zero alone. -/
theorem profile_eq_zero_iff {s : ℝ} : profile s = 0 ↔ s = 0 := by
  constructor
  · intro h
    rcases le_or_gt s 1 with h' | h'
    · rwa [profile_of_le h'] at h
    · exact absurd h (profile_pos_iff.2 (zero_lt_one.trans h')).ne'
  · rintro rfl
    exact profile_of_le zero_le_one

/-- The level function of the exterior: the profile of `‖w‖² - 1` on the tube and `1` off it. -/
def levelFn : M → ℝ := extend (T 0) (fun p => profile (‖p.2‖ ^ 2 - 1)) fun _ => 1

omit [IsManifold (𝓡 3) ∞ M] in
/-- The level function at `T (t, w)`. -/
theorem levelFn_apply (t : ℝ) (w : ℂ) : levelFn T (T 0 (t, w)) = profile (‖w‖ ^ 2 - 1) := by
  refine FactorsThrough.extend_apply ?_ _ (t, w)
  rintro ⟨s, v⟩ ⟨s', v'⟩ h
  simp only [T.disc_eq_of_apply_eq h]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The level function is `1` off the tube. -/
theorem levelFn_of_notMem {y : M} (hy : y ∉ range (T 0)) : levelFn T y = 1 :=
  extend_apply' _ _ _ hy

/-- The level function is smooth. -/
theorem contMDiff_levelFn [T2Space M] : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (levelFn T) := by
  intro y
  by_cases hy : y ∈ range (T 0)
  · refine contMDiffAt_of_comp T (F := fun p => profile (‖p.2‖ ^ 2 - 1)) ?_
      (fun p => levelFn_apply T p.1 p.2) hy
    exact (contDiff_profile.comp ((contDiff_snd.norm_sq ℝ).sub contDiff_const)).contMDiff
  · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    have hc : IsClosed (T 0 '' (univ ×ˢ closedBall (0 : ℂ) 2)) :=
      (T.isCompact_image_closedBall 0 2).isClosed
    filter_upwards [hc.isOpen_compl.mem_nhds fun h => hy (image_subset_range _ _ h)] with z hz
    by_cases hz' : z ∈ range (T 0)
    · obtain ⟨⟨t, w⟩, rfl⟩ := hz'
      have hw : 2 < ‖w‖ := not_le.1 fun h => hz ⟨(t, w), ⟨trivial, by simpa using h⟩, rfl⟩
      rw [levelFn_apply, profile_of_two_le (by nlinarith)]
    · exact levelFn_of_notMem T hz'

omit [IsManifold (𝓡 3) ∞ M] in
/-- The exterior is where the level function is non-negative. -/
theorem mem_exterior_iff (y : M) : y ∈ T.exterior ↔ 0 ≤ levelFn T y := by
  by_cases hy : y ∈ range (T 0)
  · obtain ⟨⟨t, w⟩, rfl⟩ := hy
    rw [levelFn_apply, T.apply_mem_exterior_iff]
    constructor
    · intro h
      rcases h.eq_or_lt with e | e
      · exact (profile_eq_zero_iff.2 (by rw [← e]; ring)).ge
      · exact (profile_pos_iff.2 (by nlinarith)).le
    · intro h
      rcases h.eq_or_lt with e | e
      · nlinarith [profile_eq_zero_iff.1 e.symm, norm_nonneg w]
      · nlinarith [profile_pos_iff.1 e, norm_nonneg w]
  · rw [levelFn_of_notMem T hy]
    refine iff_of_true (fun h => hy ?_) zero_le_one
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact image_subset_range _ _ hi

omit [IsManifold (𝓡 3) ∞ M] in
/-- The level function vanishes exactly on the boundary torus. -/
theorem levelFn_eq_zero_iff (y : M) :
    levelFn T y = 0 ↔ ∃ (t : ℝ) (w : ℂ), ‖w‖ = 1 ∧ T 0 (t, w) = y := by
  constructor
  · intro h
    by_cases hy : y ∈ range (T 0)
    · obtain ⟨⟨t, w⟩, rfl⟩ := hy
      refine ⟨t, w, ?_, rfl⟩
      rw [levelFn_apply, profile_eq_zero_iff] at h
      nlinarith [norm_nonneg w]
    · exact absurd ((levelFn_of_notMem T hy).symm.trans h) one_ne_zero
  · rintro ⟨t, w, hw, rfl⟩
    rw [levelFn_apply, profile_eq_zero_iff, hw]
    ring

omit [IsManifold (𝓡 3) ∞ M] in
/-- At a point `T (t, w)` of the boundary torus the derivative of the level function along the
tube is `2 ⟪w, b⟫` in the direction `(a, b)`. -/
theorem mfderiv_levelFn_comp [T2Space M] {t : ℝ} {w : ℂ} (hw : ‖w‖ = 1) (v : ℝ × ℂ) :
    mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) (levelFn T ∘ T 0) (t, w) v =
      2 * (w.re * v.2.re + w.im * v.2.im) := by
  have e : levelFn T ∘ T 0 =ᶠ[𝓝 (t, w)] fun p : ℝ × ℂ => ‖p.2‖ ^ 2 - 1 := by
    have hc : ContinuousAt (fun p : ℝ × ℂ => ‖p.2‖ ^ 2 - 1) (t, w) := by fun_prop
    filter_upwards [hc.eventually (Iio_mem_nhds (show ‖w‖ ^ 2 - 1 < 1 by rw [hw]; norm_num))]
      with p hp
    exact (levelFn_apply T p.1 p.2).trans (profile_of_le (le_of_lt hp))
  rw [e.mfderiv_eq, mfderiv_eq_fderiv]
  have hd : HasFDerivAt (fun p : ℝ × ℂ => ‖p.2‖ ^ 2 - 1)
      (2 • (innerSL ℝ w).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, w) :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (t, w))).norm_sq.sub_const (1 : ℝ)
  rw [hd.fderiv]
  show ((2 : ℕ) • inner ℝ w v.2 : ℝ) = (2 : ℝ) * (w.re * v.2.re + w.im * v.2.im)
  rw [Complex.inner, nsmul_eq_mul]
  simp [Complex.mul_re]
  ring

/-- Zero is a regular value of the level function. -/
theorem surjective_mfderiv_levelFn [T2Space M] {y : M} (hy : levelFn T y = 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (levelFn T) y) := by
  obtain ⟨t, w, hw, rfl⟩ := (levelFn_eq_zero_iff T y).1 hy
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) (levelFn T ∘ T 0) (t, w) =
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (levelFn T) (T 0 (t, w))).comp
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (t, w)) :=
    mfderiv_comp _ ((contMDiff_levelFn T _).mdifferentiableAt (by simp))
      ((T.contMDiff_self 0 _).mdifferentiableAt (by simp))
  intro (r : ℝ)
  refine ⟨mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (t, w) (((0 : ℝ), (r / 2) • w) : ℝ × ℂ), ?_⟩
  have h := mfderiv_levelFn_comp T (t := t) hw ((0 : ℝ), (r / 2) • w)
  rw [hcomp] at h
  refine h.trans ?_
  show (2 : ℝ) * (w.re * ((r / 2) • w).re + w.im * ((r / 2) • w).im) = r
  have h1 : w.re ^ 2 + w.im ^ 2 = 1 := by
    rw [← Complex.sq_norm_sub_sq_re, hw]; ring
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
  linear_combination r * h1

end GaugeAnalysis.KnotExterior

end
