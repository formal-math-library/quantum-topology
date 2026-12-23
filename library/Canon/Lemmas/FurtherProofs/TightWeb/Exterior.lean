/-
The exterior of a link as the side of a function, with a sign that changes along the meridians.
-/
import Canon.Lemmas.GaugeAnalysis.KnotExterior.TubeCoordinates
import Canon.Lemmas.Knot.CoreGeneralPosition
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.FurtherProofs.TightWeb.Basic

/-!
# The exterior of a link

Functions of the parameters `(t, w)` of the tubes round a link are continued by zero.  The profile
of `‖w‖² - 1` gives a function whose side is the exterior of the link, and `sin t` gives a sign that
is transverse to the boundary tori at its zeros, two meridians of every torus.

## Main definitions and results

* `FurtherProofs.TightWeb.spread`: continuation by zero.
* `FurtherProofs.TightWeb.level`, `FurtherProofs.TightWeb.meridianSign`: the two functions.
* `FurtherProofs.TightWeb.surjective_mfderiv_level`: they are transverse.
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

open GaugeAnalysis.KnotExterior (contDiff_profile profile profile_eq_zero_iff profile_of_le
  profile_of_two_le profile_pos_iff)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N] {n : ℕ} {L : Knot.Link (𝓡 3) N n}
  (T : Knot.Tube L)

/-- A function of the parameters of the tubes, continued by zero. -/
def spread (f : ℝ × ℂ → ℝ) (y : N) : ℝ := ∑ i, extend (T i) f 0 y

/-- The part of the continuation which belongs to one tube, at a point of this tube. -/
private theorem extend_apply {f : ℝ × ℂ → ℝ} (hf : ∀ t w, f (t + 2 * Real.pi, w) = f (t, w))
    (i : Fin n) (p : ℝ × ℂ) : extend (T i) f 0 (T i p) = f p := by
  refine FactorsThrough.extend_apply ?_ _ p
  rintro ⟨s, w⟩ ⟨s', w'⟩ h
  obtain ⟨-, rfl, k, hk⟩ := T.injective h
  have h1 : Periodic (fun t => f (t, w)) (2 * Real.pi) := fun t => hf t w
  exact (congrArg (fun t => f (t, w)) (sub_eq_iff_eq_add'.1 hk)).trans (h1.int_mul k s')

/-- The continuation at a point of a tube. -/
theorem spread_apply {f : ℝ × ℂ → ℝ} (hf : ∀ t w, f (t + 2 * Real.pi, w) = f (t, w)) (i : Fin n)
    (p : ℝ × ℂ) : spread T f (T i p) = f p := by
  refine (Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h).trans
    (extend_apply T hf i p)
  exact extend_apply' _ _ _ fun ⟨q, hq⟩ => hj (T.injective hq).1

/-- The continuation is zero off the tubes. -/
theorem spread_of_notMem (f : ℝ × ℂ → ℝ) {y : N} (hy : ∀ i, y ∉ range (T i)) :
    spread T f y = 0 :=
  Finset.sum_eq_zero fun i _ => extend_apply' _ _ _ (hy i)

/-- The continuation is smooth. -/
theorem contMDiff_spread [IsManifold (𝓡 3) ∞ N] [T2Space N] {f : ℝ × ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfp : ∀ t w, f (t + 2 * Real.pi, w) = f (t, w)) (hf0 : ∀ p, 2 ≤ ‖p.2‖ → f p = 0) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (spread T f) := by
  refine contMDiff_finsetSum fun i _ y => ?_
  by_cases hy : y ∈ range (T i)
  · obtain ⟨p, rfl⟩ := hy
    refine (T.isLocalDiffeomorphAt_self i p).contMDiffAt_comp_iff.1 ?_
    have h : extend (T i) f 0 ∘ T i = f := funext (extend_apply T hfp i)
    rw [h]
    exact hf.contMDiff.contMDiffAt
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(T.isCompact_image_closedBall i 2).isClosed.isOpen_compl.mem_nhds
      fun h => hy (image_subset_range _ _ h)] with z hz
    by_cases hz' : z ∈ range (T i)
    · obtain ⟨p, rfl⟩ := hz'
      rw [extend_apply T hfp]
      exact hf0 p (not_lt.1 fun h => hz ⟨p, ⟨trivial, by simpa using h.le⟩, rfl⟩)
    · exact extend_apply' _ _ _ hz'

/-- The level function of the exterior: the profile of `‖w‖² - 1` on the tubes and `1` off them. -/
def level (y : N) : ℝ := 1 + spread T (fun p => profile (‖p.2‖ ^ 2 - 1) - 1) y

/-- The sign: `2 sin t` on the boundary tori, continued by zero. -/
def meridianSign (y : N) : ℝ :=
  spread T (fun p => 2 * Real.sin p.1 * (1 - profile (‖p.2‖ ^ 2 - 1))) y

/-- The level function on a tube. -/
theorem level_apply (i : Fin n) (t : ℝ) (w : ℂ) :
    level T (T i (t, w)) = profile (‖w‖ ^ 2 - 1) := by
  rw [level, spread_apply T fun _ _ => rfl, add_sub_cancel]

/-- The sign on a tube. -/
private theorem meridianSign_tube (i : Fin n) (p : ℝ × ℂ) :
    meridianSign T (T i p) = 2 * Real.sin p.1 * (1 - profile (‖p.2‖ ^ 2 - 1)) :=
  spread_apply T (fun t w => by simp only [Real.sin_add_two_pi]) i p

/-- The profile is non-negative on the same numbers as the identity. -/
private theorem profile_nonneg_iff {s : ℝ} : 0 ≤ profile s ↔ 0 ≤ s := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, profile_pos_iff, eq_comm, profile_eq_zero_iff,
    @eq_comm ℝ 0 s]

/-- The level function off the tubes. -/
private theorem level_of_notMem {y : N} (hy : ∀ i, y ∉ range (T i)) : level T y = 1 := by
  rw [level, spread_of_notMem T _ hy, add_zero]

/-- The exterior is the side of the level function. -/
theorem mem_exterior_iff (y : N) : y ∈ T.exterior ↔ 0 ≤ level T y := by
  by_cases hy : ∃ i, y ∈ range (T i)
  · obtain ⟨i, ⟨t, w⟩, rfl⟩ := hy
    rw [level_apply, profile_nonneg_iff, T.apply_mem_exterior_iff, sub_nonneg,
      one_le_sq_iff₀ (norm_nonneg w)]
  · rw [not_exists] at hy
    rw [level_of_notMem T hy]
    refine iff_of_true (fun h => ?_) zero_le_one
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hy i (image_subset_range _ _ hi)

/-- The level function vanishes on the boundary tori. -/
theorem level_eq_zero_iff (y : N) :
    level T y = 0 ↔ ∃ (i : Fin n) (t : ℝ) (w : ℂ), ‖w‖ = 1 ∧ T i (t, w) = y := by
  have h (w : ℂ) : profile (‖w‖ ^ 2 - 1) = 0 ↔ ‖w‖ = 1 := by
    rw [profile_eq_zero_iff, sub_eq_zero, pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero]
  constructor
  · intro h0
    by_cases hy : ∃ i, y ∈ range (T i)
    · obtain ⟨i, ⟨t, w⟩, rfl⟩ := hy
      exact ⟨i, t, w, (h w).1 ((level_apply T i t w).symm.trans h0), rfl⟩
    · exact absurd ((level_of_notMem T (not_exists.1 hy)).symm.trans h0) one_ne_zero
  · rintro ⟨i, t, w, hw, rfl⟩
    exact (level_apply T i t w).trans ((h w).2 hw)

/-- The sign on a boundary torus. -/
theorem meridianSign_apply (i : Fin n) (t : ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    meridianSign T (T i (t, w)) = 2 * Real.sin t := by
  rw [meridianSign_tube, hw, one_pow, sub_self, profile_of_le zero_le_one, sub_zero, mul_one]

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- The profile of the distance to the core of a tube. -/
private theorem contDiff_profile_norm : ContDiff ℝ ∞ fun p : ℝ × ℂ => profile (‖p.2‖ ^ 2 - 1) :=
  contDiff_profile.comp ((contDiff_snd.norm_sq ℝ).sub contDiff_const)

private theorem profile_norm_eq_one {p : ℝ × ℂ} (hp : 2 ≤ ‖p.2‖) : profile (‖p.2‖ ^ 2 - 1) = 1 :=
  profile_of_two_le (by nlinarith)

/-- The level function is smooth. -/
theorem contMDiff_level : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (level T) :=
  contMDiff_const.add (contMDiff_spread T (contDiff_profile_norm.sub contDiff_const)
    (fun _ _ => rfl) fun _ hp => sub_eq_zero.2 (profile_norm_eq_one hp))

/-- The sign is smooth. -/
theorem contMDiff_meridianSign : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (meridianSign T) :=
  contMDiff_spread T ((contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst)).mul
    (contDiff_const.sub contDiff_profile_norm)) (fun t w => by simp only [Real.sin_add_two_pi])
      fun _ hp => by rw [profile_norm_eq_one hp, sub_self, mul_zero]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The derivative of a function in the directions of a tube. -/
private theorem mfderiv_mfderiv_tube {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : N → F} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ g) {G : ℝ × ℂ → F} {i : Fin n} {p : ℝ × ℂ}
    (h : g ∘ T i =ᶠ[𝓝 p] G) (u : ℝ × ℂ) :
    mfderiv (𝓡 3) 𝓘(ℝ, F) g (T i p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p u) = fderiv ℝ G p u := by
  rw [← mfderiv_eq_fderiv, ← h.mfderiv_eq]
  exact (congrArg (fun A : (ℝ × ℂ) →L[ℝ] F => A u) (mfderiv_comp p
    ((hg _).mdifferentiableAt (by simp)) ((T.contMDiff_self i p).mdifferentiableAt (by simp)))).symm

/-- The profile near a boundary torus. -/
private theorem eventually_profile_eq {t : ℝ} {w : ℂ} (hw : ‖w‖ = 1) :
    ∀ᶠ p : ℝ × ℂ in 𝓝 (t, w), profile (‖p.2‖ ^ 2 - 1) = ‖p.2‖ ^ 2 - 1 := by
  have h : ContinuousAt (fun p : ℝ × ℂ => ‖p.2‖ ^ 2 - 1) (t, w) := by fun_prop
  exact (h.eventually (Iio_mem_nhds (by simp [hw]))).mono fun p hp => profile_of_le hp.le

/-- The derivative of the square of the distance to the core of a tube. -/
private theorem hasFDerivAt_norm_sq (t : ℝ) (w : ℂ) : HasFDerivAt (fun p : ℝ × ℂ => ‖p.2‖ ^ 2)
    (2 • (innerSL ℝ w).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, w) :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := (t, w))).norm_sq

/-- The level function is regular at its zeros. -/
theorem mfderiv_level_ne_zero {y : N} (hy : level T y = 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (level T) y ≠ 0 := by
  obtain ⟨i, t, w, hw, rfl⟩ := (level_eq_zero_iff T y).1 hy
  have h1 := mfderiv_mfderiv_tube T (contMDiff_level T) (i := i) (p := (t, w))
    ((eventually_profile_eq hw).mono fun p hp => (level_apply T i p.1 p.2).trans hp) (0, w)
  rw [((hasFDerivAt_norm_sq t w).sub_const 1).fderiv] at h1
  intro h0
  rw [h0] at h1
  simp [hw] at h1
  exact two_ne_zero (α := ℝ) h1.symm

/-- **The sign is transverse to the boundary tori** where it is at most one. -/
theorem surjective_mfderiv_level {y : N} (hy : level T y = 0) (hs : |meridianSign T y| ≤ 1) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (level T x, meridianSign T x)) y) := by
  obtain ⟨i, t, w, hw, rfl⟩ := (level_eq_zero_iff T y).1 hy
  rw [meridianSign_apply T i t hw] at hs
  have ht : Real.cos t ≠ 0 := fun h => by
    have h1 := Real.sin_sq_add_cos_sq t
    have h2 := (sq_le_one_iff_abs_le_one _).2 hs
    rw [h] at h1
    nlinarith
  rintro ⟨a, b⟩
  have h1 := mfderiv_mfderiv_tube T ((contMDiff_level T).prodMk_space (contMDiff_meridianSign T))
    (G := fun p : ℝ × ℂ => (‖p.2‖ ^ 2 - 1, 2 * Real.sin p.1 * (2 - ‖p.2‖ ^ 2))) (i := i)
    (p := (t, w)) ((eventually_profile_eq hw).mono fun p hp => Prod.ext
      ((level_apply T i p.1 p.2).trans hp) ((meridianSign_tube T i p).trans (by rw [hp]; ring)))
    ((b + 2 * a * Real.sin t) / (2 * Real.cos t), (a / 2) • w)
  have h2 : HasFDerivAt (fun p : ℝ × ℂ => (‖p.2‖ ^ 2 - 1, 2 * Real.sin p.1 * (2 - ‖p.2‖ ^ 2))) _
      (t, w) := ((hasFDerivAt_norm_sq t w).sub_const 1).prodMk
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := (t, w))).sin.const_mul 2).mul
      ((hasFDerivAt_norm_sq t w).const_sub 2))
  rw [h2.fderiv] at h1
  have h3 : innerSL ℝ w ((a / 2) • w) = a / 2 := by
    rw [map_smul, innerSL_apply_apply, real_inner_self_eq_norm_sq, hw, one_pow, smul_eq_mul,
      mul_one]
  refine ⟨_, h1.trans ?_⟩
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply, neg_apply, hw, h3, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
    nsmul_eq_mul, Nat.cast_ofNat, one_pow]
  exact Prod.ext (by ring) (by field_simp; ring)

end FurtherProofs.TightWeb
