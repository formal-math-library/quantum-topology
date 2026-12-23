/-
Framed manifolds with a long neck.
-/
import Canon.Lemmas.Manifold.FrameIdentification
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cut-offs on the halves of a neck

* `FurtherProofs.PropertyP.neckAngle`: the angle between the two halves of a neck.
* `FurtherProofs.PropertyP.neckLeft`: the cut-off on the left half.
* `FurtherProofs.PropertyP.neckRight`: the cut-off on the right half.
* `FurtherProofs.PropertyP.IsNeckTimeFunction`: the function `σ` extends the time on a neck or an
  end to the manifold.
* `FurtherProofs.PropertyP.IsNeckHalf.symm_smul`: the inverse of the identification respects the
  action.
* `FurtherProofs.PropertyP.IsLongNeck`: the framed manifold `M` has a neck of length `2 T`, and
  `L` and `R` are its halves with infinite ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The angle between the two halves of a neck. -/
def neckAngle (t : ℝ) : ℝ := Real.pi / 2 * Real.smoothTransition (t + 1 / 2)

/-- The cut-off on the left half. -/
def neckLeft (t : ℝ) : ℝ := Real.cos (neckAngle t)

/-- The cut-off on the right half. -/
def neckRight (t : ℝ) : ℝ := Real.sin (neckAngle t)

theorem contDiff_neckAngle : ContDiff ℝ ∞ neckAngle :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))

theorem contDiff_neckLeft : ContDiff ℝ ∞ neckLeft := Real.contDiff_cos.comp contDiff_neckAngle

theorem contDiff_neckRight : ContDiff ℝ ∞ neckRight := Real.contDiff_sin.comp contDiff_neckAngle

theorem neckAngle_eq_zero {t : ℝ} (h : t ≤ -1 / 2) : neckAngle t = 0 := by
  rw [neckAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem neckAngle_eq_pi_div_two {t : ℝ} (h : 1 / 2 ≤ t) : neckAngle t = Real.pi / 2 := by
  rw [neckAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem neckLeft_eq_zero {t : ℝ} (h : 1 / 2 ≤ t) : neckLeft t = 0 := by
  rw [neckLeft, neckAngle_eq_pi_div_two h, Real.cos_pi_div_two]

theorem neckLeft_eq_one {t : ℝ} (h : t ≤ -1 / 2) : neckLeft t = 1 := by
  rw [neckLeft, neckAngle_eq_zero h, Real.cos_zero]

theorem neckRight_eq_zero {t : ℝ} (h : t ≤ -1 / 2) : neckRight t = 0 := by
  rw [neckRight, neckAngle_eq_zero h, Real.sin_zero]

theorem neckRight_eq_one {t : ℝ} (h : 1 / 2 ≤ t) : neckRight t = 1 := by
  rw [neckRight, neckAngle_eq_pi_div_two h, Real.sin_pi_div_two]

theorem neckLeft_mul_self_add (t : ℝ) :
    neckLeft t * neckLeft t + neckRight t * neckRight t = 1 := by
  have h := Real.cos_sq_add_sin_sq (neckAngle t)
  rwa [sq, sq] at h

/-- The cut-offs of the halves have bounded slope. -/
theorem exists_abs_deriv_neck_le :
    ∃ D : ℝ, 0 < D ∧ ∀ t, |deriv neckLeft t| ≤ D ∧ |deriv neckRight t| ≤ D := by
  have h0 : ∀ {f : ℝ → ℝ} (a b : ℝ), (∀ t ≤ -1 / 2, f t = a) → (∀ t, 1 / 2 ≤ t → f t = b) →
      ∀ t ∉ Icc (-1 / 2 : ℝ) (1 / 2), deriv f t = 0 := fun {f} a b ha hb t ht => by
    rcases lt_or_ge t (-1 / 2) with h1 | h1
    · exact (show f =ᶠ[𝓝 t] fun _ => a by
        filter_upwards [Iio_mem_nhds h1] with s hs using ha s (le_of_lt hs)).deriv_eq.trans
        (deriv_const _ _)
    · have h2 : 1 / 2 < t := not_le.1 fun h2 => ht ⟨h1, h2⟩
      exact (show f =ᶠ[𝓝 t] fun _ => b by
        filter_upwards [Ioi_mem_nhds h2] with s hs using hb s (le_of_lt hs)).deriv_eq.trans
        (deriv_const _ _)
  obtain ⟨C, hC⟩ := (contDiff_neckLeft.continuous_deriv (by simp)).bounded_above_of_compact_support
    (HasCompactSupport.intro isCompact_Icc (h0 1 0 (fun t => neckLeft_eq_one)
      fun t => neckLeft_eq_zero))
  obtain ⟨D, hD⟩ := (contDiff_neckRight.continuous_deriv (by simp)).bounded_above_of_compact_support
    (HasCompactSupport.intro isCompact_Icc (h0 0 1 (fun t => neckRight_eq_zero)
      fun t => neckRight_eq_one))
  refine ⟨max 1 (max C D), lt_max_of_lt_left one_pos, fun t => ⟨?_, ?_⟩⟩
  · exact (hC t).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hD t).trans ((le_max_right _ _).trans (le_max_right _ _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L]
  {G : Type*} [Group G] [MulAction G M] [MulAction G L]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {e' : ι → (x : L) → TangentSpace I x}
  {j : OpenPartialHomeomorph L M} {s : L → ℝ} {σ : M → ℝ} {T : ℝ}

variable (G) in
/-- The function `σ` extends the time on a neck or an end to the manifold. -/
structure IsNeckTimeFunction (e : ι → (x : M) → TangentSpace I x) (σ : M → ℝ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ σ
  smul (g : G) (x : M) : σ (g • x) = σ x
  abs_frameDeriv_le (i : ι) (x : M) : |frameDeriv e i σ x| ≤ 1

variable (G) in
/-- The part `σ < T` of the framed manifold `M` is identified with the part `s < 2 T` of the
manifold `L` with an infinite end. -/
structure IsNeckHalf (e' : ι → (x : L) → TangentSpace I x) (e : ι → (x : M) → TangentSpace I x)
    (j : OpenPartialHomeomorph L M) (s : L → ℝ) (σ : M → ℝ) (T : ℝ) : Prop where
  identification : IsFrameIdentification e' e j
  source_eq : j.source = {x | s x < 2 * T}
  target_eq : j.target = {y | σ y < T}
  apply_eq (x : L) : s x < 2 * T → σ (j x) = s x - T
  map_smul (g : G) (x : L) : s x < 2 * T → j (g • x) = g • j x

/-- The inverse of the identification respects the action. -/
theorem IsNeckHalf.symm_smul (h : IsNeckHalf G e' e j s σ T) (hs : IsNeckTimeFunction G e' s)
    (g : G) {y : M} (hy : σ y < T) : j.symm (g • y) = g • j.symm y := by
  have h1 : y ∈ j.target := by rwa [h.target_eq]
  have h2 : s (j.symm y) < 2 * T := by simpa [h.source_eq] using j.map_target h1
  have h3 : g • j.symm y ∈ j.source := by
    rw [h.source_eq]
    show s (g • j.symm y) < 2 * T
    rwa [hs.smul]
  rw [← j.left_inv h3, h.map_smul g _ h2, j.right_inv h1]

variable (G) in
/-- The framed manifold `M` has a neck of length `2 T`, and `L` and `R` are its halves with infinite
ends. -/
structure IsLongNeck {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [MulAction G R]
    (e' : ι → (x : L) → TangentSpace I x) (e'' : ι → (x : R) → TangentSpace I x)
    (e : ι → (x : M) → TangentSpace I x) (i : OpenPartialHomeomorph L M)
    (k : OpenPartialHomeomorph R M) (s : L → ℝ) (s' : R → ℝ) (σ : M → ℝ) (T : ℝ) : Prop where
  left : IsNeckHalf G e' e i s σ T
  right : IsNeckHalf G e'' e k s' (fun y => -σ y) T
  time : IsNeckTimeFunction G e σ
  time_left : IsNeckTimeFunction G e' s
  time_right : IsNeckTimeFunction G e'' s'

end FurtherProofs.PropertyP
