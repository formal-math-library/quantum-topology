/-
A constant disc of the plane that is not cut out transversally.
-/
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.Lemmas.HeegaardFloer.BigonModuli
import Canon.Lemmas.HeegaardFloer.FirstPower
import Canon.Lemmas.HeegaardFloer.StandardPath

/-!
# The rational points of a line

The rational points of the real axis have the tangent lines of the axis at the origin, so every
Whitney disc from there to itself, between them and the imaginary axis, has Maslov index zero.  But
no smooth path moves in them, so that the constant disc has no frame and is not cut out
transversally.

## Main results

* `FurtherTheory.RationalAxis.eq_zero_of_hasClassMaslovIndex`: the Maslov index is zero.
* `FurtherTheory.RationalAxis.exists_not_isTransverseClass`: the constant disc is not cut out
  transversally.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter Complex Metric HeegaardFloer PlaneModel ModelDisk

noncomputable section

namespace FurtherTheory.RationalAxis

/-- The rational points of the real axis. -/
abbrev rationalAxis : Fin 1 → Set ℂ := fun _ => {w | w.im = 0 ∧ w.re ∈ range ((↑) : ℚ → ℝ)}

/-- The imaginary axis. -/
abbrev imaginaryAxis : Fin 1 → Set ℂ := fun _ => {w | w.re = 0}

/-- The velocities of the rational points at the origin are the real numbers. -/
theorem isTangentVector_iff {τ : ℂ} :
    IsTangentVector (rationalAxis 0) 0 τ ↔ ∃ r : ℝ, τ = r * 1 := by
  refine ⟨fun h =>
    (isTangentVector_real_iff_exists rfl).1 (isTangentVector_mono (fun _ h => h.1) h), ?_⟩
  rintro ⟨r, rfl⟩
  have h : ∀ t : ℝ, ∃ q : ℚ, |(q : ℝ) - r * t| ≤ t ^ 2 := fun t => by
    rcases eq_or_ne t 0 with rfl | ht
    · exact ⟨0, by simp⟩
    · obtain ⟨q, h1, h2⟩ := exists_rat_btwn (lt_add_of_pos_right (r * t) (sq_pos_of_ne_zero ht))
      exact ⟨q, by rw [abs_of_pos (by linarith)]; linarith⟩
  choose q hq using h
  have h0 : (q 0 : ℝ) = 0 := by simpa using hq 0
  have hd : HasDerivAt (fun t => (q t : ℝ)) r 0 := by
    rw [hasDerivAt_iff_isLittleO]
    refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)).trans_isLittleO
      (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two |>.congr_right fun t => (sub_zero t).symm)
    rw [h0]
    simpa [mul_comm] using hq t
  refine isTangentVector_plane_iff.2 ⟨fun t => ((q t : ℝ) : ℂ), by simp [h0],
    fun t => ⟨ofReal_im _, q t, (ofReal_re _).symm⟩, hd.ofReal_comp.continuousAt, ?_⟩
  rw [mul_one]
  exact hd.ofReal_comp

/-- The corner at the origin is a right angle. -/
theorem isCornerAngle_iff_eq {Θ : ℝ} :
    IsCornerAngle (fun p : Fin 1 → ℂ => p) rationalAxis imaginaryAxis 0 Θ ↔ Θ = π / 2 := by
  rw [isCornerAngle_iff_of (A := rationalAxis 0) (B := imaginaryAxis 0) (va := 1) (vb := I)
    ⟨rfl, 0, by simp⟩ (fun τ => isTangentVector_iff)
    (fun τ => isTangentVector_imag_iff_exists rfl) (by simp), lineAngle_one_I]

variable {φ : WhitneyClass (torus.model (fun p : Fin 1 → ℂ => p) rationalAxis)
    (torus.model (fun p : Fin 1 → ℂ => p) imaginaryAxis) 0 0}

/-- Every disc from the origin to itself has Maslov index zero and no other. -/
theorem eq_zero_of_hasClassMaslovIndex {μ : ℤ}
    (h : HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) rationalAxis imaginaryAxis φ μ) : μ = 0 := by
  obtain ⟨U, hU, -, hμ⟩ := h
  rw [← planeDisk_eval U] at hU hμ
  have hW := isWhitneyDisk_planeDisk_iff.1 hU
  have h1 : (1 : ℂ) ^ 2 = Complex.exp (((0 : ℝ) : ℂ) * I) := by simp
  have h2 : I ^ 2 = Complex.exp ((π : ℂ) * I) := by simp
  have key := two_pi_mul_eq_of_hasMaslovIndex hμ (vα := fun _ => 1) (vβ := fun _ => I)
    (gα := fun _ => 0) (gβ := fun _ => π) (Θx := π / 2) (Θy := π / 2) continuousOn_const
    continuousOn_const
    (fun t ht => ⟨fun τ hτ => (isTangentVector_real_iff_exists (hW.2.2.1 (circlePt t)
      (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonneg_of_mem ht)).1).1
        (isTangentVector_mono (fun _ h => h.1) hτ), h1⟩)
    (fun t ht => ⟨fun τ hτ => (isTangentVector_imag_iff_exists (hW.2.2.2 (circlePt t)
      (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonpos_of_mem ht))).1 hτ, h2⟩)
    (fun Θ hΘ => isCornerAngle_iff_eq.1 hΘ) (fun Θ hΘ => isCornerAngle_iff_eq.1 hΘ)
  have : (2 * π) * (μ : ℝ) = 0 := by linarith
  exact_mod_cast (mul_eq_zero.1 this).resolve_left (by positivity)

/-- No smooth path moves in the rational points. -/
theorem eq_zero_of_mem_tangentVectors {p v : Fin 1 → ℂ}
    (hv : v ∈ tangentVectors (torus.model (fun p : Fin 1 → ℂ => p) rationalAxis) p) : v = 0 := by
  obtain ⟨c, hc, hr, -, rfl⟩ := hv
  have hmem : ∀ t, c t 0 ∈ rationalAxis 0 := fun t =>
    FirstPower.mem_torus_model_iff.1 (hr (mem_range_self t))
  have hsub : (range fun t => (c t 0).re).Subsingleton :=
    ((countable_range ((↑) : ℚ → ℝ)).mono (range_subset_iff.2 fun t =>
      (hmem t).2)).isTotallyDisconnected _ subset_rfl
        (isPreconnected_range (continuous_re.comp ((continuous_apply 0).comp hc.continuous)))
  have hconst : c = fun _ => c 0 := funext fun t => funext fun k => Subsingleton.elim 0 k ▸
    Complex.ext (hsub (mem_range_self t) (mem_range_self 0)) ((hmem t).1.trans (hmem 0).1.symm)
  rw [hconst, mfderiv_const]
  rfl

/-- **The constant disc at the origin is not cut out transversally**, though its Maslov index is
zero. -/
theorem exists_not_isTransverseClass :
    ∃ φ : WhitneyClass (torus.model (fun p : Fin 1 → ℂ => p) rationalAxis)
        (torus.model (fun p : Fin 1 → ℂ => p) imaginaryAxis) 0 0,
      HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) rationalAxis imaginaryAxis φ 0 ∧
      ¬ IsKnotFilteredComplex.IsTransverseClass (fun p : Fin 1 → ℂ => p) rationalAxis imaginaryAxis
        standardStructure φ := by
  have hA : (0 : Fin 1 → ℂ) ∈ torus.model (fun p : Fin 1 → ℂ => p) rationalAxis :=
    ⟨0, fun _ => ⟨rfl, 0, by simp⟩, rfl⟩
  have hB : (0 : Fin 1 → ℂ) ∈ torus.model (fun p : Fin 1 → ℂ => p) imaginaryAxis :=
    ⟨0, fun _ => rfl, rfl⟩
  have hW : IsWhitneyDisk (torus.model (fun p : Fin 1 → ℂ => p) rationalAxis)
      (torus.model (fun p : Fin 1 → ℂ => p) imaginaryAxis) 0 0
      (planeDisk (ContinuousMap.const _ 0)) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hA, fun _ _ _ => hB⟩
  refine ⟨Quot.mk _ ⟨_, hW⟩, ⟨_, hW, rfl, ?_⟩, fun h => ?_⟩
  · exact hasMaslovIndex_of (A := rationalAxis 0) (B := imaginaryAxis 0) (vα := fun _ => 1)
      (vβ := fun _ => I) (gα := fun _ => 0) (gβ := fun _ => π) (Θx := π / 2) (Θy := π / 2)
      continuousOn_const continuousOn_const
      (fun t _ => ⟨⟨rfl, 0, by simp⟩, isTangentVector_iff.2 ⟨1, by simp⟩, by simp⟩)
      (fun t _ => ⟨rfl, (isTangentVector_imag_iff_exists rfl).2 ⟨1, by simp⟩, by simp⟩)
      (isCornerAngle_iff_eq.2 rfl) (isCornerAngle_iff_eq.2 rfl) (by simp)
  · obtain ⟨r, hr, -⟩ := h _
      ⟨isAlmostComplexPath_standardStructure, hW, rfl, isHolomorphicDisk_constDisk _ _⟩
    have hp : ((1 : ℝ), (0 : ℝ)) ∈ strip := ⟨⟨zero_le_one, le_rfl⟩, trivial⟩
    have h1 := eq_zero_of_mem_tangentVectors ((hr.2.2.2.2.1 0).1.subset
      (mem_image_of_mem _ (show (fun _ => 1 : Fin 1 → ℂ) ∈ realVectors 1 from fun _ => rfl)))
    have h2 := DFunLike.congr_fun (hr.2.1 _ hp).2 (fun _ => (1 : ℂ))
    rw [ContinuousLinearMap.comp_apply, h1, map_zero] at h2
    exact zero_ne_one (congrFun h2 0)

end FurtherTheory.RationalAxis

end
