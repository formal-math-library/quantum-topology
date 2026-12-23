/-
Frames of two lines over the chart of a small Seifert manifold.
-/
import Canon.Lemmas.Manifold3.SeifertBlocks.CuspModel
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Pairs of lines in the frame of the chart

The chart of Seifert blocks is `ℝ × (ℂ ∖ {0, 1})`, periodic in the first coordinate, with the
cusps at `∞`, `0` and `1`; the solid tori `(t, w)`, `w = exp (u + θ I)`, sit at the cusps by
`φ = α θ + a t` and the cusp coordinate `exp (β u - (β θ + b t) I)`. A frame of two lines with the
integers `n i j` is a periodic map of the chart to `U(2)` that, times the phase `exp (n i j θ I)`
in the slot `j`, extends smoothly over the core of the `i`-th solid torus. Periodic phases and
unitary maps of the plane that are constant permutations near the cusps take frames to frames: the
first add multiples of `α` to the integers, the second exchange the lines at single cusps.

## Main definitions and results

* `Gauge.SeifertFlow.phase`: the diagonal unitary matrices.
* `Gauge.SeifertFlow.IsPantsFrame`: the frames.
* `Gauge.SeifertFlow.IsPantsFrame.one`, `mul_phase`, `mul_plane`: the moves.
-/

open Set Metric Manifold3.SeifertBlocks
open scoped ContDiff Matrix Matrix.Norms.L2Operator

noncomputable section

namespace Gauge.SeifertFlow

/-- The diagonal matrix with the angles `x`. -/
def phase (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun j => Complex.exp (x j * Complex.I)

/-- The phase of the zero angles. -/
@[simp]
theorem phase_zero : phase 0 = 1 := by
  simp [phase]

/-- The phases multiply as the angles add. -/
theorem phase_add (x y : Fin 2 → ℝ) : phase (x + y) = phase x * phase y := by
  simp [phase, Matrix.diagonal_mul_diagonal, ← Complex.exp_add, add_mul]

/-- The phases are unitary. -/
theorem phase_mem_unitaryGroup (x : Fin 2 → ℝ) : phase x ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, phase,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext j
  rw [Pi.star_apply, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp

/-- The phases depend smoothly on the angles. -/
theorem contDiff_phase : ContDiff ℝ ∞ phase :=
  (LinearMap.toContinuousLinearMap
    (Matrix.diagonalLinearMap (Fin 2) ℝ ℂ)).contDiff.comp (contDiff_pi.2 fun j =>
      ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ j)).mul contDiff_const).cexp)

/-- Angles that differ by whole turns have the same phase. -/
theorem phase_add_two_pi (x : Fin 2 → ℝ) (k : Fin 2 → ℤ) :
    phase (x + fun j => k j * (2 * Real.pi)) = phase x := by
  simp only [phase, Pi.add_apply]
  congr 1
  funext j
  rw [Complex.ofReal_add, add_mul, Complex.exp_add,
    show (((k j : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
      (k j : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- A permutation matrix carries phases to permuted phases. -/
theorem phase_mul_permMatrix (x : Fin 2 → ℝ) (σ : Equiv.Perm (Fin 2)) :
    phase x * σ.permMatrix ℂ = σ.permMatrix ℂ * phase (x ∘ σ.symm) := by
  rw [phase, phase, PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul]
  ext i j
  by_cases h : i = σ.symm j
  · subst h; simp
  · simp [Matrix.diagonal_apply, h]
    exact fun h' => absurd (σ.eq_symm_apply.2 h') h

/-- The cusp coordinate has the absolute value of the coordinate. -/
theorem cuspRadius_cusp (i : Fin 3) (ξ : ℂ) : cuspRadius i (cusp i ξ) = ‖ξ‖ := by
  fin_cases i <;> simp [cuspRadius, cusp] <;> ring

/-- The points near a cusp lie in the chart. -/
theorem cusp_ne {ξ : ℂ} (h0 : ξ ≠ 0) (h1 : ‖ξ‖ < 1) (i : Fin 3) :
    cusp i ξ ≠ 0 ∧ cusp i ξ ≠ 1 := by
  have h4 : ‖ξ‖ < ‖(4 : ℂ)‖ := by norm_num; linarith
  fin_cases i
  · refine ⟨by simp [cusp, h0], fun h => ?_⟩
    simp [cusp, div_eq_one_iff_eq h0] at h
    exact h4.ne (by rw [h])
  · refine ⟨by simp [cusp, h0], fun h => h4.ne ?_⟩
    simp [cusp, div_eq_one_iff_eq] at h
    rw [h]
  · refine ⟨fun h => h4.ne ?_, fun h => h0 (by simpa [cusp] using h)⟩
    simp [cusp] at h
    rw [show ξ = -4 by linear_combination 4 * h, norm_neg]

/-- The cusp coordinate of the point with the parameters `u`, `θ`, `t` of a solid torus. -/
def torusCusp (β b : Fin 3 → ℤ) (i : Fin 3) (t u θ : ℝ) : ℂ :=
  Complex.exp ((β i * u : ℝ) - ((β i * θ + b i * t : ℝ) : ℂ) * Complex.I)

/-- The absolute value of the cusp coordinate. -/
theorem norm_torusCusp (β b : Fin 3 → ℤ) (i : Fin 3) (t u θ : ℝ) :
    ‖torusCusp β b i t u θ‖ = Real.exp (β i * u) := by
  simp [torusCusp, Complex.norm_exp]

/-- Points of a solid torus within a radius below one lie within it in the cusp coordinate. -/
theorem norm_torusCusp_lt {β : Fin 3 → ℤ} (hβ : ∀ i, 1 ≤ β i) (b : Fin 3 → ℤ) (i : Fin 3)
    (t : ℝ) {u : ℝ} (θ : ℝ) {r : ℝ} (hr : r ≤ 1) (hu : Real.exp u < r) :
    ‖torusCusp β b i t u θ‖ < r := by
  rw [norm_torusCusp]
  refine lt_of_le_of_lt (Real.exp_le_exp.2 ?_) hu
  have h1 : (1 : ℝ) ≤ β i := by exact_mod_cast hβ i
  have hu0 : u < 0 := Real.exp_lt_one_iff.1 (hu.trans_le hr)
  nlinarith

/-- A frame of two lines with the integers `n`: a periodic smooth unitary map of the chart which,
times the phase `n i j θ` in the slot `j`, extends smoothly over the core of the `i`-th torus. -/
structure IsPantsFrame (α β a b : Fin 3 → ℤ) (n : Fin 3 → Fin 2 → ℤ)
    (g : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  /-- The frame is smooth on the chart. -/
  contDiffOn : ContDiffOn ℝ ∞ g (univ ×ˢ {0, 1}ᶜ)
  /-- The frame is periodic along the fibre. -/
  periodic : ∀ φ z, z ∈ ({0, 1} : Set ℂ)ᶜ → g (φ + 2 * Real.pi, z) = g (φ, z)
  /-- The frame is unitary. -/
  mem_unitaryGroup : ∀ φ z, z ∈ ({0, 1} : Set ℂ)ᶜ → g (φ, z) ∈ Matrix.unitaryGroup (Fin 2) ℂ
  /-- The frame times the phases of the lines extends over the cores. -/
  nearCusp : ∀ i, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∃ K : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ,
    ContDiffOn ℝ ∞ K (univ ×ˢ ball 0 r) ∧ ∀ t u θ : ℝ, Real.exp u < r →
      g ((α i : ℝ) * θ + (a i : ℝ) * t, cusp i (torusCusp β b i t u θ)) =
        K (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) * phase fun j => -(n i j : ℝ) * θ

variable {α β a b : Fin 3 → ℤ} {n : Fin 3 → Fin 2 → ℤ} {g : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-- The constant frame is a frame of two trivial lines. -/
theorem IsPantsFrame.one : IsPantsFrame α β a b 0 fun _ => 1 where
  contDiffOn := contDiffOn_const
  periodic _ _ _ := rfl
  mem_unitaryGroup _ _ _ := one_mem _
  nearCusp _ := ⟨1, one_pos, le_rfl, fun _ => 1, contDiffOn_const, fun t u θ _ => by
    simp [show (fun _ : Fin 2 => (0 : ℝ)) = 0 from rfl]⟩

/-- **Shifts.** A periodic phase along the fibre takes a frame of the lines `n` to one of
`n - k α`. -/
theorem IsPantsFrame.mul_phase (h : IsPantsFrame α β a b n g) (k : Fin 2 → ℤ) :
    IsPantsFrame α β a b (fun i j => n i j - k j * α i)
      fun p => g p * phase fun j => (k j : ℝ) * p.1 where
  contDiffOn := h.contDiffOn.mul ((contDiff_phase.comp
    (contDiff_pi.2 fun j => contDiff_const.mul contDiff_fst)).contDiffOn)
  periodic φ z hz := by
    simp only [h.periodic φ z hz]
    rw [← phase_add_two_pi (fun j => (k j : ℝ) * φ) k]
    congr 2
    funext j
    simp [mul_add]
  mem_unitaryGroup φ z hz := mul_mem (h.mem_unitaryGroup φ z hz) (phase_mem_unitaryGroup _)
  nearCusp i := by
    obtain ⟨r, hr, hr1, K, hK, hgK⟩ := h.nearCusp i
    refine ⟨r, hr, hr1, fun q => K q * phase fun j => ((k j * a i : ℤ) : ℝ) * q.1,
      hK.mul ((contDiff_phase.comp
        (contDiff_pi.2 fun j => contDiff_const.mul contDiff_fst)).contDiffOn), fun t u θ hu => ?_⟩
    simp only [hgK t u θ hu, mul_assoc, ← phase_add]
    congr 2
    funext j
    simp only [Pi.add_apply]
    push_cast
    ring

/-- **Exchanges.** A smooth unitary map of the plane which is a constant permutation near every
cusp takes frames to frames, exchanging the lines at the cusps. -/
theorem IsPantsFrame.mul_plane (h : IsPantsFrame α β a b n g) (hβ : ∀ i, 1 ≤ β i)
    {S : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hS : ContDiffOn ℝ ∞ S {0, 1}ᶜ)
    (hu : ∀ z ∈ ({0, 1} : Set ℂ)ᶜ, S z ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (σ : Fin 3 → Equiv.Perm (Fin 2))
    (hσ : ∀ i, ∃ r : ℝ, 0 < r ∧ ∀ ξ, ξ ≠ 0 → ‖ξ‖ < r → S (cusp i ξ) = (σ i).permMatrix ℂ) :
    IsPantsFrame α β a b (fun i => n i ∘ (σ i).symm) fun p => g p * S p.2 where
  contDiffOn := h.contDiffOn.mul (hS.comp contDiff_snd.contDiffOn fun _ hp => hp.2)
  periodic φ z hz := by simp only [h.periodic φ z hz]
  mem_unitaryGroup φ z hz := mul_mem (h.mem_unitaryGroup φ z hz) (hu z hz)
  nearCusp i := by
    obtain ⟨r, hr, hr1, K, hK, hgK⟩ := h.nearCusp i
    obtain ⟨s, hs, hSs⟩ := hσ i
    refine ⟨min r s, lt_min hr hs, (min_le_left _ _).trans hr1,
      fun q => K q * (σ i).permMatrix ℂ,
      (hK.mono (prod_mono le_rfl (ball_subset_ball (min_le_left _ _)))).mul contDiffOn_const,
      fun t u θ hu' => ?_⟩
    have hξ : ‖torusCusp β b i t u θ‖ < min r s :=
      norm_torusCusp_lt hβ b i t θ ((min_le_left _ _).trans hr1) hu'
    have hne : torusCusp β b i t u θ ≠ 0 := Complex.exp_ne_zero _
    rw [hgK t u θ (hu'.trans_le (min_le_left _ _)),
      hSs _ hne (hξ.trans_le (min_le_right _ _)), mul_assoc, phase_mul_permMatrix, mul_assoc]
    rfl

end Gauge.SeifertFlow

end
