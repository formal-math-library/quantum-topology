/-
Paths of pairs of independent vectors of space.
-/
import Canon.Lemmas.Matrix.DetPosConnected
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.FrameLoops
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.SmoothFrames
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Paths of frames in space

Every pair of independent vectors of space is joined to the first two unit vectors by a smooth path
of such pairs.

## Main results

* `Canon.Skein.RibbonLevel.exists_framePath`
-/

open Set Matrix

noncomputable section

namespace Canon.Skein.RibbonLevel

/-- The determinant of two vectors and their cross product is positive if they are independent. -/
theorem det_crossProduct_pos {u v : Fin 3 → ℝ} (h : LinearIndependent ℝ ![u, v]) :
    0 < (Matrix.of ![u, v, u ⨯₃ v]).det := by
  have hne : u ⨯₃ v ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.2 h
  have e : (Matrix.of ![u, v, u ⨯₃ v]).det = (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) := by
    simp [Matrix.det_fin_three, cross_apply, dotProduct, Fin.sum_univ_three]
    ring
  rw [e]
  exact (Finset.sum_nonneg fun i _ => mul_self_nonneg _).lt_of_ne'
    fun h0 => hne (dotProduct_self_eq_zero.1 h0)

/-- **A smooth path of independent pairs** from a flat frame to a given one. -/
theorem exists_framePath {f : Point × Point} (hf : LinearIndependent ℝ ![f.1, f.2]) :
    ∃ F F' : ℝ → Point × Point, (∀ ρ, HasDerivAt F (F' ρ) ρ) ∧ Continuous F' ∧
      (∀ ρ ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![(F ρ).1, (F ρ).2]) ∧
      IsFlatFrame (F 0) ∧ F 1 = f := by
  have hf' : LinearIndependent ℝ ![f.1.ofLp, f.2.ofLp] := LinearIndependent.pair_iff.2
    fun s t h => LinearIndependent.pair_iff.1 hf s t (WithLp.ofLp_injective 2 h)
  obtain ⟨γ, hγ⟩ := (joinedIn_detPos_one (det_crossProduct_pos hf')).symm
  let R : Unit → ℝ → Point × Point := fun _ ρ =>
    (WithLp.toLp 2 (γ.extend ρ 0), WithLp.toLp 2 (γ.extend ρ 1))
  have hR : Continuous fun p : Unit × ℝ => R p.1 p.2 := by
    have h := γ.continuous_extend
    have h1 : ∀ i, Continuous fun p : Unit × ℝ => γ.extend p.2 i := fun i =>
      (continuous_apply i).comp (h.comp continuous_snd)
    exact ((PiLp.continuous_toLp 2 _).comp (h1 0)).prodMk ((PiLp.continuous_toLp 2 _).comp (h1 1))
  have hi : ∀ a, ∀ ρ ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![(R a ρ).1, (R a ρ).2] := by
    intro a ρ hρ
    have h1 : (γ.extend ρ).det ≠ 0 := by
      rw [γ.extend_apply hρ]
      exact (hγ ⟨ρ, hρ⟩).ne'
    have h2 := (Matrix.linearIndependent_rows_of_det_ne_zero h1).comp ![0, 1] (by decide)
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have h3 := Fintype.linearIndependent_iff.1 h2 ![s, t] (by
      simpa [Fin.sum_univ_two] using congrArg WithLp.ofLp h)
    exact ⟨h3 0, h3 1⟩
  obtain ⟨F, F', h1, h2, h3, h4, h5, -⟩ := exists_smooth_frames hR hi (w := fun _ => 0)
    continuous_const (fun _ => ⟨le_rfl, zero_le_one⟩) (f := fun _ => f) (f' := fun _ => 0)
    (fun ρ => hasDerivAt_const ρ f) continuous_const fun _ h => absurd rfl h
  refine ⟨F (), F' (), h1 (), h3.comp (Continuous.prodMk_right ()), h4 (), ?_, ?_⟩
  · refine ⟨1, 1, one_pos, one_pos, (h5 ()).1.trans ?_⟩
    simp only [R, γ.extend_zero]
    refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp [Matrix.one_apply]
  · refine (h5 ()).2.trans ?_
    simp only [R, γ.extend_one]
    rfl

end Canon.Skein.RibbonLevel
