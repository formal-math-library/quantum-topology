/-
The two coordinates of the torus.
-/
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.CrossedPair

/-!
# The coordinates of the torus

## Main results

* `FurtherProofs.PropertyP.isCrossedPair_torusPhase`
-/

open scoped Manifold ContDiff
open Set Manifold Function
open Manifold.FlatTorus (torusPhase proj)

noncomputable section

namespace FurtherProofs.PropertyP

/-- A coordinate of the torus as a map to the circle. -/
theorem torusPhase_single (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    torusPhase (Pi.single i 1) (proj x) = Complex.exp ((2 * Real.pi * x i : ℝ) * Complex.I) := by
  rw [Manifold.FlatTorus.torusPhase_proj]
  congr 1
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp
  ring

theorem torusPhase_single_eq_neg_one_iff (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    torusPhase (Pi.single i 1) (proj x) = -1 ↔ ∃ m : ℤ, x i = 1 / 2 + m := by
  have h1 (m : ℤ) : (2 * Real.pi * x i : ℝ) * Complex.I =
      Real.pi * Complex.I + m * (2 * Real.pi * Complex.I) ↔ x i = 1 / 2 + m := by
    rw [show (Real.pi * Complex.I + m * (2 * Real.pi * Complex.I) : ℂ) =
      (2 * Real.pi * (1 / 2 + m) : ℝ) * Complex.I by push_cast; ring,
      mul_left_inj' Complex.I_ne_zero, Complex.ofReal_inj, mul_right_inj' Real.two_pi_pos.ne']
  rw [torusPhase_single, ← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
  exact exists_congr h1

/-- **The coordinates of the torus** are both `-1` at one point only. -/
theorem isCrossedPair_torusPhase :
    IsCrossedPair (𝓡 2) (torusPhase (Pi.single (0 : Fin 2) 1))
      (torusPhase (Pi.single (1 : Fin 2) 1)) where
  contMDiff_left := (Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj _).2
    (Manifold.FlatTorus.contDiff_torusPhase _)
  norm_left := Manifold.FlatTorus.norm_torusPhase _
  contMDiff_right := (Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj _).2
    (Manifold.FlatTorus.contDiff_torusPhase _)
  norm_right := Manifold.FlatTorus.norm_torusPhase _
  exists_iff := by
    refine ⟨proj !₂[1 / 2, 1 / 2], fun r => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective r
      rw [torusPhase_single_eq_neg_one_iff, torusPhase_single_eq_neg_one_iff, eq_comm,
        Manifold.FlatTorus.proj_eq_proj_iff, Fin.forall_fin_two]
      simp only [sub_eq_iff_eq_add']
      rfl
    · have h1 (i : Fin 2) : HasFDerivAt (fun x => (torusPhase (Pi.single i 1) (proj x)).im)
          (-(2 * Real.pi) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
            !₂[1 / 2, 1 / 2] := by
        have h2 := (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
          (x := !₂[1 / 2, 1 / 2])).const_mul (2 * Real.pi)).sin
        have h3 : 2 * Real.pi * (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
            !₂[1 / 2, 1 / 2] = Real.pi := by
          fin_cases i <;> simp <;> ring
        simp only [torusPhase_single, Complex.exp_ofReal_mul_I_im]
        exact h2.congr_fderiv (by rw [h3, Real.cos_pi, smul_smul, neg_one_mul])
      intro b
      refine ⟨(!₂[b.1 / -(2 * Real.pi), b.2 / -(2 * Real.pi)] : EuclideanSpace ℝ (Fin 2)),
        (DFunLike.congr_fun ((Manifold.FlatTorus.mfderiv_proj_eq_fderiv _ _).trans
          ((h1 0).prodMk (h1 1)).fderiv) _).trans (Prod.ext ?_ ?_)⟩
      exacts [mul_div_cancel₀ _ (neg_ne_zero.2 Real.two_pi_pos.ne'),
        mul_div_cancel₀ _ (neg_ne_zero.2 Real.two_pi_pos.ne')]

end FurtherProofs.PropertyP
