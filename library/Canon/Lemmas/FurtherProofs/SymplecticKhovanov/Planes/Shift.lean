/-
The shift of the planes is smooth and invertible.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Setting

/-!
# The shift of the planes

The shift along the diagonals of the planes depends smoothly on the time, and the shift by `-r` is
the inverse of the shift by `r`.

## Main results

* `SymplecticKhovanov.contDiff_diagonalShift`, `SymplecticKhovanov.diagonalShift_neg_diagonalShift`:
  in one plane.
* `SymplecticKhovanov.contMDiff_shiftPlanes`, `SymplecticKhovanov.shiftPlanes_neg_shiftPlanes`: in
  the product of a manifold with planes.
-/

open Function SeidelSmith
open scoped Manifold ContDiff

namespace SymplecticKhovanov

/-- The shift of a plane depends smoothly on the time and the point. -/
theorem contDiff_diagonalShift : ContDiff ℝ ∞ fun q : ℝ × ℂ => diagonalShift q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.re - q.2.im :=
    (Complex.reCLM.contDiff.comp contDiff_snd).sub (Complex.imCLM.contDiff.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℂ =>
      q.1 * Real.smoothTransition (9 - (q.2.re - q.2.im) ^ 2) :=
    contDiff_fst.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub (h1.pow 2)))
  exact contDiff_snd.sub ((Complex.ofRealCLM.contDiff.comp h2).mul contDiff_const)

/-- The shift by `-r` is the inverse of the shift by `r`. -/
theorem diagonalShift_neg_diagonalShift (r : ℝ) (ζ : ℂ) :
    diagonalShift (-r) (diagonalShift r ζ) = ζ := by
  have h : (diagonalShift r ζ).re - (diagonalShift r ζ).im = ζ.re - ζ.im := by
    rw [re_diagonalShift, im_diagonalShift, sub_sub_sub_cancel_right]
  rw [diagonalShift, h, diagonalShift]
  push_cast
  ring

variable {d N : ℕ} {M : Type*}

/-- The shift by `-r` in all planes is the inverse of the shift by `r`. -/
theorem shiftPlanes_neg_shiftPlanes (r : ℝ) (p : M × (Fin N → ℂ)) :
    shiftPlanes (-r) (shiftPlanes r p) = p :=
  Prod.ext rfl (funext fun k => diagonalShift_neg_diagonalShift r (p.2 k))

attribute [local instance] instChartedSpaceJoined

/-- The shift depends smoothly on the time and the point. -/
theorem contMDiff_shiftPlanes [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (d + N) → ℂ)) 𝓘(ℝ, Fin (d + N) → ℂ) ∞
      (uncurry (shiftPlanes : ℝ → M × (Fin N → ℂ) → M × (Fin N → ℂ))) := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (d + N) → ℂ)) (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, Fin N → ℂ)) ∞
      fun q : ℝ × (M × (Fin N → ℂ)) => q.2 := contMDiff_ofJoined.comp contMDiff_snd
  have h1 : ContDiff ℝ ∞ fun q : ℝ × (Fin N → ℂ) => fun k => diagonalShift q.1 (q.2 k) :=
    contDiff_pi.2 fun k => contDiff_diagonalShift.comp
      (contDiff_fst.prodMk ((contDiff_apply ℝ ℂ k).comp contDiff_snd))
  have h2 := h1.contMDiff.comp ((contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, Fin (d + N) → ℂ))
    (M := ℝ) (N := M × (Fin N → ℂ))).prodMk_space (contMDiff_snd.comp h))
  exact contMDiff_toJoined.comp ((contMDiff_fst.comp h).prodMk h2)

end SymplecticKhovanov
