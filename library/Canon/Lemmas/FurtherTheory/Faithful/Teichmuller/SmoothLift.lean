/-
Smooth families in PSL₂(ℝ) lift to SL₂(ℝ), and surface relations are constant along them.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.SmoothClass
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Orientation
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smooth lifts to `SL₂(ℝ)`

A smooth family of classes in `PSL₂(ℝ)` over a normed space is that of a smooth family of matrices
of determinant one.

## Main statements

* `FurtherTheory.Faithful.SmoothClassOn.exists_specialLinear`
-/

open Matrix FockGoncharov GarsideBaxter.HigherTeichmuller
open scoped ContDiff MatrixGroups

namespace FurtherTheory.Faithful

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Smooth families in `PSL₂(ℝ)` lift to `SL₂(ℝ)`.** -/
theorem SmoothClassOn.exists_specialLinear {f : E → PSL(2, ℝ)}
    (h : SmoothClassOn Set.univ Set.univ fun y => (pslToPGL (f y) : PGL(2, ℝ))) :
    ∃ A : E → SL(2, ℝ), (∀ i j, ContDiff ℝ ∞ fun y => (A y).1 i j) ∧
      ∀ y, (A y : PSL(2, ℝ)) = f y := by
  obtain ⟨F, hF⟩ := h
  have hs : ∀ i j, ContDiff ℝ ∞ fun y => (F y : Matrix (Fin 2) (Fin 2) ℝ) i j := fun i j =>
    contDiff_iff_contDiffAt.2 fun y => (hF y trivial).1 i j
  have hf : ∀ y, ((F y : GL (Fin 2) ℝ) : RealPGL 2) = pslToPGL (f y) := fun y =>
    (hF y trivial).2.self_of_nhdsWithin trivial
  have hdet : ∀ y, 0 < (F y : Matrix (Fin 2) (Fin 2) ℝ).det := fun y => by
    have h1 := (mem_range_pslToPGL_iff _).1 ⟨f y, (hf y).symm⟩
    rw [pglDetSign_mk] at h1
    by_contra h2
    rw [if_neg h2] at h1
    exact absurd h1 (by decide)
  have hd : ContDiff ℝ ∞ fun y => (√(F y : Matrix (Fin 2) (Fin 2) ℝ).det)⁻¹ := by
    refine ContDiff.inv (ContDiff.sqrt ?_ fun y => (hdet y).ne') fun y =>
      (Real.sqrt_pos.2 (hdet y)).ne'
    simp only [det_fin_two]
    exact ((hs 0 0).mul (hs 1 1)).sub ((hs 0 1).mul (hs 1 0))
  refine ⟨fun y => ⟨(√(F y : Matrix (Fin 2) (Fin 2) ℝ).det)⁻¹ • (F y : Matrix _ _ ℝ), ?_⟩,
    fun i j => hd.mul (hs i j), fun y => pslToPGL_continuous_injective.2 ?_⟩
  · rw [det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt (hdet y).le, inv_mul_cancel₀ (hdet y).ne']
  · rw [← hf y]
    refine ProjGenLinGroup.mk_eq_mk_iff.2 ⟨Units.mk0 _ (Real.sqrt_pos.2 (hdet y)).ne', ?_⟩
    refine Units.ext (Matrix.ext fun i j => ?_)
    rw [Units.val_mul, GeneralLinearGroup.coe_scalar, scalar_apply, mul_diagonal, mul_comm]
    exact mul_inv_cancel_left₀ (Real.sqrt_pos.2 (hdet y)).ne' _

end FurtherTheory.Faithful
