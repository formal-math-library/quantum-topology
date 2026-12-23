/-
The rim of the column level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Coordinates

/-!
# The rim of the column level

The level lies over the closed disc of radius one half, and over its rim it is one circle.

## Main results

* `HandleCalculus.Calculus.IsColumnLevel.exists_rim`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology Real
open Canon (ClosedOrientedManifold SphereThree)
open Kirby (secondCoord firstCoord)
open Kirby.Straightening (join)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k n : ℕ} {c : Fin n → ℂ} {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4}
  {A : E4 ≃ₗᵢ[ℝ] E4} {ψ : SphereThree → Y.carrier} {σ : Fin n → ℝ × ℂ → Y.carrier}
  {α β m : ℝ → ℝ}

namespace IsColumnLevel

variable (h : IsColumnLevel k c Y j A ψ σ α β m)

include h

/-- Over the rim the first coordinate vanishes. -/
theorem firstCoord_eq_zero_of_norm_eq {y : Y.carrier} (hy : ‖secondCoord (j y)‖ = 1 / 2) :
    firstCoord (j y) = 0 := by
  have h0 : columnCut k c (j y) = 0 := h.isLevelCopy.2.2.1.subset (mem_range_self y)
  have h1 := (h.cutData.norm_le_of_le (p := j y) h0.le).1
  have h2 := Kirby.Straightening.norm_sq_eq (j y)
  refine norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _))
  nlinarith [norm_nonneg (j y), norm_nonneg (firstCoord (j y))]

/-- **Over the rim lies one circle.** -/
theorem exists_rim : ∃ δ : ℝ → Y.carrier, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ δ ∧ Periodic δ (2 * π) ∧
    (∀ t, firstCoord (j (δ t)) = 0) ∧ ∀ y, ‖secondCoord (j y)‖ = 1 / 2 → ∃ t, y = δ t := by
  have : Nonempty Y.carrier := ⟨ψ SphereThree.northPole⟩
  set F : ℝ → E4 := fun t => join 0 ((1 / 2 : ℝ) • (Circle.exp t : ℂ))
  have hF : ContDiff ℝ ∞ F :=
    Kirby.Straightening.contDiff_join.comp
      (contDiff_const.prodMk (Cerf.contDiff_circleExp.const_smul _))
  have hmem : ∀ t, F t ∈ (columnNode k c).level := fun t => by
    show columnCut k c (F t) = 0
    rw [columnCut, HollowCut.cutFun, Kirby.Straightening.secondCoord_join, norm_smul,
      Circle.norm_coe]
    norm_num [F, join]
  refine ⟨invFun j ∘ F, contMDiffOn_univ.1 (h.isLevelCopy.contMDiffOn_invFun
    (isRegular_cut h.cutData) hF.contMDiff.contMDiffOn fun t _ => hmem t),
    fun t => congrArg (invFun j) (by
      simp only [F]
      rw [Circle.exp_add, Circle.exp_two_pi, mul_one]), fun t => by
      rw [show j ((invFun j ∘ F) t) = F t from h.isLevelCopy.apply_invFun (hmem t)]
      exact Kirby.Straightening.firstCoord_join .., fun y hy => ⟨(secondCoord (j y)).arg, ?_⟩⟩
  show y = invFun j (F _)
  rw [show F (secondCoord (j y)).arg = j y from ?_, leftInverse_invFun h.isLevelCopy.2.1.injective]
  conv_rhs => rw [← Kirby.Straightening.join_coords (j y)]
  simp only [F, h.firstCoord_eq_zero_of_norm_eq hy, Circle.coe_exp, Complex.real_smul]
  rw [← hy, Complex.norm_mul_exp_arg_mul_I]

end IsColumnLevel

end HandleCalculus.Calculus

end
