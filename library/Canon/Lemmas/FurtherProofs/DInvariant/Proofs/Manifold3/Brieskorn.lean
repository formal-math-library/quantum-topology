import Canon.Manifold3.Brieskorn
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Brieskorn links are oriented smooth manifolds

For positive exponents the two equations `‖z‖² = 1` and `∑ zᵢ^pᵢ = 0` are independent at all of
their common zeros, so the link is a compact smooth 3-manifold; the form
`v ↦ (ω ∧ ω) (w, v₀, v₁, v₂) / 2`, with `w` the outward vector, vanishes nowhere on it and gives
its orientation.
-/

open scoped Manifold ContDiff

open Module Complex

noncomputable section

namespace FurtherProofs.DInvariant.Manifold3

open _root_.Manifold3

/-- Real multiples pass through the Hermitian product of `ℂ³` in the second variable. -/
theorem im_inner_real_smul_right (c : ℝ) (x y : EuclideanSpace ℂ (Fin 3)) :
    (inner ℂ x (c • y)).im = c * (inner ℂ x y).im := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
  simp

/-- Real multiples pass through the Hermitian product of `ℂ³` in the first variable. -/
theorem im_inner_real_smul_left (c : ℝ) (x y : EuclideanSpace ℂ (Fin 3)) :
    (inner ℂ (c • x) y).im = c * (inner ℂ x y).im := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left]
  simp

/-- The imaginary part of the Hermitian product is alternating. -/
theorem im_inner_swap (x y : EuclideanSpace ℂ (Fin 3)) :
    (inner ℂ x y).im = -(inner ℂ y x).im := by
  have h := congrArg Complex.im (inner_conj_symm x y)
  simp only [conj_im] at h
  linarith

/-- The square of the Kähler form of `ℂ³` as a real alternating 4-form. -/
def kahlerForm : EuclideanSpace ℂ (Fin 3) [⋀^Fin 4]→ₗ[ℝ] ℝ where
  toFun := kahlerSquare
  map_update_add' m i x y := by
    fin_cases i <;>
      simp [kahlerSquare, Fin.ext_iff, inner_add_left, inner_add_right] <;>
      ring
  map_update_smul' m i c x := by
    fin_cases i <;>
      simp [kahlerSquare, Fin.ext_iff, im_inner_real_smul_left,
        im_inner_real_smul_right] <;> ring
  map_eq_zero_of_eq' v i j h hne := by
    have h0 : ∀ x : EuclideanSpace ℂ (Fin 3), (inner ℂ x x).im = 0 := fun x => by
      simpa using inner_self_im (𝕜 := ℂ) x
    fin_cases i <;> fin_cases j <;> simp_all [kahlerSquare] <;>
      first
        | ring1
        | (simp only [im_inner_swap (v 1) (v 0), im_inner_swap (v 2) (v 0),
            im_inner_swap (v 2) (v 1), im_inner_swap (v 3) (v 1), im_inner_swap (v 3) (v 2)]
           ring1)

end FurtherProofs.DInvariant.Manifold3
