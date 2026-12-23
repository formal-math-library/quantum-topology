/-
Multiplication of vector valued functions by a smooth family of matrices.
-/
import Canon.Lemmas.FieldTheory.BV.DiffOp.Calculus
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Multiplication by a smooth family of matrices

Multiplying by a smooth family of matrices, possibly not square, takes smooth maps to smooth maps
and is a differential operator of order zero.

## Main results

* `FurtherTheory.BV.contMDiff_mulVec`
* `FurtherTheory.BV.isDiffOpOfOrder_mulVec`
-/

open scoped Manifold ContDiff Matrix

noncomputable section

namespace FurtherTheory.BV

open BVTheory

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {N N' : ℕ} {A : M → Matrix (Fin N') (Fin N) ℝ}

/-- A smooth family of matrices takes smooth maps to smooth maps. -/
theorem contMDiff_mulVec (hA : ∀ a b, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => A x a b)
    {u : M → Fin N → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin N' → ℝ) ∞ fun x => A x *ᵥ u x :=
  contMDiff_pi_space.2 fun a => (contMDiff_finsetSum (t := Finset.univ) fun b _ =>
    (hA a b).mul (contMDiff_pi_space.1 hu b)).congr fun _ => rfl

/-- Multiplication by a smooth family of matrices has order zero. -/
theorem isDiffOpOfOrder_mulVec (hA : ∀ a b, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => A x a b) :
    IsDiffOpOfOrder (𝓡 n) 0 fun (u : M → Fin N → ℝ) x => A x *ᵥ u x where
  contMDiff_apply _ hu := contMDiff_mulVec hA hu
  map_add u v _ _ := funext fun x => Matrix.mulVec_add (A x) (u x) (v x)
  map_smul c u _ := funext fun x => Matrix.mulVec_smul (A x) c (u x)
  iteratedCommutator_eq_zero fs hl _ u _ := by
    obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hl
    funext x
    simp [iteratedCommutator, BVTheory.commutator, Matrix.mulVec_smul]

end FurtherTheory.BV

end
