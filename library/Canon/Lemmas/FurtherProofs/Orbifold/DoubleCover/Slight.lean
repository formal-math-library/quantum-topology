/-
The singular points of the 3-sphere with cone angle `π` along a link.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Quotient
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Zeros

/-!
# The singular points of the sphere

The sheets of the branched double cover of the 3-sphere meet at the zeros of the root, and the root
is not critical there.  So the singular points have codimension two.

## Main result

* `FurtherProofs.Orbifold.DoubleCover.isSlight_compl_regular`
-/

open scoped Manifold Quaternion
open Set

namespace FurtherProofs.Orbifold.DoubleCover

open OrbifoldSpace

variable {ζ : SimpleFunction}

/-- At its zeros the derivative of the root is onto. -/
theorem surjective_mfderiv_root {y : DoubleCover ζ} (h : y.root = 0) :
    Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) root y) := fun (z : ℂ) => by
  have h1 : IsTangent y 0 z := by simp [IsTangent, h]
  have h2 : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) root y =
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] ℂ).comp (ambient y) :=
    (((ContinuousLinearMap.snd ℝ ℍ[ℝ] ℂ).hasMFDerivAt (x := y.pair)).comp y
      (contMDiff_pair.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  exact ⟨tangent y 0 z, (congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℂ => L (tangent y 0 z))
    h2).trans (congrArg Prod.snd (ambient_tangent h1))⟩

/-- **The singular points** have codimension two. -/
theorem isSlight_compl_regular : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) (ConeSphere ζ)))ᶜ := by
  have h1 : (regular : Set (Cover (𝓡 3) (ConeSphere ζ)))ᶜ =
      (root ⁻¹' {0} : Set (DoubleCover ζ)) := by
    ext (y : DoubleCover ζ)
    refine Iff.trans ?_ neg_one_smul_eq_iff
    show ¬(∀ u : ℤˣ, u • y = y → u = 1) ↔ _
    refine ⟨fun h => ?_, fun h h' => absurd (h' (-1) h) (by decide)⟩
    push Not at h
    obtain ⟨u, hu, h2⟩ := h
    rwa [(Int.units_eq_one_or u).resolve_left h2] at hu
  rw [h1]
  exact isSlight_zeros (by simp) (by simp) (contMDiff_root.of_le (by simp))
    fun y hy => surjective_mfderiv_root hy

end FurtherProofs.Orbifold.DoubleCover
