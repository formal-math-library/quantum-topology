/-
The exchange of the sheets of the double cover keeps the metric.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Metric
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Quotient

/-!
# The exchange of the sheets

## Main result

* `FurtherProofs.Orbifold.ConeMetric.mfderiv_smul_frame`: the exchange of the sheets keeps the
  orthonormal frame.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Module SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold

variable {ζ : SimpleFunction} {y : DoubleCover ζ}

namespace DoubleCover

theorem isTangent_smul {c : Fin 3 → ℝ} {z : ℂ} (h : IsTangent y c z) (u : ℤˣ) :
    IsTangent (u • y) c ((u : ℤ) • z) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · simpa [IsTangent, root_smul, point_smul] using h

/-- The derivative of the exchange of the sheets. -/
theorem mfderiv_smul_tangent {c : Fin 3 → ℝ} {z : ℂ} (h : IsTangent y c z) (u : ℤˣ) :
    mfderiv (𝓡 3) (𝓡 3) (u • · : DoubleCover ζ → DoubleCover ζ) y (tangent y c z) =
      tangent (u • y) c ((u : ℤ) • z) := by
  refine injective_ambient (u • y) ?_
  rw [ambient_tangent (isTangent_smul h u)]
  let L : ℍ[ℝ] × ℂ →L[ℝ] ℍ[ℝ] × ℂ :=
    (ContinuousLinearMap.id ℝ ℍ[ℝ]).prodMap ((u : ℤ) • ContinuousLinearMap.id ℝ ℂ)
  have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × ℂ) (pair ∘ (u • · : DoubleCover ζ → DoubleCover ζ)) y
      (L.comp (ambient y)) :=
    (L.hasMFDerivAt (x := y.pair)).comp y
      (contMDiff_pair.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × ℂ) (pair ∘ (u • · : DoubleCover ζ → DoubleCover ζ)) y
      ((ambient (u • y)).comp (mfderiv (𝓡 3) (𝓡 3) (u • ·) y)) :=
    (contMDiff_pair.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp y
      ((contMDiff_smul u).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := congrArg (fun A : TangentSpace (𝓡 3) y →L[ℝ] ℍ[ℝ] × ℂ => A (tangent y c z))
    (hasMFDerivAt_unique h2 h1)
  refine h3.trans ((congrArg L (ambient_tangent h)).trans ?_)
  rfl

end DoubleCover

namespace ConeMetric

variable (g : ConeMetric ζ)

open DoubleCover

/-- **The exchange of the sheets keeps the frame** which is that of the 3-sphere. -/
theorem mfderiv_smul_frame (u : ℤˣ) (h : y.root ≠ 0) (i : Fin 3) :
    mfderiv (𝓡 3) (𝓡 3) (u • · : DoubleCover ζ → DoubleCover ζ) y
      (((frames ζ).toFrameCover g.metric).frame (leftInvariant ζ) i y) =
        ((frames ζ).toFrameCover g.metric).frame (leftInvariant ζ) i (u • y) := by
  have h1 : (u • y).root ≠ 0 := by
    rw [root_smul]
    rcases Int.units_eq_one_or u with rfl | rfl <;> simpa
  have h2 (j : Fin 3) : (u : ℤ) • rootPart y true j = rootPart (u • y) true j := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · show ((-1 : ℤˣ) : ℤ) • (frameDeriv j ζ.toFun y.point / (2 * y.root)) =
        frameDeriv j ζ.toFun y.point / (2 * ((-1 : ℤˣ) : ℤ) • y.root)
      simp [div_neg]
  have h3 (j : Fin 3) : mfderiv (𝓡 3) (𝓡 3) (u • · : DoubleCover ζ → DoubleCover ζ) y
      ((frames ζ).frame (leftInvariant ζ) j y) = (frames ζ).frame (leftInvariant ζ) j (u • y) := by
    refine (mfderiv_smul_tangent (isTangent_parts (k := true) h j) u).trans ?_
    rw [h2]
    rfl
  rw [g.frame_leftInvariant h, g.frame_leftInvariant h1, map_sum]
  exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans (congrArg (_ • ·) (h3 j))

end ConeMetric

end FurtherProofs.Orbifold
