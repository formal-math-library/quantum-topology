import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.RingTheory.Derivation.Basic

/-!
# Invariant derivations of the smooth functions on `ℂˣ`

The group `ℂˣ` of nonzero complex numbers is a real Lie group, an open subset of `ℂ`. Its tangent
space at every point is `ℂ`, and the invariant vector field of `v ∈ ℂ` has the value `z v` at `z`.
This file gives the derivation `φ ↦ (z ↦ dφ_z(z v))` of `C^∞(ℂˣ)` that it defines, and shows that
these derivations commute.

A function `φ` on `ℂˣ` is read in the one chart of `ℂˣ`, the inclusion into `ℂ`, as the function
`LieGroup.UnitsComplex.chartFun φ` on `ℂ`; the derivative of `φ` at `z` is the derivative of
`chartFun φ` at `z`, and the commutation is the symmetry of the second derivative of `chartFun φ`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace LieGroup.UnitsComplex

/-- A real function on `ℂˣ` read in the chart of `ℂˣ`, the inclusion into `ℂ`: a function on
`ℂ` whose value at a nonzero number is the value of `φ` there. -/
def chartFun (φ : ℂˣ → ℝ) : ℂ → ℝ :=
  φ ∘ (chartAt ℂ (1 : ℂˣ)).symm

/-- At a nonzero complex number the function read in the chart has the value of the function. -/
theorem chartFun_coe (φ : ℂˣ → ℝ) (z : ℂˣ) : chartFun φ (z : ℂ) = φ z :=
  congrArg φ ((chartAt ℂ (1 : ℂˣ)).left_inv (Set.mem_univ z))

/-- A smooth function on `ℂˣ`, read in the chart, is smooth at every nonzero complex number. -/
theorem contDiffAt_chartFun {φ : ℂˣ → ℝ} (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ) (z : ℂˣ) :
    ContDiffAt ℝ ∞ (chartFun φ) (z : ℂ) := by
  have h := (contMDiffAt_iff.1 (hφ z)).2
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h
  exact h

/-- The derivative of a smooth function on `ℂˣ` is the derivative of the function read in the
chart. -/
theorem mfderiv_eq_fderiv_chartFun {φ : ℂˣ → ℝ} (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ) (z : ℂˣ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ z = fderiv ℝ (chartFun φ) (z : ℂ) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ z := (hφ z).mdifferentiableAt (by simp)
  rw [hd.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rfl

/-- The derivative of a smooth function on `ℂˣ` at `z` along `u` is the derivative of the
function read in the chart, at `z` along `u`. -/
theorem mfderiv_apply_eq_fderiv_chartFun {φ : ℂˣ → ℝ} (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ)
    (z : ℂˣ) (u : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ z u : ℝ) = fderiv ℝ (chartFun φ) (z : ℂ) u :=
  DFunLike.congr_fun (mfderiv_eq_fderiv_chartFun hφ z) u

/-- For a smooth function `φ` on `ℂˣ` the function `z ↦ dφ_z(z v)`, written in the chart, is
smooth. -/
theorem contMDiff_fderiv_chartFun_mul {φ : ℂˣ → ℝ} (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ)
    (v : ℂ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞
      (fun z : ℂˣ => fderiv ℝ (chartFun φ) (z : ℂ) ((z : ℂ) * v)) := by
  intro z
  have hH : ContDiffAt ℝ ∞ (fun u : ℂ => fderiv ℝ (chartFun φ) u (u * v)) (z : ℂ) :=
    ((contDiffAt_chartFun hφ z).fderiv_right (m := ∞) le_rfl).clm_apply
      (contDiffAt_id.mul contDiffAt_const)
  exact hH.contMDiffAt.comp z (Units.contMDiff_val z)

/-- The derivation `φ ↦ (z ↦ dφ_z(z v))` of the algebra of smooth real functions on `ℂˣ`, the
derivative along the invariant vector field `z ↦ z v` of `v ∈ ℂ`. -/
def invariantDerivation (v : ℂ) :
    Derivation ℝ C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯ C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯ :=
  Derivation.mk'
    { toFun := fun φ => ⟨fun z => fderiv ℝ (chartFun φ) (z : ℂ) ((z : ℂ) * v),
        contMDiff_fderiv_chartFun_mul φ.contMDiff v⟩
      map_add' := fun φ ψ => by
        ext z
        have h : chartFun ⇑(φ + ψ) = chartFun ⇑φ + chartFun ⇑ψ := rfl
        show fderiv ℝ (chartFun ⇑(φ + ψ)) (z : ℂ) ((z : ℂ) * v) =
          fderiv ℝ (chartFun ⇑φ) (z : ℂ) ((z : ℂ) * v) +
            fderiv ℝ (chartFun ⇑ψ) (z : ℂ) ((z : ℂ) * v)
        rw [h, fderiv_add ((contDiffAt_chartFun φ.contMDiff z).differentiableAt (by simp))
          ((contDiffAt_chartFun ψ.contMDiff z).differentiableAt (by simp))]
        rfl
      map_smul' := fun c φ => by
        ext z
        have h : chartFun ⇑(c • φ) = c • chartFun ⇑φ := rfl
        show fderiv ℝ (chartFun ⇑(c • φ)) (z : ℂ) ((z : ℂ) * v) =
          c • fderiv ℝ (chartFun ⇑φ) (z : ℂ) ((z : ℂ) * v)
        rw [h, fderiv_const_smul ((contDiffAt_chartFun φ.contMDiff z).differentiableAt (by simp))]
        rfl }
    (fun φ ψ => by
      ext z
      have h : chartFun ⇑(φ * ψ) = chartFun ⇑φ * chartFun ⇑ψ := rfl
      show fderiv ℝ (chartFun ⇑(φ * ψ)) (z : ℂ) ((z : ℂ) * v) =
        φ z * fderiv ℝ (chartFun ⇑ψ) (z : ℂ) ((z : ℂ) * v) +
          ψ z * fderiv ℝ (chartFun ⇑φ) (z : ℂ) ((z : ℂ) * v)
      rw [h, fderiv_mul ((contDiffAt_chartFun φ.contMDiff z).differentiableAt (by simp))
        ((contDiffAt_chartFun ψ.contMDiff z).differentiableAt (by simp)), chartFun_coe,
        chartFun_coe]
      rfl)

/-- The invariant derivative in the chart: the derivative of the function read in the chart,
at `z` along `z v`. -/
theorem invariantDerivation_apply_eq_fderiv (v : ℂ) (φ : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯) (z : ℂˣ) :
    invariantDerivation v φ z = fderiv ℝ (chartFun φ) (z : ℂ) ((z : ℂ) * v) :=
  rfl

theorem invariantDerivation_apply (v : ℂ) (φ : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯) (z : ℂˣ) :
    invariantDerivation v φ z = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ z ((z : ℂ) * v) :=
  (mfderiv_apply_eq_fderiv_chartFun φ.contMDiff z _).symm

/-- The second invariant derivative in the chart: a first derivative along `z v w` and a second
derivative along `z v` and `z w`. -/
theorem invariantDerivation_invariantDerivation_apply (v w : ℂ) (φ : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯)
    (z : ℂˣ) :
    invariantDerivation v (invariantDerivation w φ) z =
      fderiv ℝ (chartFun φ) (z : ℂ) ((z : ℂ) * v * w) +
        fderiv ℝ (fderiv ℝ (chartFun φ)) (z : ℂ) ((z : ℂ) * v) ((z : ℂ) * w) := by
  have hG := contDiffAt_chartFun φ.contMDiff z
  have hev : chartFun (invariantDerivation w φ) =ᶠ[𝓝 (z : ℂ)]
      fun u => fderiv ℝ (chartFun φ) u (u * w) := by
    filter_upwards [isOpen_ne.mem_nhds z.ne_zero] with u hu
    have h := chartFun_coe (invariantDerivation w φ) (Units.mk0 u hu)
    rw [Units.val_mk0] at h
    rw [h, invariantDerivation_apply_eq_fderiv, Units.val_mk0]
  have hc : HasFDerivAt (fderiv ℝ (chartFun φ)) (fderiv ℝ (fderiv ℝ (chartFun φ)) (z : ℂ))
      (z : ℂ) :=
    ((hG.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have hu : HasFDerivAt (fun u : ℂ => u * w) ((ContinuousLinearMap.mul ℝ ℂ).flip w) (z : ℂ) :=
    ((ContinuousLinearMap.mul ℝ ℂ).flip w).hasFDerivAt
  rw [invariantDerivation_apply_eq_fderiv, hev.fderiv_eq, (hc.clm_apply hu).fderiv]
  rfl

/-- The invariant derivations of `ℂˣ` commute. -/
theorem invariantDerivation_comm (v w : ℂ) (φ : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯) :
    invariantDerivation v (invariantDerivation w φ) =
      invariantDerivation w (invariantDerivation v φ) := by
  ext z
  have h2 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  rw [invariantDerivation_invariantDerivation_apply, invariantDerivation_invariantDerivation_apply,
    mul_right_comm (z : ℂ) w v, ((contDiffAt_chartFun φ.contMDiff z).isSymmSndFDerivAt h2).eq]

end LieGroup.UnitsComplex
