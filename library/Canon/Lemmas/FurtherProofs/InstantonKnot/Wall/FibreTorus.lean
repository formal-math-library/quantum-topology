/-
The fibres of a product with the flat torus.
-/
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.TorusArea

/-!
# The fibres of a product with the flat torus

The unit square covers the fibres of the product of a manifold and the flat torus of area `π`.

## Main results

* `FurtherProofs.InstantonKnot.mfderiv_fibre`: the tangent vectors of the fibres.
* `FurtherProofs.InstantonKnot.exists_proj_eq`: each point of the torus comes from the square.
* `FurtherProofs.InstantonKnot.integral_squareTorus`: integrals.
-/

open scoped Manifold ContDiff Real
open Set Manifold MeasureTheory
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Pairs of real numbers as the plane over the torus. -/
private def plane : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

/-- The plane covers the torus. -/
theorem contMDiff_square :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun z : ℝ × ℝ => FlatTorus.proj !₂[z.1, z.2] :=
  (FlatTorus.contMDiff_proj ∞).comp plane.contDiff.contMDiff

theorem mfderiv_square (z v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun z : ℝ × ℝ => FlatTorus.proj !₂[z.1, z.2]) z v =
      !₂[v.1, v.2] := by
  refine (congrArg (fun L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v)
    (mfderiv_comp z ((FlatTorus.contMDiff_proj ∞).mdifferentiableAt (by simp))
      (plane.contDiff.contMDiff (n := ∞).mdifferentiableAt (by simp)))).trans ?_
  rw [FlatTorus.mfderiv_proj, mfderiv_eq_fderiv, plane.fderiv]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]

theorem contMDiff_fibre (x : B) : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓡 2)) ∞
    fun z : ℝ × ℝ => (x, FlatTorus.proj !₂[z.1, z.2]) :=
  contMDiff_const.prodMk contMDiff_square

/-- **The tangent vectors of the fibres.** -/
theorem mfderiv_fibre {ψ : ℝ × ℝ → FlatTorus 2} (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ ψ) (x : B)
    (z v : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓡 2)) (fun z => (x, ψ z)) z v =
      ((0, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ψ z v) : E × EuclideanSpace ℝ (Fin 2)) := by
  refine (congrArg (fun L : (ℝ × ℝ) →L[ℝ] E × EuclideanSpace ℝ (Fin 2) => L v)
    (mdifferentiableAt_const.mfderiv_prod (hψ.mdifferentiableAt (by simp)))).trans ?_
  rw [mfderiv_const]
  rfl

/-- **Each point of the torus** comes from the unit square. -/
theorem exists_proj_eq (y : FlatTorus 2) :
    ∃ z ∈ Icc (0 : ℝ × ℝ) 1, FlatTorus.proj !₂[z.1, z.2] = y := by
  have h (i : Fin 2) : FlatTorus.lift y i ∈ Ico (0 : ℝ) 1 :=
    zero_add (1 : ℝ) ▸ (AddCircle.equivIco (1 : ℝ) 0 (y i)).2
  refine ⟨(FlatTorus.lift y 0, FlatTorus.lift y 1), ⟨⟨(h 0).1, (h 1).1⟩, (h 0).2.le, (h 1).2.le⟩,
    ?_⟩
  refine (congrArg FlatTorus.proj ?_).trans (FlatTorus.proj_lift y)
  ext i
  fin_cases i <;> rfl

/-- **Integrals over the torus** are integrals over the unit square. -/
theorem integral_squareTorus {g : FlatTorus 2 → ℝ} (hg : Continuous g) :
    ∫ y, g y ∂squareTorus.volume =
      π * ∫ z in Icc (0 : ℝ × ℝ) 1, g (FlatTorus.proj !₂[z.1, z.2]) := by
  have h : Continuous fun z : ℝ × ℝ => FlatTorus.proj !₂[z.1, z.2] :=
    FlatTorus.continuous_proj.comp plane.continuous
  rw [volume_squareTorus_eq_smul, integral_smul_measure, ENNReal.toReal_ofReal Real.pi_pos.le,
    smul_eq_mul, ← map_proj_restrict_unitSquare, integral_map h.aemeasurable
      hg.aestronglyMeasurable]

end FurtherProofs.InstantonKnot
