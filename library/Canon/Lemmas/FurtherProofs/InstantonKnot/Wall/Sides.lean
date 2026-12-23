/-
Flat tori whose circles have given lengths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Homothety
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.FibreTorus

/-!
# The sides of a flat torus

A flat torus is the quotient of a rectangle.  The coordinates of the rectangle are those by arc
length, up to constant factors.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.HasSides`: these coordinates.

## Main result

* `FurtherProofs.InstantonKnot.hasSides_homothety`: the square tori of any size.
-/

open scoped Manifold ContDiff Real
open Set Manifold MeasureTheory
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The map `ψ` covers a flat torus whose circles have the lengths `a` and `b`, and it gives
coordinates by arc length. -/
structure MetricFrame.HasSides (T : MetricFrame (𝓡 2) (FlatTorus 2) 2) (ψ : ℝ × ℝ → FlatTorus 2)
    (a b : ℝ) : Prop where
  pos_left : 0 < a
  pos_right : 0 < b
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ ψ
  surjOn : SurjOn ψ (Icc 0 1) univ
  mfderiv_left (z : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ψ z (1, 0) = a • T.frame 0 (ψ z)
  mfderiv_right (z : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ψ z (0, 1) = b • T.frame 1 (ψ z)
  map_le : (MeasureSpace.volume.restrict (Icc (0 : ℝ × ℝ) 1)).map ψ ≤
    ENNReal.ofReal (a * b)⁻¹ • T.volume

/-- **Square tori** of any size. -/
theorem hasSides_homothety (r : ℝ) : (squareTorus.stretch (squareTorus.homothety r)).HasSides
    (fun z => FlatTorus.proj !₂[z.1, z.2]) (√π / Real.exp r) (√π / Real.exp r) := by
  have h0 : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have h1 (z v : ℝ × ℝ) (i : Fin 2) (h : !₂[v.1, v.2] = EuclideanSpace.single i (1 : ℝ)) :
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun z : ℝ × ℝ => FlatTorus.proj !₂[z.1, z.2]) z v =
        (√π / Real.exp r) • (squareTorus.stretch (squareTorus.homothety r)).frame i
          (FlatTorus.proj !₂[z.1, z.2]) := by
    have h2 (q : FlatTorus 2) : (squareTorus.stretch (squareTorus.homothety r)).frame i q =
        Real.exp r • squareTorus.frame i q := by
      simp [MetricFrame.stretch, MetricFrame.homothety, Matrix.one_apply, ite_smul]
    rw [mfderiv_square, h2, frame_squareTorus, h, smul_smul, div_mul_cancel₀ _ (Real.exp_ne_zero r)]
    exact (smul_inv_smul₀ h0.ne' _).symm
  refine ⟨by positivity, by positivity, contMDiff_square, fun y _ => exists_proj_eq y,
    fun z => h1 z _ 0 ?_, fun z => h1 z _ 1 ?_, le_of_eq ?_⟩
  · ext i
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp
  · have h2 : (squareTorus.stretch (squareTorus.homothety r)).volume =
        ENNReal.ofReal (Real.exp r ^ 2)⁻¹ • squareTorus.volume := by
      rw [MetricFrame.Stretch.volume_stretch, ← withDensity_const]
      simp [MetricFrame.homothety]
    rw [map_proj_restrict_unitSquare, h2, volume_squareTorus_eq_smul, smul_smul, smul_smul,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), div_mul_div_comm,
      Real.mul_self_sqrt Real.pi_pos.le, ← sq, inv_div, div_mul_eq_mul_div,
      mul_inv_cancel₀ (by positivity), div_mul_cancel₀ _ Real.pi_pos.ne', ENNReal.ofReal_one,
      one_smul]

end FurtherProofs.InstantonKnot
