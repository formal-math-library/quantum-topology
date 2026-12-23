/-
The cylinder over a product of two manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProductUnion
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderProduct.Basic

/-!
# Cylinders over products

The cylinder over the product of a curve and a surface is the product of a cylinder and the surface.
So a cylindrical part of a surface gives one of its product with another surface.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsIdentification.prod_cylinder`: cylindrical parts.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {N : Type*} [TopologicalSpace N] [ChartedSpace H₁ N]
  [IsManifold I₁ ∞ N]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H₂ Q]
  [IsManifold I₂ ∞ Q]

variable {T : MetricFrame I M 2} {T₁ : MetricFrame I₁ N 1} {T₂ : MetricFrame I₂ Q 2}
  {U : MetricFrame (I₁.prod I₂) (N × Q) 3} {U' : MetricFrame (I.prod I₂) (M × Q) 4}
  (hU : U.frame = (T₁.prod T₂).frame) (hU' : U'.frame = (T.prod T₂).frame)
include hU

/-- The cylinder over a product is the product of a cylinder with the second factor. -/
theorem isIdentification_prodAssoc : U.cylinder.IsIdentification (T₁.cylinder.prod T₂)
    (Homeomorph.prodAssoc ℝ N Q).symm.toOpenPartialHomeomorph where
  contMDiffOn := ((contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
    (contMDiff_snd.comp contMDiff_snd)).contMDiffOn
  contMDiffOn_symm := ((contMDiff_fst.comp contMDiff_fst).prodMk
    ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffOn
  mfderiv_frame i p _ := by
    have h1 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (I₁.prod I₂)) ((𝓘(ℝ, ℝ).prod I₁).prod I₂)
        (fun p : ℝ × N × Q => ((p.1, p.2.1), p.2.2)) p _ :=
      ((hasMFDerivAt_fst p).prodMk ((hasMFDerivAt_fst p.2).comp p (hasMFDerivAt_snd p))).prodMk
        ((hasMFDerivAt_snd p.2).comp p (hasMFDerivAt_snd p))
    refine (congrArg (fun L : ℝ × E₁ × E₂ →L[ℝ] (ℝ × E₁) × E₂ =>
      L (cylinderFrame U.frame i p)) h1.mfderiv).trans ?_
    rw [hU]
    fin_cases i <;> rfl

include hU'

/-- **A cylindrical part of a surface**, times another surface. -/
theorem IsIdentification.prod_cylinder {j : OpenPartialHomeomorph (ℝ × N) M}
    (h : T₁.cylinder.IsIdentification T j) : U.cylinder.IsIdentification U'
      ((Homeomorph.prodAssoc ℝ N Q).symm.toOpenPartialHomeomorph.trans (j.prod (.refl Q))) :=
  (isIdentification_prodAssoc hU).trans (h.prod (m := 2) (n := 2) hU' rfl)

end FurtherProofs.InstantonKnot.MetricFrame
