import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# Two solid tori with a bad core

A solid torus of three-space that is immersed except along its core, and one of four-space whose
core lies in the plane where the last two coordinates vanish.

## Main definitions

* `GaugeAnalysis.CylinderExamples.coreTorus`, `GaugeAnalysis.CylinderExamples.planeTorus`.
-/

noncomputable section

namespace GaugeAnalysis.CylinderExamples

open scoped ContDiff
open InstantonWeb InstantonWeb.FlatModel

/-- A solid torus pinched along its core. -/
def coreTorus (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : Coord 3 :=
  pt (Real.exp (y 0) * Real.cos t) (Real.exp (y 0) * Real.sin t) (y 1 ^ 3 + y 0 ^ 2 * y 1)

/-- It is smooth. -/
theorem contDiff_coreTorus :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => coreTorus p.1 p.2 := by
  have c (k : Fin 2) : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 k :=
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 2 => ℝ) (i := k)).comp contDiff_snd
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact (c 0).exp.mul (Real.contDiff_cos.comp contDiff_fst)
  · exact (c 0).exp.mul (Real.contDiff_sin.comp contDiff_fst)
  · exact ((c 1).pow 3).add (((c 0).pow 2).mul (c 1))

/-- Its derivative. -/
theorem fderiv_coreTorus (t : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => coreTorus p.1 p.2) (t, y) v =
      pt (Real.exp (y 0) * (v.2 0 * Real.cos t - Real.sin t * v.1))
        (Real.exp (y 0) * (v.2 0 * Real.sin t + Real.cos t * v.1))
        ((3 * y 1 ^ 2 + y 0 ^ 2) * v.2 1 + 2 * y 0 * y 1 * v.2 0) := by
  have hd := ((contDiff_coreTorus.differentiable (by simp)) (t, y)).hasFDerivAt
  have c (k : Fin 2) : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 k)
      ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ _)) (t, y) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (ContinuousLinearMap.snd ℝ ℝ _)).hasFDerivAt
  have hf : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.1)
      (ContinuousLinearMap.fst ℝ ℝ _) (t, y) := hasFDerivAt_fst
  have key (k : Fin 3) :
      fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => coreTorus p.1 p.2 k) (t, y) v =
        fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => coreTorus p.1 p.2) (t, y) v k :=
    DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp (t, y) hd).fderiv v
  refine coord_ext fun k => ?_
  rw [← key k]
  fin_cases k
  · have e : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => coreTorus p.1 p.2 0) _ (t, y) :=
      (c 0).exp.mul hf.cos
    simp [e.fderiv]
    ring
  · have e : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => coreTorus p.1 p.2 1) _ (t, y) :=
      (c 0).exp.mul hf.sin
    simp [e.fderiv]
    ring
  · have e : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => coreTorus p.1 p.2 2) _ (t, y) :=
      ((c 1).pow 3).add (((c 0).pow 2).mul (c 1))
    simp [e.fderiv]
    ring

/-- A solid torus of four-space whose core is a circle where the last two coordinates vanish. -/
def planeTorus (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : Coord 4 :=
  WithLp.toLp 2 ![2 * Real.cos t, 2 * Real.sin t, y 0, y 1]

end GaugeAnalysis.CylinderExamples

end
