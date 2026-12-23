/-
Affine charts of the product of two spheres in the complex coordinates of each factor.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Cut.BidiscBall

/-!
# The affine charts of `S² × S²`

Writing a point of the sphere as `(z : 1)` or as `(1 : P)` gives, with `fibreEndChart`, the charts
of `S² × S²` used by the handlebody of the 0-framed Hopf link.

## Main definitions and results

* `Lasagna.SphereSquare.Handlebody.productChart`, `Lasagna.SphereSquare.Handlebody.mixedChart`:
  the two charts, injective local diffeomorphisms.
* `Lasagna.SphereSquare.Handlebody.preservesAt_productChart`: the first chart carries the complex
  orientation to the product orientation.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Metric Set Function Filter Module

noncomputable section

namespace Lasagna.SphereSquare.Handlebody

/-- The chart `(z, w) ↦ ((z : 1), (w : 1))`. -/
def productChart (z : ℂ × ℂ) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (spherePoint (z.1, 1), spherePoint (z.2, 1))

/-- The chart `(P, w) ↦ ((1 : P), (w : 1))`. -/
def mixedChart (z : ℂ × ℂ) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (spherePoint (1, z.1), spherePoint (z.2, 1))

/-- The first chart is smooth. -/
theorem contMDiff_productChart :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) ∞ productChart := fun z =>
  ((contMDiffAt_spherePoint (mk_one_ne_zero z.1)).comp (f := fun w : ℂ × ℂ => (w.1, (1 : ℂ))) z
      (ContDiff.contMDiff (by fun_prop)).contMDiffAt).prodMk
    ((contMDiffAt_spherePoint (mk_one_ne_zero z.2)).comp (f := fun w : ℂ × ℂ => (w.2, (1 : ℂ))) z
      (ContDiff.contMDiff (by fun_prop)).contMDiffAt)

/-- The second chart is smooth. -/
theorem contMDiff_mixedChart :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) ∞ mixedChart := fun z =>
  ((contMDiffAt_spherePoint (one_mk_ne_zero z.1)).comp (f := fun w : ℂ × ℂ => ((1 : ℂ), w.1)) z
      (ContDiff.contMDiff (by fun_prop)).contMDiffAt).prodMk
    ((contMDiffAt_spherePoint (mk_one_ne_zero z.2)).comp (f := fun w : ℂ × ℂ => (w.2, (1 : ℂ))) z
      (ContDiff.contMDiff (by fun_prop)).contMDiffAt)

/-- The northern denominator does not vanish at `(x : 1)`. -/
theorem one_sub_height_ne_zero (x : ℂ) :
    1 - (spherePoint (x, 1) : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0 := by
  rw [one_sub_height (mk_one_ne_zero x)]
  have := normSq_add_pos (mk_one_ne_zero x)
  simp only [map_one] at this ⊢
  positivity

/-- The southern denominator does not vanish at `(1 : x)`. -/
theorem one_add_height_ne_zero (x : ℂ) :
    1 + (spherePoint (1, x) : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0 := by
  rw [one_add_height (one_mk_ne_zero x)]
  have := normSq_add_pos (one_mk_ne_zero x)
  simp only [map_one] at this ⊢
  positivity

/-- The first chart is a local diffeomorphism. -/
theorem isLocalDiffeomorph_productChart :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) ∞ productChart := fun z =>
  isLocalDiffeomorphAt_of_leftInverse (g := fun P => (northCoord P.1, northCoord P.2))
    contMDiff_productChart (fun w => by simp [productChart, northCoord_spherePoint])
    ((ContDiffAt.comp (f := Prod.fst) _ (contDiffAt_northCoord (one_sub_height_ne_zero z.1))
      contDiffAt_fst).prodMk (ContDiffAt.comp (f := Prod.snd) _
      (contDiffAt_northCoord (one_sub_height_ne_zero z.2)) contDiffAt_snd))

/-- The second chart is a local diffeomorphism. -/
theorem isLocalDiffeomorph_mixedChart :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) ∞ mixedChart := fun z =>
  isLocalDiffeomorphAt_of_leftInverse (g := fun P => (southCoord P.1, northCoord P.2))
    contMDiff_mixedChart
    (fun w => by simp [mixedChart, northCoord_spherePoint, southCoord_spherePoint])
    ((ContDiffAt.comp (f := Prod.fst) _ (contDiffAt_southCoord (one_add_height_ne_zero z.1))
      contDiffAt_fst).prodMk (ContDiffAt.comp (f := Prod.snd) _
      (contDiffAt_northCoord (one_sub_height_ne_zero z.2)) contDiffAt_snd))

/-- The first chart is injective. -/
theorem injective_productChart : Injective productChart := fun _ _ h =>
  Prod.ext (spherePoint_one_injective (congrArg Prod.fst h))
    (spherePoint_one_injective (congrArg Prod.snd h))

/-- The second chart is injective. -/
theorem injective_mixedChart : Injective mixedChart := fun a b h =>
  have h1 : southCoord (spherePoint (1, a.1)) = southCoord (spherePoint (1, b.1)) :=
    congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => southCoord p)
      (congrArg Prod.fst h)
  Prod.ext (by simpa [southCoord_spherePoint] using h1)
    (spherePoint_one_injective (congrArg Prod.snd h))

/-- The points `(1 : P)` and `(z : 1)` are equal only for `z P = 1`. -/
theorem mul_eq_one_of_spherePoint_eq {z P : ℂ} (h : spherePoint (1, P) = spherePoint (z, 1)) :
    z * P = 1 := by
  simpa using (cross_eq_of_spherePoint_eq (one_mk_ne_zero P) (mk_one_ne_zero z) h).symm

/-- Where the first coordinate does not vanish the two charts differ by its inversion. -/
theorem productChart_inv_eq {P : ℂ} (hP : P ≠ 0) (w : ℂ) :
    productChart (P⁻¹, w) = mixedChart (P, w) :=
  Prod.ext (by simp [productChart, mixedChart, spherePoint_eq_one (z := ((1 : ℂ), P)) hP]) rfl

/-- A point of the first chart as a point of the plain chart, near the origin. -/
def plainPoint (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  complexCoords.symm ((complexCoords p).1,
    ((complexCoords p).2 - (complexCoords p).1) *
      (1 + conj (complexCoords p).1 * (complexCoords p).2)⁻¹)

/-- Its differential at the origin. -/
def plainPointDeriv : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (complexCoords.symm : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
    (((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
      (ContinuousLinearMap.snd ℝ ℂ ℂ - ContinuousLinearMap.fst ℝ ℂ ℂ)).comp
      (complexCoords : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ))

/-- The differential of `plainPoint` at the origin. -/
theorem hasFDerivAt_plainPoint : HasFDerivAt plainPoint plainPointDeriv 0 := by
  have hz : HasFDerivAt (fun z : ℂ × ℂ => (z.1, (z.2 - z.1) * (1 + conj z.1 * z.2)⁻¹))
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
        (ContinuousLinearMap.snd ℝ ℂ ℂ - ContinuousLinearMap.fst ℝ ℂ ℂ))
      (complexCoords 0) := by
    rw [map_zero]
    refine hasFDerivAt_fst.prodMk ?_
    have hc : DifferentiableAt ℝ (fun z : ℂ × ℂ => (1 + conj z.1 * z.2)⁻¹) 0 :=
      DifferentiableAt.inv ((differentiableAt_const _).add
        ((Complex.conjCLE.differentiableAt.comp _ differentiableAt_fst).mul differentiableAt_snd))
        (by simp)
    refine ((hasFDerivAt_snd.sub hasFDerivAt_fst).mul hc.hasFDerivAt).congr_fderiv ?_
    ext v <;> simp
  exact complexCoords.symm.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 4))
    (hz.comp (0 : EuclideanSpace ℝ (Fin 4)) complexCoords.hasFDerivAt)

/-- The determinant of the differential is `1`. -/
theorem det_plainPointDeriv : plainPointDeriv.det = 1 := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  have hM : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (plainPointDeriv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      !![1, 0, 0, 0; 0, 1, 0, 0; -1, 0, 1, 0; 0, -1, 0, 1] := by
    have hc : ∀ p : EuclideanSpace ℝ (Fin 4),
        complexCoords p = ((⟨p 0, p 1⟩ : ℂ), (⟨p 2, p 3⟩ : ℂ)) := fun p => rfl
    have hs : ∀ z : ℂ × ℂ, complexCoords.symm z = !₂[z.1.re, z.1.im, z.2.re, z.2.im] :=
      fun z => rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, plainPointDeriv, hc, hs]
  rw [hM]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- The differential of the first chart is bijective. -/
theorem bijective_mfderiv_productChart (p : EuclideanSpace ℝ (Fin 4)) :
    Bijective (mfderiv (𝓡 4) ((𝓡 2).prod (𝓡 2)) (productChart ∘ complexCoords) p) := by
  rw [mfderiv_comp p (contMDiff_productChart.mdifferentiableAt (by simp))
    complexCoords.differentiableAt.mdifferentiableAt]
  refine ((isLocalDiffeomorph_productChart _).mfderivToContinuousLinearEquiv
    (by simp)).bijective.comp ?_
  rw [mfderiv_eq_fderiv, complexCoords.fderiv]
  exact complexCoords.bijective

/-- **The first chart carries the complex orientation to the product orientation.** -/
theorem preservesAt_productChart (p : EuclideanSpace ℝ (Fin 4)) :
    (Manifold.Orientation.euclidean 4).PreservesAt productOrientation
      (productChart ∘ complexCoords) p := by
  refine Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
    (fun q _ => ((contMDiff_productChart.comp complexCoords.contDiff.contMDiff).of_le
      (by simp)).contMDiffAt) (fun q _ => bijective_mfderiv_productChart q) (mem_univ 0) ?_
    (mem_univ p)
  have h0 : plainPoint 0 = 0 := by simp [plainPoint]
  have hP : (Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4)
      plainPoint 0 :=
    Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
      (mfderiv_eq_fderiv.trans hasFDerivAt_plainPoint.fderiv)
      (one_pos.trans_eq det_plainPointDeriv.symm)
  refine ((preservesAt_plainChart (plainPoint 0)).comp hP
    ((contMDiff_plainChart.comp complexCoords.contDiff.contMDiff).mdifferentiableAt (by simp))
    hasFDerivAt_plainPoint.differentiableAt.mdifferentiableAt).congr_of_eventuallyEq ?_
  have hne : ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin 4)),
      1 + conj (complexCoords q).1 * (complexCoords q).2 ≠ 0 := by
    refine ContinuousAt.eventually_ne ?_ (by simp)
    exact continuousAt_const.add (((Complex.continuous_conj.comp
      (continuous_fst.comp complexCoords.continuous)).mul
      (continuous_snd.comp complexCoords.continuous)).continuousAt)
  filter_upwards [hne] with q hq
  set z := (complexCoords q).1
  set w := (complexCoords q).2
  have hd : (1 : ℂ) + z * conj z ≠ 0 := one_add_mul_conj_ne_zero z
  have e1 : (w - z) * (1 + conj z * w)⁻¹ + z = w * ((1 + z * conj z) * (1 + conj z * w)⁻¹) := by
    linear_combination -z * mul_inv_cancel₀ hq
  have e2 : 1 - conj z * ((w - z) * (1 + conj z * w)⁻¹) =
      (1 + z * conj z) * (1 + conj z * w)⁻¹ := by
    linear_combination -mul_inv_cancel₀ hq
  rw [comp_apply, plainPoint, comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  refine Prod.ext rfl ?_
  simp only [plainChart]
  rw [e1, e2]
  exact (congrArg spherePoint (Prod.ext (mul_comm _ _) (mul_one _).symm)).trans
    (spherePoint_mul (mul_ne_zero hd (inv_ne_zero hq)) (w, 1))

end Lasagna.SphereSquare.Handlebody

end
