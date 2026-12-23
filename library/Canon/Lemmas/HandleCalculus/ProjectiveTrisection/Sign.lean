/-
The sign of the diagram of slopes `0`, `∞`, `1`.
-/
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.HandleCalculus.ProjectiveTrisection.Orientation
import Canon.Lemmas.LinearAlgebra.Orientation.ProdBasis
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Prod

/-!
# The diagram of slopes `0`, `∞`, `1` is one of the reversed projective plane

With the colours counterclockwise round the normal plane, and the surface before the plane, the
differential of the tube at one point has negative determinant in an affine chart.

* `HandleCalculus.ProjectiveTrisection.isDiagramOf_neg_orientation`.
* `HandleCalculus.ProjectiveTrisection.not_isDiagramOf_orientation`.
-/

open Set Metric Function Topology Module
open scoped Real ContDiff Manifold
open Manifold (FlatTorus)
open Kirby (ProjectivePlane toR4)
open Kirby.ProjectivePlane (chartInv)

noncomputable section

namespace HandleCalculus.ProjectiveTrisection

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The tube in affine coordinates on a square of the torus times the plane. -/
def tubeChart (p : E2 × E2) : E4 :=
  toR4 (Prod.map Complex.exp Complex.exp
    (polarSplit (p.1, logWeight (softShrink (1 / 10) p.2))))

/-- The differential of the logarithms of the weights at the origin. -/
theorem hasFDerivAt_logWeight_softShrink :
    HasFDerivAt (fun w : E2 => logWeight (softShrink (1 / 10) w))
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.toContinuousLinearMap.comp
        ((3 / 20 : ℝ) • pairEquiv.toContinuousLinearMap)) 0 := by
  set P : E2 →L[ℝ] Fin 2 → ℝ := (1 / 10 : ℝ) • pairEquiv.toContinuousLinearMap with hP
  have h0 : (fun w : E2 => pairEquiv (softShrink (1 / 10) w)) =ᶠ[𝓝 0] P := by
    filter_upwards [closedBall_mem_nhds (0 : E2) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    rw [softShrink, softFactor_eq _ (mem_closedBall_zero_iff.1 hw), map_smul]
    rfl
  have hx : HasFDerivAt (fun w : E2 => pairEquiv (softShrink (1 / 10) w)) P 0 :=
    P.hasFDerivAt.congr_of_eventuallyEq h0
  have hx0 := hasFDerivAt_pi'.1 hx 0
  have hx1 := hasFDerivAt_pi'.1 hx 1
  have hz : ∀ ρ : ℝ, pairEquiv (softShrink ρ (0 : E2)) = 0 := fun ρ => by simp [softShrink]
  have hA := (((hasFDerivAt_const (1 : ℝ) (0 : E2)).add (hx0.const_mul 2)).sub hx1).log
    (by simp [hz])
  have hB := (((hasFDerivAt_const (1 : ℝ) (0 : E2)).sub hx0).add (hx1.const_mul 2)).log
    (by simp [hz])
  have hC := (((hasFDerivAt_const (1 : ℝ) (0 : E2)).sub hx0).sub hx1).log (by simp [hz])
  have e : ∀ (w : E2) (l : Fin 3),
      Real.log (moment (pairEquiv (softShrink (1 / 10) w)) l /
          moment (pairEquiv (softShrink (1 / 10) w)) 0) =
        Real.log (3 * moment (pairEquiv (softShrink (1 / 10) w)) l) -
          Real.log (3 * moment (pairEquiv (softShrink (1 / 10) w)) 0) := fun w l => by
    have h : ∀ l, 0 < moment (pairEquiv (softShrink (1 / 10) w)) l := normalWeight_pos w
    rw [← Real.log_div (mul_pos three_pos (h l)).ne' (mul_pos three_pos (h 0)).ne',
      mul_div_mul_left _ _ (three_ne_zero (α := ℝ))]
  have e3 : ∀ a : ℝ, 3 * (a * 3⁻¹) = a := fun a => by ring
  have hpi : HasFDerivAt (fun w : E2 => ![Real.log (moment (pairEquiv (softShrink (1 / 10) w)) 1 /
        moment (pairEquiv (softShrink (1 / 10) w)) 0) / 2,
      Real.log (moment (pairEquiv (softShrink (1 / 10) w)) 2 /
        moment (pairEquiv (softShrink (1 / 10) w)) 0) / 2])
      ((3 / 20 : ℝ) • pairEquiv.toContinuousLinearMap) 0 := by
    refine hasFDerivAt_pi'.2 fun i => ?_
    fin_cases i
    · refine (((hA.sub hC).mul_const (2 : ℝ)⁻¹).congr_fderiv ?_).congr_of_eventuallyEq ?_
      · ext v
        simp [hz, hP]
        ring
      · refine Filter.Eventually.of_forall fun w => ?_
        simp only [Fin.zero_eta, Matrix.cons_val_zero, e]
        simp [moment, div_eq_mul_inv, e3]
    · refine (((hB.sub hC).mul_const (2 : ℝ)⁻¹).congr_fderiv ?_).congr_of_eventuallyEq ?_
      · ext v
        simp [hz, hP]
        ring
      · refine Filter.Eventually.of_forall fun w => ?_
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, e]
        simp [moment, div_eq_mul_inv, e3]
  exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt).comp 0 hpi

/-- The tube read in the chart reverses orientation at the origin. -/
theorem preservesAt_tubeChart :
    ((Manifold.Orientation.euclidean 2).prod (Manifold.Orientation.euclidean 2)).PreservesAt
      (-Manifold.Orientation.euclidean 4) tubeChart 0 := by
  let e : Basis (Fin 2) ℝ E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let e' : Basis (Fin 4) ℝ E4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let D : E2 →L[ℝ] E2 :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.toContinuousLinearMap.comp
      ((3 / 20 : ℝ) • pairEquiv.toContinuousLinearMap)
  let L : E2 × E2 →L[ℝ] E4 := (toR4 : ℂ × ℂ →L[ℝ] E4).comp
    ((polarSplit : E2 × E2 →L[ℝ] ℂ × ℂ).comp
      ((ContinuousLinearMap.fst ℝ E2 E2).prod (D.comp (ContinuousLinearMap.snd ℝ E2 E2))))
  have hlog0 : logWeight (softShrink (1 / 10) (0 : E2)) = 0 := by
    ext i
    fin_cases i <;> simp [logWeight, softShrink, moment]
  have hL : HasFDerivAt tubeChart L 0 := by
    have hin : HasFDerivAt (fun p : E2 × E2 => (p.1, logWeight (softShrink (1 / 10) p.2)))
        ((ContinuousLinearMap.fst ℝ E2 E2).prod (D.comp (ContinuousLinearMap.snd ℝ E2 E2))) 0 :=
      hasFDerivAt_fst.prodMk
        (HasFDerivAt.comp (g := fun w : E2 => logWeight (softShrink (1 / 10) w))
          (f := Prod.snd) (0 : E2 × E2) (by exact hasFDerivAt_logWeight_softShrink) hasFDerivAt_snd)
    have hexp : HasFDerivAt (Prod.map Complex.exp Complex.exp)
        (ContinuousLinearMap.id ℝ (ℂ × ℂ)) (polarSplit ((0 : E2), logWeight
          (softShrink (1 / 10) (0 : E2)))) := by
      rw [hlog0, show ((0 : E2), (0 : E2)) = 0 from rfl, map_zero]
      have h1 : HasFDerivAt Complex.exp (ContinuousLinearMap.id ℝ ℂ) (0 : ℂ) := by
        refine ((Complex.hasDerivAt_exp 0).hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
        ext; simp
      refine (h1.prodMap _ h1).congr_fderiv ?_
      ext <;> simp
    have h2 := HasFDerivAt.comp (g := Prod.map Complex.exp Complex.exp) (0 : E2 × E2)
      (by exact hexp)
      (polarSplit.hasFDerivAt.comp (0 : E2 × E2) hin) (g' := ContinuousLinearMap.id ℝ (ℂ × ℂ))
    rw [ContinuousLinearMap.id_comp] at h2
    exact toR4.hasFDerivAt.comp (0 : E2 × E2) h2
  have hm : HasMFDerivAt ((𝓘(ℝ, E2)).prod 𝓘(ℝ, E2)) (𝓡 4) tubeChart (0 : E2 × E2) L := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hL.hasMFDerivAt
  have h4 : finrank ℝ (E2 × E2) = 4 := by simp
  refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg (n := 4) h4
    finrank_euclideanSpace_fin ((e.prod e).reindex finSumFinEquiv) e' ?_
    (Basis.orientation_reindex _ _).symm ?_
  · refine Eq.trans ?_ (Orientation.prod_reindex_orientation
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
      e e h4.symm)
    rw [Manifold.Orientation.prod_toFun]
    exact congrArg₂ _ (Basis.orientation_reindex _ _).symm (Basis.orientation_reindex _ _).symm
  · have hfam : (fun i => L (((e.prod e).reindex finSumFinEquiv) i)) =
        ![(2 * π) • e' 3, (2 * π) • e' 1, (-(3 / 20) : ℝ) • e' 2,
          (-(3 / 20) * (2 / √3)) • e' 0 + (-(3 / 20) * (1 / √3)) • e' 2] := by
      funext i
      fin_cases i <;> simp [L, D, e, e', finSumFinEquiv, Basis.prod_apply, polarSplit,
        Kirby.toR4_apply, Fin.addCases, pairEquiv_apply] <;>
        ext j <;> fin_cases j <;> simp
    have hdet : e'.det ![(2 * π) • e' 3, (2 * π) • e' 1, (-(3 / 20) : ℝ) • e' 2,
        (-(3 / 20) * (2 / √3)) • e' 0 + (-(3 / 20) * (1 / √3)) • e' 2] < 0 := by
      rw [Basis.det_apply, Matrix.det_succ_row_zero]
      simp [Fin.sum_univ_four, Matrix.det_fin_three, Basis.toMatrix_apply, e', Fin.succAbove]
      rw [show ((-1 : ℝ) ^ 3) = -1 by norm_num, neg_one_mul, neg_mul, neg_lt_zero]
      positivity
    refine lt_of_eq_of_lt (congrArg e'.det ?_) hdet
    rw [← hfam, hm.mfderiv]
    rfl

/-- The tube carries the orientation of the torus followed by the plane to the reversed complex
orientation. -/
theorem preserves_neg_orientation :
    ((FlatTorus.orientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves
      (-Kirby.ProjectivePlane.orientation) tube := by
  have hconn : PreconnectedSpace (FlatTorus 2) := ⟨by
    rw [← FlatTorus.proj_surjective.range_eq]
    exact isPreconnected_range FlatTorus.continuous_proj⟩
  set j : E2 × E2 → FlatTorus 2 × E2 := Prod.map FlatTorus.proj id
  have hj : ((Manifold.Orientation.euclidean 2).prod (Manifold.Orientation.euclidean 2)).Preserves
      ((FlatTorus.orientation 2).prod (Manifold.Orientation.euclidean 2)) j :=
    Manifold.Orientation.Preserves.prodMap (FlatTorus.preserves_proj 2)
      (fun w => Manifold.Orientation.preservesAt_id _ w)
      (fun x => (FlatTorus.isLocalDiffeomorph_proj ∞ x).mdifferentiableAt (by simp))
      (fun _ => mdifferentiableAt_id)
  have hjd : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) j 0 :=
    ((FlatTorus.isLocalDiffeomorph_proj ∞ _).mdifferentiableAt (by simp)).prodMap
      mdifferentiableAt_id
  have htd : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) (𝓡 4) tube (j 0) :=
    (isLocalDiffeomorph_tube _).mdifferentiableAt (by simp)
  have e : tube ∘ j = chartInv 0 ∘ tubeChart := funext fun p => tube_proj p.1 p.2
  have h : ((FlatTorus.orientation 2).prod (Manifold.Orientation.euclidean 2)).PreservesAt
      (-Kirby.ProjectivePlane.orientation) tube (j 0) := by
    have hc := (Kirby.ProjectivePlane.preservesAt_chartInv 0 (tubeChart 0)).neg_neg
    have hdd : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) (𝓡 4) tubeChart (0 : E2 × E2) := by
      obtain ⟨A, hA, -⟩ := preservesAt_tubeChart
      by_contra hn
      have h1 : ∀ v, A v = 0 := fun v => by
        rw [hA, mfderiv_zero_of_not_mdifferentiableAt hn]; rfl
      obtain ⟨v, hv⟩ := exists_ne (0 : E2 × E2)
      exact hv (A.injective ((h1 v).trans (map_zero A).symm))
    refine (hj 0).of_comp_right ?_ htd hjd
    rw [e]
    exact hc.comp preservesAt_tubeChart
      ((Kirby.ProjectivePlane.contMDiff_chartInv 0).mdifferentiableAt (by simp)) hdd
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg (n := ∞)
    ((FlatTorus.orientation 2).prod (Manifold.Orientation.euclidean 2))
    Kirby.ProjectivePlane.orientation (f := tube) (by simp) isPreconnected_univ
    (fun q _ => isLocalDiffeomorph_tube q) with hp | hn
  · exact absurd h (hp (j 0) (mem_univ _)).not_neg
  · exact fun q => hn q (mem_univ q)

/-- **The diagram of slopes `0`, `∞`, `1` is a diagram of the projective plane with the reversed
complex orientation.** -/
theorem isDiagramOf_neg_orientation :
    Trisection.IsDiagramOf Trisection.TorusDiagram.diagram
      (orientedPlane (-Kirby.ProjectivePlane.orientation)) :=
  of_preserves preserves_neg_orientation

/-- It is not a diagram of the projective plane with the complex orientation. -/
theorem not_isDiagramOf_orientation :
    ¬ Trisection.IsDiagramOf Trisection.TorusDiagram.diagram
      (orientedPlane Kirby.ProjectivePlane.orientation) := by
  have h := not_isDiagramOf_neg preserves_neg_orientation
  rwa [Manifold.Orientation.neg_neg] at h

end HandleCalculus.ProjectiveTrisection

end
