/-
The neck of a standard cobordism as a chart with a metric and an almost complex structure.
-/
import Canon.Lemmas.GaugeAnalysis.ProductField
import Canon.Lemmas.FurtherProofs.Excision.StandardFrame.Sides

/-!
# The chart of the neck

In the coordinates `(x, y, a, b)` of the neck of a standard cobordism let `J ∂x = ∂y` and
`J ∂a = ∂b`, with the metric `f (dx² + dy²) + da² + db²`, for a positive function `f` of
`x² + y²` that is `4 (x² + y²)` off a small disc.  The square carries `J` to the structure that
sends time to the height, and off the small disc the metric to that of the line times the flat
metric of the angles and the height.

## Main definitions

* `FarTopology.Excision.neckChart`: the chart of the neck.
* `FarTopology.Excision.SpaceChart.flat`: the angles and the height as coordinates of a collar.

## Main results

* `FarTopology.Excision.isComplexChange_squareMap`, `FarTopology.Excision.isChange_squareMap`.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb InstantonWeb.CylinderModel GaugeAnalysis GaugeAnalysis.ProductField
open InstantonWeb.FlatModel (mem_signGroup_empty one_mem_signGroup signAct_one isFree_empty)
open GaugeAnalysis.ExcisionCylinderDatum (structureOf standardStructure root_mul_structureOf)

noncomputable section

namespace FarTopology.Excision

/-- A positive function that is `4 s` for `s ≥ 1 / 2`. -/
def neckScale (s : ℝ) : ℝ := 1 + Real.smoothTransition (4 * s - 1) * (4 * s - 1)

theorem neckScale_pos (s : ℝ) : 0 < neckScale s := by
  unfold neckScale
  rcases le_total (4 * s - 1) 0 with h | h
  · simp [Real.smoothTransition.zero_of_nonpos h]
  · have := mul_nonneg (Real.smoothTransition.nonneg (4 * s - 1)) h
    linarith

theorem neckScale_eq {s : ℝ} (hs : 1 / 2 ≤ s) : neckScale s = 4 * s := by
  rw [neckScale, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem contDiff_neckScale : ContDiff ℝ ∞ neckScale := by
  have h : ContDiff ℝ ∞ fun s : ℝ => 4 * s - 1 := by fun_prop
  exact contDiff_const.add ((Real.smoothTransition.contDiff.comp h).mul h)

/-- The passage from the neck to time, angles and height. -/
def squareMap (z : Coord 4) : Coord 4 :=
  WithLp.toLp 2 ![z 0 ^ 2 - z 1 ^ 2, z 2, z 3, 2 * z 0 * z 1]

theorem contDiff_squareMap : ContDiff ℝ ∞ squareMap := by
  refine contDiff_piLp' 2 fun k => ?_
  fin_cases k <;> simp [squareMap] <;> fun_prop

theorem jacobian_squareMap (z : Coord 4) : jacobian squareMap z =
    !![2 * z 0, -(2 * z 1), 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 2 * z 1, 2 * z 0, 0, 0] := by
  have hp : ∀ m : Fin 4, HasFDerivAt (fun y : Coord 4 => y m)
      (EuclideanSpace.proj m : Coord 4 →L[ℝ] ℝ) z := fun m =>
    (EuclideanSpace.proj m : Coord 4 →L[ℝ] ℝ).hasFDerivAt
  ext a b
  have e : jacobian squareMap z a b =
      fderiv ℝ (fun y => squareMap y a) z (EuclideanSpace.single b 1) := by
    rw [show (fun y => squareMap y a) = (EuclideanSpace.proj a : Coord 4 →L[ℝ] ℝ) ∘ squareMap
        from rfl, ((EuclideanSpace.proj a : Coord 4 →L[ℝ] ℝ).hasFDerivAt.comp z
        (contDiff_squareMap.differentiable (by simp) z).hasFDerivAt).fderiv]
    rfl
  rw [e]
  fin_cases a
  · have h : HasFDerivAt (fun y => squareMap y 0) _ z := ((hp 0).pow 2).sub ((hp 1).pow 2)
    simp only [Fin.zero_eta, h.fderiv]
    fin_cases b <;> simp
  · have h : HasFDerivAt (fun y => squareMap y 1) _ z := hp 2
    simp only [Fin.mk_one, h.fderiv]
    fin_cases b <;> simp
  · have h : HasFDerivAt (fun y => squareMap y 2) _ z := hp 3
    simp only [Fin.reduceFinMk, h.fderiv]
    fin_cases b <;> simp
  · have h : HasFDerivAt (fun y => squareMap y 3) _ z := ((hp 0).const_mul 2).mul (hp 1)
    simp only [Fin.reduceFinMk, h.fderiv]
    fin_cases b <;> simp [mul_comm]

/-- The angles and the height as coordinates of a collar, with the flat metric and the direction of
the height. -/
def SpaceChart.flat {M : Type} (c : TorusLine → M) : SpaceChart M :=
  ⟨c ∘ torusCoord, fun _ => 1, fun _ => EuclideanSpace.single 2 1⟩

theorem blockOne_one : blockOne (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  ext a b
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    simp [blockOne, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem structureOf_one (ξ : Fin 3 → ℝ) : structureOf 1 ξ = standardStructure ξ := by
  simpa [blockOne_one] using root_mul_structureOf (C := 1) (by simp) ξ

variable {X X' : TwistedLink} {D : TorusExcision X X'} (S : D.StandardCobordism)

/-- The chart of the neck. -/
def neckChart : FramedChart 4 S.W where
  chart := S.neck ∘ neckParam
  gram z := gramMatrix (neckScale (z 0 ^ 2 + z 1 ^ 2)) 1
  field _ := structureMatrix 1

theorem isLocalDiffeomorph_neckChart : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (neckChart S).chart :=
  fun z => IsLocalDiffeomorphAt.comp _ _ (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
    (by simp) BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun y => contMDiff_neckParam y) (bijective_mfderiv_neckParam z))
    (S.isLocalDiffeomorph_neck _)

/-- A small ball in the coordinates of the neck. -/
def neckPiece (x : Coord 4) {r : ℝ} (hr : r ≤ 1) : FramedPiece S.surface where
  toFramedChart := neckChart S
  axes := ∅
  domain := Metric.ball x r
  isOpen_domain := Metric.isOpen_ball
  convex_domain := convex_ball x r
  stable_domain s hs z hz := by simpa [mem_signGroup_empty.1 hs] using hz
  continuousOn_chart := (isLocalDiffeomorph_neckChart S).contMDiff.continuous.continuousOn
  isOpen_image U hU _ := (isLocalDiffeomorph_neckChart S).isOpenMap U hU
  chart_eq_iff z hz y hy := by
    constructor
    · intro h
      refine ⟨1, one_mem_signGroup _, ?_⟩
      rw [signAct_one]
      exact (eq_of_exp_eq (exp_eq_of_neckParam_eq (S.injective_neck h))
        (by linarith [dist_triangle_right z y x, Metric.mem_ball.1 hz, Metric.mem_ball.1 hy])).symm
    · rintro ⟨s, hs, rfl⟩
      simp [mem_signGroup_empty.1 hs]
  chart_mem_iff z _ := iff_of_false (neck_notMem_surface S _) (by simp [isFree_empty])
  contMDiffAt_chart z _ _ := (isLocalDiffeomorph_neckChart S).contMDiff z
  bijective_mfderiv z _ _ :=
    ((isLocalDiffeomorph_neckChart S z).mfderivToContinuousLinearEquiv (by simp)).bijective
  contDiffOn_gram μ ν := by
    have h : ContDiff ℝ ∞ fun z : Coord 4 => neckScale (z 0 ^ 2 + z 1 ^ 2) :=
      contDiff_neckScale.comp (by fun_prop)
    refine ContDiff.contDiffOn ?_
    fin_cases μ <;> fin_cases ν <;> simp [neckChart, gramMatrix, Matrix.diagonal] <;>
      first | exact contDiff_const | exact h
  posDef_gram z _ := Matrix.PosDef.diagonal fun m => by
    have := neckScale_pos (z 0 ^ 2 + z 1 ^ 2)
    fin_cases m <;> simp <;> positivity
  contDiffOn_field _ _ := contDiffOn_const
  square _ _ := structureMatrix_sq one_ne_zero
  orthogonal _ _ := structureMatrix_orthogonal one_ne_zero
  positive _ _ := structureMatrix_positive one_pos

variable {S} {M : Type} {E : ℝ × M → S.W} {c : TorusLine → M} {z : Coord 4}

theorem isComplexChange_squareMap (h : S.neck (neckParam z) =
      E ((planePart z ^ 2).re, c ((Circle.exp (z 2), Circle.exp (z 3)), (planePart z ^ 2).im))) :
    (neckChart S).IsComplexChange ((SpaceChart.flat c).timed E) squareMap z := by
  refine ⟨contDiff_squareMap.contDiffAt, ?_, ?_⟩
  · rw [re_sq_planePart, im_sq_planePart] at h
    exact h.symm
  · rw [jacobian_squareMap]
    show _ = structureOf 1 (fun k => EuclideanSpace.single (2 : Fin 3) (1 : ℝ) k) * _
    rw [structureOf_one]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [neckChart, structureMatrix, standardStructure, Matrix.mul_apply, Fin.sum_univ_four]

theorem isChange_squareMap (hz : 1 / 2 ≤ z 0 ^ 2 + z 1 ^ 2) (h : S.neck (neckParam z) =
      E ((planePart z ^ 2).re, c ((Circle.exp (z 2), Circle.exp (z 3)), (planePart z ^ 2).im))) :
    (neckChart S).IsChange ((SpaceChart.flat c).timed E) squareMap z := by
  refine ⟨isComplexChange_squareMap h, ?_⟩
  show _ * blockOne 1 * _ = gramMatrix _ 1
  rw [jacobian_squareMap, blockOne_one, neckScale_eq hz]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [gramMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

end FarTopology.Excision
