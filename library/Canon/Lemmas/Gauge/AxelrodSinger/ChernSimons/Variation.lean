/-
The integral of the square of the curvature of a family is the change of the Chern–Simons integral.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.ChernSimons.LocalTransgression
import Canon.Lemmas.Gauge.AxelrodSinger.FamilyInterface
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth
import Canon.Lemmas.Manifold.Integral.CylinderStokes
import Canon.Lemmas.Manifold.Integral.ProductStokes
import Canon.Lemmas.Manifold3.KKT.Anomaly.DiagonalRate

/-!
# The variation of the gravitational Chern–Simons integral along family data

The one-form of family data is a connection on `ℝ × M`.  The square of its curvature, with the
parameter inserted, is a three-form on `M` for each value of the parameter, the integrand of the
faces where all points collapse.  Its integral over the parameter and `M` is the change of the
Chern–Simons integral, so for the connections of two framings at the ends a multiple of the change
of the gravitational Chern–Simons integral.

## Main definitions

* `Gauge.AxelrodSinger.connectionInChart`: the one-form of the data in a chart.
* `Gauge.AxelrodSinger.curvatureSquareForm`: the inserted square of the curvature.

## Main results

* `Gauge.AxelrodSinger.curvatureSquareForm_apply`: its reading in a chart.
* `Gauge.AxelrodSinger.intervalIntegral_curvatureSquareForm`: the change of the gravitational
  Chern–Simons integral.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory Manifold Module
open scoped Manifold ContDiff Topology
open Manifold3.KKT (curvature fourValue rateDirections)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}

/-- The one-form of family data in the chart at `x₀`, with the parameter. -/
def connectionInChart (α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (x₀ : M) (z : ℝ × EuclideanSpace ℝ (Fin 3)) :
    ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (α (z.1, (extChartAt (𝓡 3) x₀).symm z.2)).comp ((ContinuousLinearMap.fst ℝ ℝ E₃).prod
    ((tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z.2)
      ((extChartAt (𝓡 3) x₀).symm z.2)).comp (ContinuousLinearMap.snd ℝ ℝ E₃)))

/-- A component of the one-form of family data on the cylinder. -/
def dataComponent (α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) : (p : M × ℝ) → TangentSpace ((𝓡 3).prod 𝓘(ℝ)) p [⋀^Fin 1]→L[ℝ] ℝ := fun p =>
  ContinuousAlternatingMap.ofSubsingleton ℝ (E₃ × ℝ) ℝ (0 : Fin 1)
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp ((α (p.2, p.1)).comp
      ((ContinuousLinearMap.snd ℝ E₃ ℝ).prod (ContinuousLinearMap.fst ℝ E₃ ℝ))))

/-- The transgression of the square of the curvature on the cylinder. -/
def transgressionForm (α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (p : M × ℝ) → TangentSpace ((𝓡 3).prod 𝓘(ℝ)) p [⋀^Fin 3]→L[ℝ] ℝ :=
  wedgeOne _ (ContinuousLinearMap.mul ℝ ℝ) (dataComponent α 0) (extDeriv _ (dataComponent α 0)) +
    wedgeOne _ (ContinuousLinearMap.mul ℝ ℝ) (dataComponent α 1) (extDeriv _ (dataComponent α 1)) +
    wedgeOne _ (ContinuousLinearMap.mul ℝ ℝ) (dataComponent α 2) (extDeriv _ (dataComponent α 2)) +
    (2 : ℝ) • wedgeOne _ (ContinuousLinearMap.mul ℝ ℝ) (dataComponent α 0)
      (wedgeOne _ (ContinuousLinearMap.mul ℝ ℝ) (dataComponent α 1) (dataComponent α 2))

/-- The antisymmetrised square of the curvature with the parameter inserted, as a three-form on
the manifold. -/
def curvatureSquareForm (α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (t : ℝ) : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ :=
  (4 : ℝ) • cylinderInsertion (extDeriv ((𝓡 3).prod 𝓘(ℝ)) (transgressionForm α)) t

/-- The derivative of a function of the parameter and the place, the two exchanged. -/
theorem fderiv_comp_exchange {f : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {z : E₃} {t : ℝ}
    (hf : DifferentiableAt ℝ f (t, z)) (u : E₃ × ℝ) :
    fderiv ℝ (fun y : E₃ × ℝ => f (y.2, y.1)) (z, t) u = fderiv ℝ f (t, z) (u.2, u.1) := by
  have h := HasFDerivAt.comp (g := f) (f := fun y : E₃ × ℝ => (y.2, y.1)) (z, t) hf.hasFDerivAt
    (hasFDerivAt_snd.prodMk hasFDerivAt_fst)
  exact DFunLike.congr_fun h.fderiv u

theorem formInChartB_dataComponent (x₀ : M) {z : E₃} (hz : z ∈ (extChartAt (𝓡 3) x₀).target)
    (s t : ℝ) (i : Fin 3) (u : E₃ × ℝ) :
    formInChartB ((𝓡 3).prod 𝓘(ℝ)) (x₀, s) (dataComponent α i) (z, t) ![u] =
      connectionInChart α x₀ (t, z) (u.2, u.1) i := by
  rw [formInChartB_cylinder _ x₀ hz s t]
  rfl

/-- The components of the connection of a frame as a vector. -/
theorem frameConnectionVector_apply {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (x : M)
    (v : TangentSpace (𝓡 3) x) (i : Fin 3) :
    frameConnectionVector he x v i = frameConnectionEntry he (i + 2) (i + 1) x ![v] := by
  have h : ∀ (a : Fin 3 → E₃ →L[ℝ] ℝ) (w : E₃),
      (∑ k, (a k).smulRight (EuclideanSpace.single k (1 : ℝ))) w i = a i w := fun a w => by
    fin_cases i <;> simp [Fin.sum_univ_three]
  have hv : (fun _ : Fin 1 => v) = ![v] := funext fun k => by fin_cases k; rfl
  rw [← hv]
  exact h (fun k => (ContinuousAlternatingMap.ofSubsingleton ℝ E₃ ℝ (0 : Fin 1)).symm
    (show E₃ [⋀^Fin 1]→L[ℝ] ℝ from frameConnectionEntry he (k + 2) (k + 1) x)) v

variable (hα : ∀ x₀ : M, ContDiffOn ℝ ∞ (connectionInChart α x₀)
  (univ ×ˢ (extChartAt (𝓡 3) x₀).target))
include hα

theorem isSmoothForm_dataComponent (i : Fin 3) :
    IsSmoothForm ((𝓡 3).prod 𝓘(ℝ)) (dataComponent α i) := by
  rintro ⟨x₀, s⟩
  rw [extChartAt_cylinder_target]
  let Φ : (ℝ × E₃ →L[ℝ] E₃) →L[ℝ] (E₃ × ℝ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (E₃ × ℝ) E₃ ℝ (EuclideanSpace.proj (𝕜 := ℝ) i)).comp
      ((ContinuousLinearMap.compL ℝ (E₃ × ℝ) (ℝ × E₃) E₃).flip
        ((ContinuousLinearMap.snd ℝ E₃ ℝ).prod (ContinuousLinearMap.fst ℝ E₃ ℝ)))
  refine ((((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E₃ × ℝ) (F := ℝ)
    (0 : Fin 1)).contDiff.comp Φ.contDiff).comp_contDiffOn ((hα x₀).comp
      (contDiff_snd.prodMk contDiff_fst).contDiffOn fun q hq => ⟨mem_univ _, hq.1⟩))).congr ?_
  rintro ⟨z, t⟩ ⟨hz, -⟩
  refine ContinuousAlternatingMap.ext_fin_one fun u => ?_
  rw [formInChartB_dataComponent x₀ hz]
  rfl

theorem isSmoothForm_transgressionForm :
    IsSmoothForm ((𝓡 3).prod 𝓘(ℝ)) (transgressionForm α) :=
  ((((isSmoothForm_dataComponent hα 0).wedgeOne _ (isSmoothForm_dataComponent hα 0).extDeriv).add
    ((isSmoothForm_dataComponent hα 1).wedgeOne _ (isSmoothForm_dataComponent hα 1).extDeriv)).add
    ((isSmoothForm_dataComponent hα 2).wedgeOne _ (isSmoothForm_dataComponent hα 2).extDeriv)).add
    (((isSmoothForm_dataComponent hα 0).wedgeOne _ ((isSmoothForm_dataComponent hα 1).wedgeOne _
      (isSmoothForm_dataComponent hα 2))).const_smul 2)

theorem isSmoothForm_curvatureSquareForm (t : ℝ) :
    IsSmoothForm (𝓡 3) (curvatureSquareForm α t) :=
  ((isSmoothForm_transgressionForm hα).extDeriv.cylinderInsertion t).const_smul 4

/-- The differential of a component in a product chart. -/
theorem formInChartB_extDeriv_dataComponent (x₀ : M) {z : E₃}
    (hz : z ∈ (extChartAt (𝓡 3) x₀).target) (t : ℝ) (i : Fin 3) (u v : E₃ × ℝ) :
    formInChartB ((𝓡 3).prod 𝓘(ℝ)) (x₀, (0 : ℝ)) (extDeriv _ (dataComponent α i)) (z, t) ![u, v] =
      connectionDifferential (connectionInChart α x₀) (t, z) i (u.2, u.1) (v.2, v.1) := by
  have hopen : IsOpen ((extChartAt (𝓡 3) x₀).target ×ˢ (univ : Set ℝ)) :=
    (isOpen_extChartAt_target x₀).prod isOpen_univ
  set w := formInChartB ((𝓡 3).prod 𝓘(ℝ)) (x₀, (0 : ℝ)) (dataComponent α i) with hw
  have hwd : DifferentiableAt ℝ w (z, t) :=
    (((isSmoothForm_dataComponent hα i).contDiffOn_cylinder x₀).differentiableOn
      (by simp)).differentiableAt (hopen.mem_nhds ⟨hz, mem_univ t⟩)
  have ha : DifferentiableAt ℝ (connectionInChart α x₀) (t, z) :=
    ((hα x₀).differentiableOn (by simp)).differentiableAt
      ((isOpen_univ.prod (isOpen_extChartAt_target x₀)).mem_nhds ⟨mem_univ t, hz⟩)
  have hfd : ∀ u v : E₃ × ℝ, fderiv ℝ (fun y => w y ![v]) (z, t) u =
      fderiv ℝ (connectionInChart α x₀) (t, z) (u.2, u.1) (v.2, v.1) i := fun u v => by
    have hev : (fun y => w y ![v]) =ᶠ[𝓝 (z, t)]
        fun y => connectionInChart α x₀ (y.2, y.1) (v.2, v.1) i :=
      Filter.eventually_of_mem (hopen.mem_nhds ⟨hz, mem_univ t⟩) fun y hy =>
        formInChartB_dataComponent x₀ hy.1 0 y.2 i v
    let L : (ℝ × E₃ →L[ℝ] E₃) →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (ContinuousLinearMap.apply ℝ E₃ ((v.2, v.1) : ℝ × E₃))
    rw [hev.fderiv_eq]
    refine (fderiv_comp_exchange (f := fun y => L (connectionInChart α x₀ y))
      (L.differentiableAt.comp (t, z) ha) u).trans ?_
    exact DFunLike.congr_fun (L.hasFDerivAt.comp (t, z) ha.hasFDerivAt).fderiv (u.2, u.1)
  rw [formInChart_extDeriv (isSmoothForm_dataComponent hα i) _
    (by rw [extChartAt_cylinder_target]; exact ⟨hz, mem_univ t⟩),
    ModelWithCorners.Boundaryless.range_eq_univ, extDerivWithin_univ, _root_.extDeriv_apply hwd,
    Fin.sum_univ_two]
  have r0 : Fin.removeNth (0 : Fin 2) ![u, v] = ![v] := by funext j; fin_cases j; rfl
  have r1 : Fin.removeNth (1 : Fin 2) ![u, v] = ![u] := by funext j; fin_cases j; rfl
  rw [r0, r1, connectionDifferential_apply, ← hfd u v, ← hfd v u]
  simp [sub_eq_add_neg]

/-- The transgression in a product chart. -/
theorem formInChartB_transgressionForm (x₀ : M) {z : E₃}
    (hz : z ∈ (extChartAt (𝓡 3) x₀).target) (t : ℝ) (u v w : E₃ × ℝ) :
    formInChartB ((𝓡 3).prod 𝓘(ℝ)) (x₀, (0 : ℝ)) (transgressionForm α) (z, t) ![u, v, w] =
      transgressionValue (connectionInChart α x₀) (t, z) (u.2, u.1) (v.2, v.1) (w.2, w.1) := by
  simp only [transgressionForm, formInChart_add, formInChart_smul, formInChart_wedgeOne,
    Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have h₁ : ∀ (a b : (E₃ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) (u v : E₃ × ℝ),
      wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) a b ![u, v] = a ![u] * b ![v] - a ![v] * b ![u] :=
    fun a b u v => ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply_one _ a b u v
  have h₂ : ∀ (a : (E₃ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) (b : (E₃ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ) (u v w : E₃ × ℝ),
      wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) a b ![u, v, w] =
        a ![u] * b ![v, w] - a ![v] * b ![u, w] + a ![w] * b ![u, v] :=
    fun a b u v w => ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply_two _ a b u v w
  simp only [h₁, h₂,
    formInChartB_extDeriv_dataComponent hα x₀ hz t, formInChartB_dataComponent x₀ hz 0 t,
    transgressionValue, Fin.sum_univ_three]

/-- **The square of the curvature in a chart**, on the parameter and three vectors. -/
theorem curvatureSquareForm_apply (x₀ : M) {z : E₃} (hz : z ∈ (extChartAt (𝓡 3) x₀).target)
    (t : ℝ) (v : Fin 3 → E₃) :
    formInChartB (𝓡 3) x₀ (curvatureSquareForm α t) z v =
      ∑ i, fourValue
        (curvature (connectionInChart α x₀ (t, z)).toLinearMap
          (connectionDifferential (connectionInChart α x₀) (t, z)) i)
        (curvature (connectionInChart α x₀ (t, z)).toLinearMap
          (connectionDifferential (connectionInChart α x₀) (t, z)) i) (rateDirections v) := by
  have hopen : IsOpen ((extChartAt (𝓡 3) x₀).target ×ˢ (univ : Set ℝ)) :=
    (isOpen_extChartAt_target x₀).prod isOpen_univ
  have hopen' : IsOpen ((univ : Set ℝ) ×ˢ (extChartAt (𝓡 3) x₀).target) :=
    isOpen_univ.prod (isOpen_extChartAt_target x₀)
  set w := formInChartB ((𝓡 3).prod 𝓘(ℝ)) (x₀, (0 : ℝ)) (transgressionForm α) with hw
  have hwd : DifferentiableAt ℝ w (z, t) :=
    (((isSmoothForm_transgressionForm hα).contDiffOn_cylinder x₀).differentiableOn
      (by simp)).differentiableAt (hopen.mem_nhds ⟨hz, mem_univ t⟩)
  have ha : ContDiffAt ℝ 2 (connectionInChart α x₀) (t, z) :=
    ((hα x₀).contDiffAt (hopen'.mem_nhds ⟨mem_univ t, hz⟩)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hτ : ∀ a b c : E₃ × ℝ, DifferentiableAt ℝ
      (fun y => transgressionValue (connectionInChart α x₀) y (a.2, a.1) (b.2, b.1) (c.2, c.1))
      (t, z) := fun a b c => by
    have hev : (fun y => transgressionValue (connectionInChart α x₀) y (a.2, a.1) (b.2, b.1)
        (c.2, c.1)) =ᶠ[𝓝 (t, z)] fun y => w (y.2, y.1) ![a, b, c] :=
      Filter.eventually_of_mem (hopen'.mem_nhds ⟨mem_univ t, hz⟩) fun y hy => by
        beta_reduce
        rw [hw, formInChartB_transgressionForm hα x₀ hy.2]
    have hswap : DifferentiableAt ℝ (fun y : ℝ × E₃ => (y.2, y.1)) (t, z) :=
      differentiableAt_snd.prodMk differentiableAt_fst
    exact ((ContinuousAlternatingMap.apply ℝ (E₃ × ℝ) ℝ ![a, b, c]).differentiableAt.comp (t, z)
      (DifferentiableAt.comp (g := w) (t, z) hwd hswap)).congr_of_eventuallyEq hev
  have hfd : ∀ e a b c : E₃ × ℝ, fderiv ℝ (fun y => w y ![a, b, c]) (z, t) e =
      fderiv ℝ (fun y => transgressionValue (connectionInChart α x₀) y (a.2, a.1) (b.2, b.1)
        (c.2, c.1)) (t, z) (e.2, e.1) := fun e a b c => by
    have hev : (fun y => w y ![a, b, c]) =ᶠ[𝓝 (z, t)] fun y : E₃ × ℝ =>
        transgressionValue (connectionInChart α x₀) (y.2, y.1) (a.2, a.1) (b.2, b.1) (c.2, c.1) :=
      Filter.eventually_of_mem (hopen.mem_nhds ⟨hz, mem_univ t⟩) fun y hy => by
        beta_reduce
        rw [hw, ← formInChartB_transgressionForm hα x₀ hy.1]
    rw [hev.fderiv_eq]
    exact fderiv_comp_exchange
      (f := fun y => transgressionValue (connectionInChart α x₀) y (a.2, a.1) (b.2, b.1) (c.2, c.1))
      (hτ a b c) e
  rw [curvatureSquareForm, formInChart_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    formInChartB_cylinderInsertion x₀ hz t, timeInsertion_apply,
    formInChart_extDeriv (isSmoothForm_transgressionForm hα) _
      (by rw [extChartAt_cylinder_target]; exact ⟨hz, mem_univ t⟩),
    ModelWithCorners.Boundaryless.range_eq_univ, extDerivWithin_univ, _root_.extDeriv_apply hwd,
    Fin.sum_univ_four, sum_fourValue_curvature ha]
  set v' : Fin 4 → E₃ × ℝ := Fin.cons (0, 1) fun i => (v i, 0)
  have r0 : Fin.removeNth (0 : Fin 4) v' = ![v' 1, v' 2, v' 3] := by
    funext j; fin_cases j <;> rfl
  have r1 : Fin.removeNth (1 : Fin 4) v' = ![v' 0, v' 2, v' 3] := by
    funext j; fin_cases j <;> rfl
  have r2 : Fin.removeNth (2 : Fin 4) v' = ![v' 0, v' 1, v' 3] := by
    funext j; fin_cases j <;> rfl
  have r3 : Fin.removeNth (3 : Fin 4) v' = ![v' 0, v' 1, v' 2] := by
    funext j; fin_cases j <;> rfl
  have hY : ∀ k, rateDirections v k = ((v' k).2, (v' k).1) := fun k => by
    refine Fin.cases ?_ (fun j => ?_) k <;> rfl
  simp only [r0, r1, r2, r3, hfd, hY, smul_eq_mul]
  norm_num
  ring

variable [T2Space M] [CompactSpace M]

/-- **The integral of the square of the curvature** is the change of the integral of the
transgression. -/
theorem intervalIntegral_curvatureSquareForm_eq_sub (o : Manifold.Orientation (𝓡 3) M) (a b : ℝ) :
    ∫ t in a..b, Manifold.integral (𝓡 3) o (curvatureSquareForm α t) =
      4 * (Manifold.integral (𝓡 3) o
          (pullback (𝓡 3) ((𝓡 3).prod 𝓘(ℝ)) (fun y : M => (y, b)) (transgressionForm α)) -
        Manifold.integral (𝓡 3) o
          (pullback (𝓡 3) ((𝓡 3).prod 𝓘(ℝ)) (fun y : M => (y, a)) (transgressionForm α))) := by
  have h3 : 2 + 1 = finrank ℝ E₃ := finrank_euclideanSpace_fin.symm
  simp only [curvatureSquareForm, integral_smul_top o h3, smul_eq_mul,
    intervalIntegral.integral_const_mul]
  rw [intervalIntegral_integral_extDeriv_cylinder o h3 (isSmoothForm_transgressionForm hα)]

omit [T2Space M] [CompactSpace M] in
/-- Where the data are the connection of a frame, the transgression restricts to minus one half of
the Chern–Simons form of the connection matrix. -/
theorem pullback_transgressionForm {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {t : ℝ}
    (hend : ∀ x (v : E₃), α (t, x) (0, v) = frameConnectionVector he x v) :
    matrixChernSimonsForm (frameConnectionEntry he) =
      (-2 : ℝ) • pullback (𝓡 3) ((𝓡 3).prod 𝓘(ℝ)) (fun y : M => (y, t)) (transgressionForm α) := by
  have hskew : ∀ i j, frameConnectionEntry he i j = (-1 : ℝ) • frameConnectionEntry he j i :=
    fun i j => funext fun x => ContinuousAlternatingMap.ext_fin_one fun v => by
      have hs : ∀ a b c, structureFunction he a b c x = -structureFunction he b a c x :=
        fun a b c => by
          simp only [structureFunction]
          rw [VectorField.mlieBracket_swap_apply, map_neg]
      have h : ∀ l, frameLeviCivitaCoeff he l j i x = -frameLeviCivitaCoeff he l i j x :=
        fun l => by
          simp only [frameLeviCivitaCoeff]
          rw [hs l i j, hs i j l, hs j l i]
          ring
      show (∑ l, frameLeviCivitaCoeff he l j i x • he.coeff l x) v =
        (-1 : ℝ) • (∑ l, frameLeviCivitaCoeff he l i j x • he.coeff l x) v
      simp [h, LinearMap.sum_apply, Finset.sum_neg_distrib]
  have hslice : ∀ i, pullback (𝓡 3) ((𝓡 3).prod 𝓘(ℝ)) (fun y : M => (y, t)) (dataComponent α i) =
      frameConnectionEntry he (i + 2) (i + 1) := fun i =>
    funext fun x => ContinuousAlternatingMap.ext_fin_one fun v => by
      rw [pullback_slice_apply]
      exact (congrArg (fun y : E₃ => y i) (hend x v)).trans (frameConnectionVector_apply he x v i)
  have hd : ∀ i, pullback (𝓡 3) ((𝓡 3).prod 𝓘(ℝ)) (fun y : M => (y, t))
      (extDeriv ((𝓡 3).prod 𝓘(ℝ)) (dataComponent α i)) =
        extDeriv (𝓡 3) (frameConnectionEntry he (i + 2) (i + 1)) := fun i => by
    rw [← extDeriv_pullback (isSmoothForm_dataComponent hα i) (contMDiff_slice t), hslice i]
  have hz : ∀ i, frameConnectionEntry he i i = 0 := fun i => by
    have h := hskew i i
    funext x
    have hx := congrFun h x
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hv := DFunLike.congr_fun hx v
    simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hv
    show frameConnectionEntry he i i x v = 0
    linarith
  have hz' : extDeriv (𝓡 3) (0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) = 0 := by
    simpa using Manifold.extDeriv_smul (I := 𝓡 3) (0 : ℝ) (frameConnectionEntry he 0 0)
  simp only [transgressionForm, pullback_add, pullback_smul, pullback_wedgeOne, hslice, hd]
  funext x
  refine ContinuousAlternatingMap.ext fun m => ?_
  obtain ⟨u, v, w, rfl⟩ : ∃ u v w, m = ![u, v, w] :=
    ⟨m 0, m 1, m 2, funext fun k => by fin_cases k <;> rfl⟩
  simp only [matrixChernSimonsForm, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, wedgeOne_apply_two,
    wedgeOne_apply_one, ContinuousLinearMap.mul_apply', smul_eq_mul]
  simp only [show (0 : Fin 3) + 2 = 2 from rfl, show (0 : Fin 3) + 1 = 1 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    hz, hz', hskew 1 2, hskew 2 0, hskew 0 1, Manifold.extDeriv_smul, Pi.smul_apply,
    Pi.zero_apply, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.coe_zero,
    smul_eq_mul]
  ring

/-- **The change of the gravitational Chern–Simons integral.**  If at both ends the data are the
connections of frames with Chern–Simons integrals `s₀` and `s₁`, the integral of the square of
the curvature is `-16 π² (s₁ - s₀)`. -/
theorem intervalIntegral_curvatureSquareForm (o : Manifold.Orientation (𝓡 3) M) {a b s₀ s₁ : ℝ}
    {e₀ e₁ : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he₀ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₀ univ)
    (he₁ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₁ univ)
    (hend₀ : ∀ x (v : E₃), α (a, x) (0, v) = frameConnectionVector he₀ x v)
    (hend₁ : ∀ x (v : E₃), α (b, x) (0, v) = frameConnectionVector he₁ x v)
    (h₀ : s₀ = 1 / (8 * Real.pi ^ 2) *
      Manifold.integral (𝓡 3) o (matrixChernSimonsForm (frameConnectionEntry he₀)))
    (h₁ : s₁ = 1 / (8 * Real.pi ^ 2) *
      Manifold.integral (𝓡 3) o (matrixChernSimonsForm (frameConnectionEntry he₁))) :
    ∫ t in a..b, Manifold.integral (𝓡 3) o (curvatureSquareForm α t) =
      -(16 * Real.pi ^ 2) * (s₁ - s₀) := by
  have h3 : 3 = finrank ℝ E₃ := finrank_euclideanSpace_fin.symm
  rw [intervalIntegral_curvatureSquareForm_eq_sub hα o a b, h₀, h₁,
    pullback_transgressionForm hα he₀ hend₀, pullback_transgressionForm hα he₁ hend₁,
    integral_smul_top o h3, integral_smul_top o h3]
  simp only [smul_eq_mul]
  field_simp
  ring

end Gauge.AxelrodSinger

end
