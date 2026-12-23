/-
The form on a face in a chart.
-/
import Canon.Lemmas.Jacobi.Invariance.ChartStokes
import Canon.Lemmas.Jacobi.Invariance.FaceEdge
import Canon.Lemmas.Jacobi.Invariance.FaceKernel

/-!
# The form on a face in a chart

In a chart about a point of a face the wall coordinate is stationary along the face, and the form
on the face in a gauge is the determinant of the coordinates, the gauge taking the place of the
wall coordinate, times the form on the wall.

## Main results

* `Jacobi.Invariance.Face.fderiv_coordinate_eq_zero`
* `Jacobi.Invariance.Face.density_chart`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space Config configBasis pairForm pairForm_apply)
open Compactification (BlowupSpace)

variable {t s : ℕ} {Γ : CurveFamily} {u₀ : ℝ}

/-- A linear map between the frames multiplies the product of forms by its determinant. -/
theorem formValue_comp_det {D : Diagram (Fin t) (Fin s)} {T : Finset (HalfEdge (Fin t) (Fin s))}
    (hT : D.IsEdgeDirection T) {M : Type*} [AddCommGroup M] [Module ℝ M]
    (y : HalfEdge (Fin t) (Fin s) → Space) (L : HalfEdge (Fin t) (Fin s) → M →ₗ[ℝ] Space)
    (j : Config t s →ₗ[ℝ] M) (A : Config t s →ₗ[ℝ] Config t s) :
    formValue D hT y L (fun b => j (A (configBasis b))) =
      LinearMap.det A * formValue D hT y L (fun b => j (configBasis b)) := by
  have e : ∀ B : Config t s →ₗ[ℝ] Config t s,
      formValue D hT y L (fun b => j (B (configBasis b))) =
        formValue D hT y (fun h => ((L h).comp j).comp B) configBasis := fun B => by
    simp [formValue, pairForm_apply]
  have e1 := e LinearMap.id
  simp only [LinearMap.id_apply, LinearMap.comp_id] at e1
  rw [e A, e1]
  simp only [formValue, Convergence.pairForm_comp]
  ring

namespace Face

variable (F : Face t s) (K : CornerChart (HalfEdge (Fin t) (Fin s)) (compactified Γ u₀ t s))

/-- The coordinates of the points of a face in a chart. -/
def coordinates (c : Config t s) : HalfEdge (Fin t) (Fin s) → ℝ := K.g (F.point Γ u₀ (0, c))

/-- The points of a face in a chart. -/
def chartPoints : Set (Config t s) :=
  {c | c ∈ F.domain (Γ.curve u₀) ∧ F.point Γ u₀ (0, c) ∈ K.O}

variable {F K}

theorem contDiffAt_point_zero {c : Config t s} (hc : c ∈ F.domain (Γ.curve u₀)) :
    ContDiffAt ℝ ∞ (fun c => F.point Γ u₀ (0, c)) c :=
  ((F.contDiffOn_point Γ u₀).contDiffAt ((F.isOpen_regular Γ u₀).mem_nhds
    (F.mem_regular Γ u₀ hc))).comp c (contDiffAt_const.prodMk contDiffAt_id)

theorem isOpen_chartPoints : IsOpen (F.chartPoints K) := by
  refine isOpen_iff_mem_nhds.2 fun c hc => inter_mem ((F.isOpen_domain Γ u₀).mem_nhds hc.1) ?_
  exact (contDiffAt_point_zero hc.1).continuousAt.preimage_mem_nhds (K.isOpen_O.mem_nhds hc.2)

theorem mem_chart {c : Config t s} (hc : c ∈ F.chartPoints K) :
    F.point Γ u₀ (0, c) ∈ compactified Γ u₀ t s ∩ K.O :=
  ⟨F.point_mem Γ u₀ hc.1, hc.2⟩

theorem contDiffAt_coordinates {c : Config t s} (hc : c ∈ F.chartPoints K) :
    ContDiffAt ℝ ∞ (F.coordinates K) c :=
  (K.contDiffOn_g.contDiffAt (K.isOpen_O.mem_nhds hc.2)).comp c (contDiffAt_point_zero hc.1)

/-- A coordinate that vanishes at a point of a face is stationary there along the face. -/
theorem fderiv_coordinate_eq_zero {c : Config t s} (hc : c ∈ F.chartPoints K)
    {j : HalfEdge (Fin t) (Fin s)} (hj : F.coordinates K c j = 0) (a : Config t s) :
    fderiv ℝ (F.coordinates K) c a j = 0 := by
  have hmin : IsLocalMin (fun c => F.coordinates K c j) c := by
    filter_upwards [isOpen_chartPoints.mem_nhds hc] with c' hc'
    rw [hj]
    exact (K.g_mem _ (mem_chart hc')).2 j
  have hd : DifferentiableAt ℝ (F.coordinates K) c :=
    (contDiffAt_coordinates hc).differentiableAt (by simp)
  have h : HasFDerivAt (fun c => F.coordinates K c j)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : HalfEdge (Fin t) (Fin s) => ℝ) j).comp
        (fderiv ℝ (F.coordinates K) c)) c :=
    HasFDerivAt.comp (g := fun y : HalfEdge (Fin t) (Fin s) → ℝ => y j) (f := F.coordinates K) c
      (hasFDerivAt_apply j _) hd.hasFDerivAt
  exact DFunLike.congr_fun (hmin.hasFDerivAt_eq_zero h) a

variable (F)

/-- The differential of the coordinates with that of the gauge in the place of the wall
coordinate. -/
def gaugedDerivative (K : CornerChart (HalfEdge (Fin t) (Fin s)) (compactified Γ u₀ t s))
    (ρ : Config t s → ℝ) (j : HalfEdge (Fin t) (Fin s)) (c : Config t s) :
    Config t s →L[ℝ] Config t s :=
  (configVec (t := t) (s := s)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun b => if b = j then fderiv ℝ ρ c else
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : HalfEdge (Fin t) (Fin s) => ℝ) b).comp
        (fderiv ℝ (F.coordinates K) c))

variable {F}

theorem configVec_gaugedDerivative (ρ : Config t s → ℝ) (j : HalfEdge (Fin t) (Fin s))
    (c a : Config t s) :
    configVec (F.gaugedDerivative K ρ j c a) =
      Function.update (fderiv ℝ (F.coordinates K) c a) j (fderiv ℝ ρ c a) := by
  rw [gaugedDerivative, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  funext b
  by_cases hb : b = j <;> simp [hb]

variable {V : Variation Γ u₀} {D : Diagram (Fin t) (Fin s)}
  {T : Finset (HalfEdge (Fin t) (Fin s))}

/-- **The form on a face in a chart.** -/
theorem density_chart (hD : D.IsLoopFree) (hT : D.IsEdgeDirection T) (K : EdgeChart V D)
    {c : Config t s} (hc : c ∈ F.chartPoints K.toCornerChart) (ρ : Config t s → ℝ)
    {j : HalfEdge (Fin t) (Fin s)} (hj : F.coordinates K.toCornerChart c j = 0) :
    F.density V D hT ρ c = (F.gaugedDerivative K.toCornerChart ρ j c).det *
      K.flux hT j (u₀, F.coordinates K.toCornerChart c) := by
  set Y := F.coordinates K.toCornerChart
  set x := Y c
  obtain ⟨hxU, -⟩ := K.g_mem _ (mem_chart hc)
  set P : HalfEdge (Fin t) (Fin s) → ℝ × Config t s → Space := fun h q =>
    ‖F.restDiff (Γ.curve u₀) D h q.2‖⁻¹ • F.edgeDiff V D h q with hPdef
  have hev : ∀ h, P h =ᶠ[𝓝 (u₀, c)] fun q => K.dir h (q.1, Y q.2) := by
    intro h
    filter_upwards [(V.isOpen_J.prod isOpen_chartPoints).mem_nhds
      (show (u₀, c) ∈ V.J ×ˢ F.chartPoints K.toCornerChart from ⟨V.mem_J, hc⟩)] with q hq
    simp only [P, EdgeChart.dir, Y, coordinates]
    rw [K.e_g _ (mem_chart hq.2), F.direction_point hD K hq.2.1 (K.subset_W hq.2.2) hq.1]
  have hY : HasFDerivAt (fun q : ℝ × Config t s => (q.1, Y q.2))
      ((ContinuousLinearMap.fst ℝ ℝ (Config t s)).prod ((fderiv ℝ Y c).comp
        (ContinuousLinearMap.snd ℝ ℝ (Config t s)))) (u₀, c) :=
    hasFDerivAt_fst.prodMk (HasFDerivAt.comp (f := Prod.snd) (g := Y) (u₀, c)
      ((contDiffAt_coordinates hc).differentiableAt (by simp)).hasFDerivAt hasFDerivAt_snd)
  have hK : ∀ h, DifferentiableAt ℝ (K.dir h) (u₀, x) := fun h =>
    ((K.contDiffOn_dir h).contDiffAt (K.isOpen_dom.mem_nhds ⟨V.mem_J, hxU⟩)).differentiableAt
      (by simp)
  have hP : ∀ h, fderiv ℝ (P h) (u₀, c) = (fderiv ℝ (K.dir h) (u₀, x)).comp
      ((ContinuousLinearMap.fst ℝ ℝ (Config t s)).prod ((fderiv ℝ Y c).comp
        (ContinuousLinearMap.snd ℝ ℝ (Config t s)))) := fun h => by
    rw [(hev h).fderiv_eq]
    exact (HasFDerivAt.comp (g := K.dir h) (f := fun q : ℝ × Config t s => (q.1, Y q.2))
      (u₀, c) (hK h).hasFDerivAt hY).fderiv
  have h1 : F.density V D hT ρ c = formValue D hT (fun h => K.dir h (u₀, x))
      (fun h => (fderiv ℝ (K.dir h) (u₀, x) :
        ℝ × (HalfEdge (Fin t) (Fin s) → ℝ) →ₗ[ℝ] Space))
      (fun b => (fderiv ℝ ρ c (configBasis b), fderiv ℝ Y c (configBasis b))) := by
    rw [density, ← F.formValue_rescale hD hT hc.1]
    simp only [formValue, pairForm_apply, ContinuousLinearMap.coe_coe]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun σ _ => congrArg (_ * ·)
      (Finset.prod_congr rfl fun h _ => ?_))
    have e1 : P h (u₀, c) = K.dir h (u₀, x) := (hev h).self_of_nhds
    have e2 := hP h
    simp only [P] at e1 e2
    rw [e1, e2]
    simp
  set Ψ : Config t s →ₗ[ℝ] ℝ × (HalfEdge (Fin t) (Fin s) → ℝ) :=
    { toFun := fun a => (configVec a j, Function.update (configVec a) j 0)
      map_add' := fun a b => by
        refine Prod.ext (by simp) (funext fun i => ?_)
        by_cases hi : i = j <;> simp [hi]
      map_smul' := fun r a => by
        refine Prod.ext (by simp) (funext fun i => ?_)
        by_cases hi : i = j <;> simp [hi] }
  have h2 : (fun b => (fderiv ℝ ρ c (configBasis b), fderiv ℝ Y c (configBasis b))) = fun b =>
      Ψ ((F.gaugedDerivative K.toCornerChart ρ j c).toLinearMap (configBasis b)) := funext fun b => by
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_coe,
      configVec_gaugedDerivative, Function.update_self, Function.update_idem]
    rw [Prod.mk.injEq]
    refine ⟨rfl, (Function.update_eq_self_iff.2 ?_).symm⟩
    exact (fderiv_coordinate_eq_zero hc hj _).symm
  have h3 : (fun b => Ψ (configBasis b)) = Function.update EdgeChart.frame j (1, 0) := by
    funext b
    by_cases hb : b = j
    · subst hb
      simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, configVec_configBasis, Pi.single_eq_same,
        Function.update_self, Prod.mk.injEq, true_and]
      exact funext fun i => by by_cases hi : i = b <;> simp [hi]
    · rw [Function.update_of_ne hb]
      simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, configVec_configBasis, EdgeChart.frame,
        Prod.mk.injEq]
      have h0 : (Pi.single b (1 : ℝ) : HalfEdge (Fin t) (Fin s) → ℝ) j = 0 :=
        Pi.single_eq_of_ne (Ne.symm hb) _
      exact ⟨h0, Function.update_eq_self_iff.2 h0.symm⟩
  rw [h1, h2, formValue_comp_det, h3]
  rfl

end Face

end Jacobi.Invariance
