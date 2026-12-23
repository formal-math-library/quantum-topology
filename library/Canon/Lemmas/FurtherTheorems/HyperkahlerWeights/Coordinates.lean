/-
Hyper-Kähler metrics in holomorphic charts.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.FurtherTheorems.HyperkahlerWeights.ParallelForm
import Canon.Lemmas.FurtherTheorems.HyperkahlerWeights.SymmetricCurvature
import Canon.FurtherTheorems.HyperkahlerWeights

/-!
# Hyper-Kähler metrics in holomorphic charts

The parallel complex structures of a hyper-Kähler metric are read in the coordinates of holomorphic
charts.  There the Levi-Civita connection is one of type `(1, 0)`, its curvature has type `(1, 1)`,
and the form made of `J` and `K` is holomorphic and parallel.

## Main results

* `FurtherTheorems.HyperkahlerWeights.IsHyperkahler.isHolomorphicSymplecticForm`: the form is a
  holomorphic symplectic form.
* `FurtherTheorems.HyperkahlerWeights.IsHyperkahler.isThetaRepresentative`: the lowered curvature
  represents the lowered Atiyah class.
* `FurtherTheorems.HyperkahlerWeights.IsHyperkahler.thetaForm_comp_perm`: it is totally symmetric.
-/

open scoped Manifold ContDiff Topology
open Complex (I)
open Bundle Manifold Riemannian RozanskyWitten

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.HyperkahlerWeights

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

/-- At the centre of the chart the coordinates of a field of endomorphisms are the field. -/
theorem endomorphismInChart_center (A : X → E →L[ℝ] E) (x : X) :
    endomorphismInChart A x (chartAt E x x) = A x := by
  have h0 : (chartAt E x).symm (chartAt E x x) = x := (chartAt E x).left_inv (mem_chart_source E x)
  have h1 : ∀ v, tangentCoordChange 𝓘(ℝ, E) x x x v = v := fun v =>
    tangentCoordChange_self (mem_extChartAt_source x)
  ext v
  simp only [endomorphismInChart, h0]
  show tangentCoordChange 𝓘(ℝ, E) x x x (A x (tangentCoordChange 𝓘(ℝ, E) x x x v)) = A x v
  rw [h1, h1]

/-- The coordinates of a smooth field of endomorphisms are differentiable at the centre of the
chart. -/
theorem differentiableAt_endomorphismInChart {A : X → E →L[ℝ] E}
    (hA : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun x =>
      TotalSpace.mk' (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
        (E →L[ℝ] E) x (A x)) (x : X) :
    DifferentiableAt ℝ (endomorphismInChart A x) (chartAt E x x) := by
  have h1 := (contMDiffAt_hom_bundle _).1 (hA x) |>.2
  have hz : chartAt E x x ∈ (extChartAt 𝓘(ℝ, E) x).target := mem_extChartAt_target x
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) x).symm (chartAt E x x) :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds hz)
  have h0 : (extChartAt 𝓘(ℝ, E) x).symm (chartAt E x x) = x := extChartAt_to_inv x
  have h3 :=
    (ContMDiffAt.comp (chartAt E x x) (by rw [h0]; exact h1) h2).contDiffAt.differentiableAt
      (by simp)
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_extChartAt_target x).mem_nhds hz] with z hz
  have h4 : (chartAt E x).symm z ∈ (chartAt E x).source :=
    (chartAt E x).map_target (by simpa using hz)
  exact ((tangentBundleCore 𝓘(ℝ, E) X).inCoordinates_eq (tangentBundleCore 𝓘(ℝ, E) X)
    (A ((chartAt E x).symm z)) h4 h4).symm

/-- The metric in the coordinates of a chart is the metric on the vectors with these coordinates. -/
theorem metricInChart_apply [FiniteDimensional ℂ E]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : X => TangentSpace 𝓘(ℝ, E) x) (x : X) {z : E}
    (hz : z ∈ (chartAt E x).target) (u v : E) :
    metricInChart g x z u v = g.inner ((chartAt E x).symm z)
      (tangentCoordChange 𝓘(ℝ, E) x ((chartAt E x).symm z) ((chartAt E x).symm z) u)
      (tangentCoordChange 𝓘(ℝ, E) x ((chartAt E x).symm z) ((chartAt E x).symm z) v) := by
  have h := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓘(ℝ, E))
    ((chartAt E x).map_target hz)
  rw [← h]
  have h2 : extChartAt 𝓘(ℝ, E) x ((chartAt E x).symm z) = z := (chartAt E x).right_inv hz
  rw [h2, ModelWithCorners.range_eq_univ, mfderivWithin_univ]
  rfl

/-- The change of coordinates of tangent vectors to a point of the chart and back. -/
theorem tangentCoordChange_inv {x : X} {z : E} (hz : z ∈ (chartAt E x).target) (v : E) :
    tangentCoordChange 𝓘(ℂ, E) ((chartAt E x).symm z) x ((chartAt E x).symm z)
      (tangentCoordChange 𝓘(ℂ, E) x ((chartAt E x).symm z) ((chartAt E x).symm z) v) = v := by
  have h1 : (chartAt E x).symm z ∈ (extChartAt 𝓘(ℂ, E) x).source := by
    rw [extChartAt_source]
    exact (chartAt E x).map_target hz
  rw [tangentCoordChange_comp ⟨⟨h1, mem_extChartAt_source _⟩, h1⟩, tangentCoordChange_self h1]

/-- The coordinates of a field of endomorphisms are complex linear changes of coordinates of it. -/
theorem endomorphismInChart_apply {A : X → E →L[ℝ] E} {x : X} {z : E}
    (hz : z ∈ (chartAt E x).target) (v : E) :
    endomorphismInChart A x z v =
      tangentCoordChange 𝓘(ℂ, E) ((chartAt E x).symm z) x ((chartAt E x).symm z)
        (A ((chartAt E x).symm z)
          (tangentCoordChange 𝓘(ℂ, E) x ((chartAt E x).symm z) ((chartAt E x).symm z) v)) := by
  have h1 : (chartAt E x).symm z ∈ (extChartAt 𝓘(ℂ, E) x).source := by
    rw [extChartAt_source]
    exact (chartAt E x).map_target hz
  have h2 := mem_extChartAt_source (I := 𝓘(ℂ, E)) ((chartAt E x).symm z)
  have h3 := tangentCoordChange_real h1 h2
  have h4 := tangentCoordChange_real h2 h1
  show tangentCoordChange 𝓘(ℝ, E) _ _ _ (A _ (tangentCoordChange 𝓘(ℝ, E) _ _ _ v)) = _
  rw [h3, h4]
  rfl

end General

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord m) X]
  [IsManifold 𝓘(ℂ, Coord m) ω X]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, Coord m) ∞ (Coord m) fun x : X =>
    TangentSpace 𝓘(ℝ, Coord m) x}
  {J : X → Coord m →L[ℝ] Coord m}
  {σ : (x : X) → TangentSpace 𝓘(ℂ, Coord m) x [⋀^Fin 2]→L[ℂ] ℂ}

/-- The coordinates of a smooth Riemannian metric on a complex manifold. -/
theorem isChartMetric_metricInChart : IsChartMetric (metricInChart g) where
  isMetricOn a := by
    rw [extChartAt_target, modelWithCornersSelf_coe_symm, Set.preimage_id,
      ModelWithCorners.range_eq_univ, Set.inter_univ]
    exact isMetricOn_chartMetric g (chart_mem_atlas (Coord m) a)
  pullsBackNear a b z hz := pullsBackNear_chartMetric g (chart_mem_atlas (Coord m) a)
    (chart_mem_atlas (Coord m) b) (y := z) (by simpa using hz.1) (by simpa using hz.2)

/-- If multiplication by `i` is parallel, the Christoffel symbols are complex linear. -/
theorem isComplexParallel_metricInChart
    (h : IsParallel g fun _ => (I • ContinuousLinearMap.id ℂ (Coord m)).restrictScalars ℝ) :
    IsComplexParallel (metricInChart g) := fun x u v => by
  have h1 : endomorphismInChart (fun _ : X =>
      (I • ContinuousLinearMap.id ℂ (Coord m)).restrictScalars ℝ) x =ᶠ[𝓝 (chartAt (Coord m) x x)]
      fun _ => (I • ContinuousLinearMap.id ℂ (Coord m)).restrictScalars ℝ := by
    filter_upwards [(chartAt (Coord m) x).open_target.mem_nhds (mem_chart_target _ x)] with z hz
    ext1 v
    rw [endomorphismInChart_apply hz]
    show tangentCoordChange 𝓘(ℂ, Coord m) _ x _
      (I • tangentCoordChange 𝓘(ℂ, Coord m) x _ _ v) = I • v
    rw [map_smul, tangentCoordChange_inv hz]
  have h2 := h x u v
  simp only [h1.fderiv_eq, fderiv_fun_const] at h2
  refine eq_of_sub_eq_zero (Eq.trans ?_ h2)
  show _ = 0 + christoffel _ _ u (I • v) - I • christoffel _ _ u v
  rw [zero_add]
  rfl

/-- If the conjugate linear part in the first argument of a form is complex linear in the second
argument, it is the part of the form with both properties. -/
theorem conjPart_eq_of_smul_I_eq {A B C D : Coord m}
    (h : I • (2 : ℂ)⁻¹ • (A + I • B) = (2 : ℂ)⁻¹ • (C + I • D)) :
    (2 : ℂ)⁻¹ • (A + I • B) = (4 : ℂ)⁻¹ • (A + D + I • (B - C)) := by
  refine PiLp.ext fun j => ?_
  have h1 := congrArg (fun v : Coord m => v j) h
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul] at h1 ⊢
  linear_combination (-(I / 2)) * h1 + ((A j + I * B j - D j) / 4) * Complex.I_sq

/-- The real part of the holomorphic symplectic form in the chart at `x`: the fundamental form of
`J`. -/
def realForm (g : ContMDiffRiemannianMetric 𝓘(ℝ, Coord m) ∞ (Coord m) fun x : X =>
    TangentSpace 𝓘(ℝ, Coord m) x) (J : X → Coord m →L[ℝ] Coord m) (x : X) (z : Coord m) :
    Coord m →L[ℝ] Coord m →L[ℝ] ℝ :=
  (metricInChart g x z).comp (endomorphismInChart J x z)

namespace IsHyperkahler

variable (h : IsHyperkahler g J σ)

include h

/-- The holomorphic symplectic form in a chart is the complex form of its real part. -/
theorem twoFormInChart_apply {x : X} {z : Coord m} (hz : z ∈ (chartAt (Coord m) x).target)
    (u v : Coord m) : twoFormInChart x σ z ![u, v] = complexForm (realForm g J x z) u v := by
  have h1 : (chartAt (Coord m) x).symm z ∈ (extChartAt 𝓘(ℂ, Coord m) x).source := by
    rw [extChartAt_source]
    exact (chartAt (Coord m) x).map_target hz
  have h2 := mem_extChartAt_source (I := 𝓘(ℂ, Coord m)) ((chartAt (Coord m) x).symm z)
  have h3 := tangentCoordChange_real h1 h2
  set y := (chartAt (Coord m) x).symm z with hy
  set L := tangentCoordChange 𝓘(ℂ, Coord m) x y y with hL
  have h4 : twoFormInChart x σ z ![u, v] = σ y ![L u, L v] := by
    rw [RozanskyWitten.twoFormInChart_apply]
    refine congrArg (σ y) (funext fun i => ?_)
    fin_cases i <;> rfl
  have h5 : ∀ w, realForm g J x z u w = g.inner y (J y (L u)) (L w) := fun w => by
    refine (metricInChart_apply g x hz _ _).trans ?_
    rw [← hy, h3]
    refine congrArg (fun a : Coord m => g.inner y a (L w)) ?_
    show L (endomorphismInChart J x z u) = J y (L u)
    rw [endomorphismInChart_apply hz]
    exact (tangentCoordChange_comp ⟨⟨h2, h1⟩, h2⟩).trans (tangentCoordChange_self h2)
  have h6 : ∀ a b : Coord m, g.inner y (I • a : Coord m) b = -g.inner y a (I • b : Coord m) :=
      fun a b => by
    have h7 := h.inner_I_smul y a (-(I • b))
    rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg] at h7
    exact h7.trans (map_neg (g.inner y a) (I • b))
  rw [h4, h.form_apply, complexForm, h5, h5, map_smul, h6]
  push_cast
  ring

/-- The real part is differentiable at the centre of every chart. -/
theorem differentiableAt_realForm (x : X) :
    DifferentiableAt ℝ (realForm g J x) (extChartAt 𝓘(ℂ, Coord m) x x) := by
  have h1 := ((isChartMetric_metricInChart (g := g)).isMetricOn x).contDiffOn.contDiffAt
    ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  exact (h1.differentiableAt (by simp)).clm_comp
    (differentiableAt_endomorphismInChart h.isAlmostComplexStructure.contMDiff x)

/-- The real part is parallel. -/
theorem fderiv_realForm (x : X) (w u v : Coord m) :
    fderiv ℝ (realForm g J x) (extChartAt 𝓘(ℂ, Coord m) x x) w u v =
      realForm g J x (extChartAt 𝓘(ℂ, Coord m) x x)
          (christoffel (metricInChart g x) (extChartAt 𝓘(ℂ, Coord m) x x) w u) v +
        realForm g J x (extChartAt 𝓘(ℂ, Coord m) x x) u
          (christoffel (metricInChart g x) (extChartAt 𝓘(ℂ, Coord m) x x) w v) := by
  have hm := (isChartMetric_metricInChart (g := g)).isMetricOn x
  have hx := mem_extChartAt_target (I := 𝓘(ℂ, Coord m)) x
  have h2 : DifferentiableAt ℝ (endomorphismInChart J x) (extChartAt 𝓘(ℂ, Coord m) x x) :=
    differentiableAt_endomorphismInChart h.isAlmostComplexStructure.contMDiff x
  have h5 : fderiv ℝ (endomorphismInChart J x) (extChartAt 𝓘(ℂ, Coord m) x x) w u =
      J x (christoffel (metricInChart g x) (extChartAt 𝓘(ℂ, Coord m) x x) w u) -
        christoffel (metricInChart g x) (extChartAt 𝓘(ℂ, Coord m) x x) w (J x u) :=
    eq_sub_of_add_eq (sub_eq_zero.1 (h.isParallel x w u))
  have h6 : endomorphismInChart J x (extChartAt 𝓘(ℂ, Coord m) x x) = J x :=
    endomorphismInChart_center J x
  set c := extChartAt 𝓘(ℂ, Coord m) x x
  have h1 := (hm.contDiffAt hx).differentiableAt (by simp)
  have h3 := (h1.hasFDerivAt.clm_comp h2.hasFDerivAt).fderiv
  have h7 : fderiv ℝ (realForm g J x) c w u v =
      metricInChart g x c (fderiv ℝ (endomorphismInChart J x) c w u) v +
        fderiv ℝ (metricInChart g x) c w (J x u) v := by
    refine (congrArg (fun D : Coord m →L[ℝ] Coord m →L[ℝ] Coord m →L[ℝ] ℝ => D w u v) h3).trans ?_
    rw [← h6]
    rfl
  have h8 : ∀ a, realForm g J x c a = metricInChart g x c (J x a) := fun a => by
    rw [← h6]
    rfl
  rw [h7, fderiv_eq_christoffel hm.symm (hm.isInvertible hx) w, h5, map_sub, h8, h8]
  show metricInChart g x c _ v - metricInChart g x c _ v + (metricInChart g x c _ v + _) = _
  ring

/-- The form is nondegenerate. -/
theorem nondegenerate (x : X) (v : TangentSpace 𝓘(ℂ, Coord m) x) (hv : ∀ w, σ x ![v, w] = 0) :
    v = 0 := by
  by_contra h0
  have h1 : (J x v : Coord m) ≠ 0 := fun h2 => h0 <| by
    have h3 : J x (J x v) = -v := DFunLike.congr_fun (h.isAlmostComplexStructure.comp_self x) v
    rw [h2, map_zero] at h3
    exact neg_eq_zero.1 h3.symm
  have h2 := congrArg Complex.re ((h.form_apply x v (J x v)).symm.trans (hv _))
  have h3 := g.pos x (J x v) h1
  simp at h2
  exact h3.ne' h2

/-- The form of a hyper-Kähler metric is a holomorphic symplectic form. -/
theorem isHolomorphicSymplecticForm : IsHolomorphicSymplecticForm σ :=
  HyperkahlerWeights.isHolomorphicSymplecticForm isChartMetric_metricInChart
    (isComplexParallel_metricInChart h.isParallel_I) h.differentiableAt_realForm h.fderiv_realForm
    (fun x => Filter.eventually_of_mem
      ((chartAt (Coord m) x).open_target.mem_nhds (mem_chart_target _ x))
      fun _ hz => h.twoFormInChart_apply hz) h.nondegenerate

/-- The (1,1)-part of the curvature of the Levi-Civita connection, lowered by the form. -/
theorem isCurvatureForm : IsCurvatureForm g σ (thetaForm σ (symbols (metricInChart g))) := by
  refine ⟨⟨J, h⟩, fun x u a => ?_⟩
  have h1 := isChartMetric_metricInChart.dbarAt_christoffelInChart
    (isComplexParallel_metricInChart h.isParallel_I)
    (mem_extChartAt_target (I := 𝓘(ℂ, Coord m)) x) u
  have h2 := h1 (I • a 1) (a 2)
  rw [map_smul, smul_apply, h1] at h2
  rw [thetaForm_eq]
  show thetaInChart σ (symbols (metricInChart g)) x (extChartAt 𝓘(ℂ, Coord m) x x) u a = _
  rw [thetaInChart_apply, twoFormInChart_center, h1]
  refine congrArg (fun v => σ x ![a 0, v]) (conjPart_eq_of_smul_I_eq h2)

/-- The lowered curvature represents the lowered Atiyah class. -/
theorem isThetaRepresentative :
    IsThetaRepresentative σ (thetaForm σ (symbols (metricInChart g))) :=
  isThetaRepresentative_thetaForm h.isHolomorphicSymplecticForm.1
    (isChartMetric_metricInChart.isConnectionOneZero
      (isComplexParallel_metricInChart h.isParallel_I))

/-- The lowered curvature is totally symmetric. -/
theorem thetaForm_comp_perm (x : X) (u : Fin 1 → Coord m) (a : Fin 3 → Coord m)
    (p : Equiv.Perm (Fin 3)) :
    thetaForm σ (symbols (metricInChart g)) x u (a ∘ p) =
      thetaForm σ (symbols (metricInChart g)) x u a := by
  have hG := isChartMetric_metricInChart (g := g)
  have hI := isComplexParallel_metricInChart h.isParallel_I
  rw [thetaForm_eq]
  exact DFunLike.congr_fun (permTensor_thetaInChart h.isHolomorphicSymplecticForm.1
    (hG.isConnectionOneZero hI) (hG.symbols_comm hI) (fderiv_twoFormInChart hG hI
      h.differentiableAt_realForm h.fderiv_realForm fun x => Filter.eventually_of_mem
        ((chartAt (Coord m) x).open_target.mem_nhds (mem_chart_target _ x))
        fun _ hz => h.twoFormInChart_apply hz) x (u 0) p) a

end IsHyperkahler

end FurtherTheorems.HyperkahlerWeights

end
