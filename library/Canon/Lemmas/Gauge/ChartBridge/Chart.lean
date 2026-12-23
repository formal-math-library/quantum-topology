/-
Connections on a bundle read in the coordinates of a smooth chart.
-/
import Canon.Gauge.MatrixBundle
import Canon.Lemmas.Gauge.CurvatureEstimates.Basic
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Manifold.Orientation
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Connections in the coordinates of a chart

A chart of an `n`-manifold is an open partial homeomorphism to `ℝⁿ` that is smooth in both
directions; it need not belong to the given atlas.  Its coordinate frame carries the metric to
the Gram matrix and the forms of a connection to families of functions on `ℝⁿ`, the data of the
estimates on the curvature.

## Main definitions

* `Gauge.ChartBridge.IsSmoothChart`: a chart smooth in both directions.
* `Gauge.ChartBridge.frame`: the coordinate frame.
* `Gauge.ChartBridge.gram`: the Gram matrix of a metric in the frame.
* `Gauge.ChartBridge.IsPositiveAt`: the frame is positive for an orientation.
* `Gauge.ChartBridge.coordForm`, `Gauge.ChartBridge.coordTwoForm`: forms of degree one and two
  evaluated on the frame.

## Main results

* `Gauge.ChartBridge.IsSmoothChart.exists_frame_basis`: the frame is a basis over the target.
* `Gauge.ChartBridge.IsSmoothChart.contDiffOn_gram`, `Gauge.ChartBridge.contDiffOn_coordForm`:
  the Gram matrix and the forms of a connection are smooth.
* `Gauge.ChartBridge.IsSmoothChart.coordTwoForm_extDeriv_add_wedgeOne`,
  `Gauge.ChartBridge.coordTwoForm_curvature`: the curvature in coordinates, of a form and of a
  connection.
* `Gauge.ChartBridge.coordForm_compatible`: the rule of change in coordinates.
* `Gauge.ChartBridge.exists_oriented_chart`: a positive chart with Gram matrix one at its centre.
-/

open Set Module
open scoped Topology
open scoped Manifold ContDiff Bundle
open Gauge.CurvatureEstimates (Space basisVec pd)

noncomputable section

namespace Gauge.ChartBridge

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A chart with values in `ℝⁿ` that is smooth in both directions. -/
structure IsSmoothChart (e : OpenPartialHomeomorph M (Space n)) : Prop where
  /-- The chart is smooth on its source. -/
  contMDiffOn : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source
  /-- Its inverse is smooth on its target. -/
  contMDiffOn_symm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target

/-- The preferred charts are smooth charts. -/
theorem isSmoothChart_chartAt (c : M) : IsSmoothChart (chartAt (Space n) c) :=
  ⟨contMDiffOn_chart, contMDiffOn_chart_symm⟩

/-- The `p`-th coordinate vector of the chart `e` at the point of coordinates `z`. -/
def frame (e : OpenPartialHomeomorph M (Space n)) (p : Fin n) (z : Space n) :
    TangentSpace (𝓡 n) (e.symm z) :=
  mfderiv (𝓡 n) (𝓡 n) e.symm z (basisVec p)

/-- The Gram matrix of the metric `g` in the coordinate frame of the chart `e`. -/
def gram (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
      (fun x : M => TangentSpace (𝓡 n) x))
    (e : OpenPartialHomeomorph M (Space n)) (z : Space n) : Matrix (Fin n) (Fin n) ℝ :=
  fun p q => g.inner (e.symm z) (frame e p z) (frame e q z)

/-- The coordinate frame of the chart `e` at the coordinates `z` is a basis that is positive for
the orientation `o`. -/
def IsPositiveAt (o : Manifold.Orientation (𝓡 n) M) (e : OpenPartialHomeomorph M (Space n))
    (z : Space n) : Prop :=
  ∃ B : Basis (Fin n) ℝ (TangentSpace (𝓡 n) (e.symm z)), (∀ p, B p = frame e p z) ∧
    (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun (e.symm z)

/-- A one-form evaluated on the coordinate frame. -/
def coordForm (e : OpenPartialHomeomorph M (Space n))
    (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] V) (p : Fin n) (z : Space n) : V :=
  η (e.symm z) ![frame e p z]

/-- A two-form evaluated on pairs of the coordinate frame. -/
def coordTwoForm (e : OpenPartialHomeomorph M (Space n))
    (F : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 2]→L[ℝ] V) (p q : Fin n) (z : Space n) : V :=
  F (e.symm z) ![frame e p z, frame e q z]

variable {e : OpenPartialHomeomorph M (Space n)}

namespace IsSmoothChart

variable (he : IsSmoothChart e)
include he

omit [IsManifold (𝓡 n) ∞ M] in
/-- A smooth chart is differentiable in both directions. -/
theorem mdifferentiable : e.MDifferentiable (𝓡 n) (𝓡 n) :=
  ⟨he.contMDiffOn.mdifferentiableOn (by simp), he.contMDiffOn_symm.mdifferentiableOn (by simp)⟩

omit [IsManifold (𝓡 n) ∞ M] in
/-- The inverse of a smooth chart is smooth near every point of the target. -/
theorem contMDiffAt_symm {z : Space n} (hz : z ∈ e.target) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ e.symm z :=
  he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hz)

omit [IsManifold (𝓡 n) ∞ M] in
/-- The differential of the chart takes the frame to the standard basis. -/
theorem mfderiv_frame {z : Space n} (hz : z ∈ e.target) (p : Fin n) :
    mfderiv (𝓡 n) (𝓡 n) e (e.symm z) (frame e p z) = basisVec p :=
  congrArg (fun L : TangentSpace (𝓡 n) z →L[ℝ] TangentSpace (𝓡 n) z => L (basisVec p))
    (he.mdifferentiable.comp_symm_deriv hz)

omit [IsManifold (𝓡 n) ∞ M] in
/-- Over the target the coordinate frame is a basis of the tangent space. -/
theorem exists_frame_basis {z : Space n} (hz : z ∈ e.target) :
    ∃ B : Basis (Fin n) ℝ (TangentSpace (𝓡 n) (e.symm z)), ∀ p, B p = frame e p z := by
  let D := he.mdifferentiable.symm.mfderiv (x := z) hz
  refine ⟨(show Basis (Fin n) ℝ (TangentSpace (𝓡 n) z) from
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).map D.toLinearEquiv, fun p => ?_⟩
  rw [Basis.map_apply]
  exact congrArg D (by simp [basisVec] :
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis p = basisVec p)

/-- Over the target the Gram matrix of the frame is positive definite. -/
theorem posDef_gram (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
      (fun x : M => TangentSpace (𝓡 n) x)) {z : Space n} (hz : z ∈ e.target) :
    Matrix.PosDef (gram g e z) := by
  obtain ⟨B, hB⟩ := he.exists_frame_basis hz
  let : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have h : gram g e z = Matrix.of fun p q => inner ℝ (B p) (B q) := by
    funext p q
    rw [Matrix.of_apply, hB, hB]
    rfl
  rw [h]
  exact Matrix.posDef_gram_of_linearIndependent B.linearIndependent

/-- The `p`-th coordinate vector field is smooth. -/
theorem contMDiffOn_frame (p : Fin n) :
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Space n)) ∞
      (fun z => Bundle.TotalSpace.mk' (Space n) (e.symm z) (frame e p z)) e.target := by
  have h1 := he.contMDiffOn_symm.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    e.open_target.uniqueMDiffOn
  have h2 : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      fun z : Space n => (⟨z, basisVec p⟩ : TangentBundle (𝓡 n) (Space n)) :=
    (contMDiff_vectorSpace_iff_contDiff (V := fun _ : Space n => basisVec p)).2 contDiff_const
  refine (h1.comp h2.contMDiffOn fun z hz => hz).congr fun z hz => ?_
  simp only [Function.comp_apply, tangentMapWithin, frame,
    mfderivWithin_of_isOpen e.open_target hz]

/-- The Gram matrix of a smooth chart is smooth. -/
theorem contDiffOn_gram (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
      (fun x : M => TangentSpace (𝓡 n) x)) (p q : Fin n) :
    ContDiffOn ℝ ∞ (fun z => gram g e z p q) e.target := by
  let : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle (𝓡 n) ∞ (Space n)
      (fun x : M => TangentSpace (𝓡 n) x) :=
    ⟨⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩⟩
  exact contMDiffOn_iff_contDiffOn.1 ((he.contMDiffOn_frame p).inner_bundle (he.contMDiffOn_frame q))

end IsSmoothChart

/-- A one-form that is smooth on an open set of the manifold pulls back along the inverse of a
smooth chart to a smooth form. -/
theorem IsSmoothChart.contDiffAt_pullback (he : IsSmoothChart e) {k : ℕ}
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] V} {z : Space n} (hz : z ∈ e.target)
    (hη : ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (𝓡 n) (e.symm z) η) (range (𝓡 n))
      (extChartAt (𝓡 n) (e.symm z) (e.symm z))) :
    ContDiffAt ℝ ∞ (F := Space n [⋀^Fin k]→L[ℝ] V)
      (Manifold.pullback (𝓡 n) (𝓡 n) e.symm η) z := by
  have h := Manifold.contDiffWithinAt_formInChart_pullback (I := 𝓡 n) (I' := 𝓡 n)
    (Filter.eventually_of_mem (e.open_target.mem_nhds hz) fun y hy => he.contMDiffAt_symm hy) hη
  rw [Manifold.formInChart_modelSpace] at h
  simp only [modelWithCornersSelf_coe, range_id] at h
  exact contDiffWithinAt_univ.1 h

omit [IsManifold (𝓡 n) ∞ M] in
/-- The coordinates of a one-form are those of its pull-back along the inverse of the chart. -/
theorem coordForm_eq_pullback (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] V) (p : Fin n)
    (z : Space n) :
    coordForm e η p z = Manifold.pullback (𝓡 n) (𝓡 n) e.symm η z ![basisVec p] := by
  refine congrArg (η (e.symm z)) ?_
  funext i
  fin_cases i
  rfl

/-- A form that is smooth on an open set, read in every preferred chart, is smooth at each of
its points, read in the preferred chart there. -/
theorem contDiffWithinAt_formInChartB_of_contDiffOn {k : ℕ}
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] V} {U : Set M} (hU : IsOpen U)
    (h : ∀ x₀, ContDiffOn ℝ ∞ (Manifold.formInChartB (𝓡 n) x₀ η)
      ((extChartAt (𝓡 n) x₀).target ∩ (extChartAt (𝓡 n) x₀).symm ⁻¹' U)) {x : M} (hx : x ∈ U) :
    ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (𝓡 n) x η) (range (𝓡 n))
      (extChartAt (𝓡 n) x x) := by
  refine (h x _ ⟨mem_extChartAt_target x, by simpa using hx⟩).mono_of_mem_nhdsWithin
    (Filter.inter_mem (extChartAt_target_mem_nhdsWithin x) ?_)
  exact nhdsWithin_le_nhds ((continuousAt_extChartAt_symm x).preimage_mem_nhds
    (hU.mem_nhds (by simpa using hx)))

/-- A smooth one-form is smooth in the coordinates of a smooth chart. -/
theorem IsSmoothChart.contDiffAt_coordForm (he : IsSmoothChart e)
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] V} {z : Space n} (hz : z ∈ e.target)
    (hη : ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (𝓡 n) (e.symm z) η) (range (𝓡 n))
      (extChartAt (𝓡 n) (e.symm z) (e.symm z))) (p : Fin n) :
    ContDiffAt ℝ ∞ (coordForm e η p) z :=
  (((ContinuousAlternatingMap.apply ℝ (Space n) V ![basisVec p]).contDiff.contDiffAt).comp z
    (he.contDiffAt_pullback hz hη)).congr_of_eventuallyEq
      (.of_forall fun y => coordForm_eq_pullback η p y)

/-- The curvature `dη + η ∧ η` of a one-form in the coordinates of a smooth chart is
`∂p a q - ∂q a p + a p * a q - a q * a p`. -/
theorem IsSmoothChart.coordTwoForm_extDeriv_add_wedgeOne (he : IsSmoothChart e) {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] 𝔸}
    {z : Space n} (hz : z ∈ e.target)
    (hη : ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (𝓡 n) (e.symm z) η) (range (𝓡 n))
      (extChartAt (𝓡 n) (e.symm z) (e.symm z))) (p q : Fin n) :
    coordTwoForm e (Manifold.extDeriv (𝓡 n) η +
        Manifold.wedgeOne (𝓡 n) (ContinuousLinearMap.mul ℝ 𝔸) η η) p q z =
      pd p (coordForm e η q) z - pd q (coordForm e η p) z +
        (coordForm e η p z * coordForm e η q z - coordForm e η q z * coordForm e η p z) := by
  have hd := (he.contDiffAt_pullback hz hη).differentiableAt (by simp)
  have h1 := Manifold.extDeriv_pullback_apply (I := 𝓡 n) (I' := 𝓡 n) (f := e.symm) (x := z)
    (Filter.eventually_of_mem (e.open_target.mem_nhds hz) fun y hy => he.contMDiffAt_symm hy)
    (hη.differentiableWithinAt (by simp))
  have h2 : Manifold.extDeriv (𝓡 n) η (e.symm z) ![frame e p z, frame e q z] =
      Manifold.pullback (𝓡 n) (𝓡 n) e.symm (Manifold.extDeriv (𝓡 n) η) z
        ![basisVec p, basisVec q] := by
    refine congrArg (Manifold.extDeriv (𝓡 n) η (e.symm z)) ?_
    funext j
    fin_cases j <;> rfl
  have h3 : ∀ q : Fin n, (fun y => Manifold.pullback (𝓡 n) (𝓡 n) e.symm η y ![basisVec q]) =
      coordForm e η q := fun q => funext fun y => (coordForm_eq_pullback η q y).symm
  show Manifold.extDeriv (𝓡 n) η (e.symm z) ![frame e p z, frame e q z] +
    Manifold.wedgeOne (𝓡 n) (ContinuousLinearMap.mul ℝ 𝔸) η η (e.symm z)
      ![frame e p z, frame e q z] = _
  rw [h2, ← h1, Manifold.extDeriv_oneForm_apply hd, Manifold.wedgeOne_apply_one]
  show _ + (coordForm e η p z * coordForm e η q z - coordForm e η q z * coordForm e η p z) = _
  simp only [pd, ← h3]
  rfl

section Connection

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : MatrixBundle (𝓡 n) M G}

/-- The local form of a connection is smooth at the points of its member of the cover, read in
the preferred charts there. -/
theorem contDiffWithinAt_form (A : P.Connection) {i : P.ι} {x : M} (hx : x ∈ P.baseSet i) :
    ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (𝓡 n) x (A.form i)) (range (𝓡 n))
      (extChartAt (𝓡 n) x x) :=
  contDiffWithinAt_formInChartB_of_contDiffOn (P.isOpen_baseSet i) (A.smoothOn i) hx

/-- The forms of a connection in the coordinates of a smooth chart are smooth. -/
theorem contDiffOn_coordForm (he : IsSmoothChart e) (A : P.Connection) (i : P.ι) (p : Fin n) :
    ContDiffOn ℝ ∞ (coordForm e (A.form i) p) (e.target ∩ e.symm ⁻¹' P.baseSet i) :=
  fun _ hz => (he.contDiffAt_coordForm hz.1 (contDiffWithinAt_form A hz.2) p).contDiffWithinAt

/-- The curvature of a connection in the coordinates of a smooth chart is
`∂p a q - ∂q a p + a p * a q - a q * a p`. -/
theorem coordTwoForm_curvature (he : IsSmoothChart e) (A : P.Connection) (i : P.ι) (p q : Fin n)
    {z : Space n} (hz : z ∈ e.target) (hi : e.symm z ∈ P.baseSet i) :
    coordTwoForm e (A.curvature i) p q z =
      pd p (coordForm e (A.form i) q) z - pd q (coordForm e (A.form i) p) z +
        (coordForm e (A.form i) p z * coordForm e (A.form i) q z -
          coordForm e (A.form i) q z * coordForm e (A.form i) p z) :=
  he.coordTwoForm_extDeriv_add_wedgeOne hz (contDiffWithinAt_form A hi) p q

/-- The rule of change of a connection in the coordinates of a smooth chart. -/
theorem coordForm_compatible (he : IsSmoothChart e) (A : P.Connection) (i j : P.ι) (p : Fin n)
    {z : Space n} (hz : z ∈ e.target) (hij : e.symm z ∈ P.baseSet i ∩ P.baseSet j) :
    coordForm e (A.form j) p z =
      P.transition j i (e.symm z) * coordForm e (A.form i) p z * P.transition i j (e.symm z) +
        P.transition j i (e.symm z) * pd p (fun y => P.transition i j (e.symm y)) z := by
  have hg : MDifferentiableAt (𝓡 n) 𝓘(ℝ, 𝔸) (P.transition i j) (e.symm z) :=
    ((P.contMDiffOn_transition i j).contMDiffAt
      (((P.isOpen_baseSet i).inter (P.isOpen_baseSet j)).mem_nhds hij)).mdifferentiableAt (by simp)
  have hd := hg.hasMFDerivAt.comp z
    ((he.contMDiffAt_symm hz).mdifferentiableAt (by simp)).hasMFDerivAt
  refine (A.compatible i j _ hij (frame e p z)).trans ?_
  rw [pd, ← mfderiv_eq_fderiv,
    show (fun y => P.transition i j (e.symm y)) = P.transition i j ∘ e.symm from rfl, hd.mfderiv]
  rfl

end Connection

/-- About every point there is a smooth chart centred there in whose coordinate frame the metric
is the identity at the centre and which is positive on a closed ball round it. -/
theorem exists_oriented_chart [NeZero n]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
      (fun x : M => TangentSpace (𝓡 n) x)) (o : Manifold.Orientation (𝓡 n) M) (x₀ : M) :
    ∃ (e : OpenPartialHomeomorph M (Space n)) (R : ℝ), 0 < R ∧ IsSmoothChart e ∧
      x₀ ∈ e.source ∧ e x₀ = 0 ∧ Metric.closedBall 0 R ⊆ e.target ∧ gram g e 0 = 1 ∧
      ∀ z ∈ Metric.closedBall (0 : Space n) R, IsPositiveAt o e z := by
  have hn : n = finrank ℝ (Space n) := finrank_euclideanSpace_fin.symm
  let : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) x₀) :=
    inferInstanceAs (FiniteDimensional ℝ (Space n))
  have : NeZero (finrank ℝ (Space n)) := ⟨hn ▸ NeZero.ne n⟩
  let u : OrthonormalBasis (Fin (finrank ℝ (Space n))) ℝ (TangentSpace (𝓡 n) x₀) :=
    ((stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x₀)).reindex (finCongr
      (show finrank ℝ (TangentSpace (𝓡 n) x₀) = finrank ℝ (Space n) from rfl))).adjustToOrientation
        (o.toFun x₀)
  let b : Basis (Fin n) ℝ (Space n) := u.toBasis.reindex (finCongr hn).symm
  let L : Space n ≃L[ℝ] Space n :=
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.equiv b (Equiv.refl _)).toContinuousLinearEquiv
  have hL : ∀ p, L (basisVec p) = b p := fun p => by
    have h := Basis.equiv_apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis p
      b (Equiv.refl _)
    simpa [L, basisVec] using h
  set φ := chartAt (Space n) x₀ with hφ
  set c := φ x₀ with hc
  let a : Space n ≃ₜ Space n := (Homeomorph.addRight (-c)).trans L.symm.toHomeomorph
  let e := φ.trans a.toOpenPartialHomeomorph
  have hsymm : ∀ z, e.symm z = φ.symm (L z + c) := fun z => by
    simp [e, a, Homeomorph.addRight_symm]
  have hefun : ∀ x, e x = L.symm (φ x - c) := fun x => by simp [e, a, sub_eq_add_neg]
  have htarget : ∀ z, z ∈ e.target ↔ L z + c ∈ φ.target := fun z => by
    simp [e, a, Homeomorph.addRight_symm]
  have hsource : e.source = φ.source := by simp [e, a]
  have he : IsSmoothChart e := by
    constructor
    · refine (ContMDiffOn.congr ?_ fun x _ => hefun x)
      rw [hsource]
      exact ((L.symm.contDiff (n := ∞)).comp (contDiff_id.sub contDiff_const)).contMDiff.comp_contMDiffOn
        (contMDiffOn_chart (x := x₀))
    · refine (ContMDiffOn.congr ?_ fun z _ => hsymm z)
      exact (contMDiffOn_chart_symm (x := x₀)).comp
        ((L.contDiff (n := ∞)).add contDiff_const).contMDiff.contMDiffOn
        fun z hz => (htarget z).1 hz
  have h0 : (0 : Space n) ∈ e.target := (htarget 0).2 (by simpa [hc] using φ.map_source (mem_chart_source _ x₀))
  have hx0 : e.symm 0 = x₀ := by
    rw [hsymm, map_zero, zero_add, hc, φ.left_inv (mem_chart_source _ x₀)]
  have hframe : ∀ p, ∀ z ∈ e.target, frame e p z =
      tangentCoordChange (𝓡 n) x₀ (e.symm z) (e.symm z) (b p) := by
    intro p z hz
    have hy : L z + c ∈ (extChartAt (𝓡 n) x₀).target := by simpa using (htarget z).1 hz
    have hA : HasMFDerivAt (𝓡 n) (𝓡 n) (fun y => L y + c) z (L : Space n →L[ℝ] Space n) :=
      ((L.hasFDerivAt).add_const c).hasMFDerivAt
    have hs : mfderiv (𝓡 n) (𝓡 n) φ.symm (L z + c) =
        tangentCoordChange (𝓡 n) x₀ (φ.symm (L z + c)) (φ.symm (L z + c)) := by
      have h := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 n)
        (x₀ := x₀) (x := φ.symm (L z + c)) (φ.map_target ((htarget z).1 hz))
      rw [show extChartAt (𝓡 n) x₀ (φ.symm (L z + c)) = L z + c from
        φ.right_inv ((htarget z).1 hz)] at h
      simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
      exact h
    have hd := ((mdifferentiable_chart x₀).mdifferentiableAt_symm ((htarget z).1 hz)).hasMFDerivAt
      |>.comp z hA
    have hef : (e.symm : Space n → M) = φ.symm ∘ fun y => L y + c := funext hsymm
    show mfderiv (𝓡 n) (𝓡 n) e.symm z (basisVec p) = _
    rw [hef, hd.mfderiv]
    show mfderiv (𝓡 n) (𝓡 n) φ.symm (L z + c) (L (basisVec p)) = _
    rw [hL, hs, Function.comp_apply]
    rfl
  have hev : ∀ᶠ z in 𝓝 (0 : Space n), IsPositiveAt o e z := by
    have hcont : Filter.Tendsto e.symm (𝓝 0) (𝓝 x₀) := by
      simpa [hx0] using (e.continuousAt_symm h0).tendsto
    filter_upwards [hcont.eventually ((o.locally_const x₀).and
        (φ.open_source.mem_nhds (mem_chart_source _ x₀))),
      e.open_target.mem_nhds h0] with z hz hzt
    obtain ⟨⟨A, hA, ho⟩, hzs⟩ := hz
    let v : Basis (Fin n) ℝ (TangentSpace (𝓡 n) x₀) := u.toBasis.reindex (finCongr hn).symm
    refine ⟨v.map A.symm, fun p => A.injective ?_, ?_⟩
    · rw [Basis.map_apply, LinearEquiv.apply_symm_apply, hA, hframe p z hzt]
      show b p = tangentCoordChange (𝓡 n) (e.symm z) x₀ (e.symm z)
        (tangentCoordChange (𝓡 n) x₀ (e.symm z) (e.symm z) (b p))
      rw [tangentCoordChange_comp ⟨⟨?_, mem_extChartAt_source _⟩, ?_⟩, tangentCoordChange_self ?_]
      all_goals (rw [extChartAt_source]; exact hzs)
    · have hv : (v.map A.symm).reindex (finCongr hn) = u.toBasis.map A.symm :=
        Basis.eq_of_apply_eq fun j => by simp [v]
      rw [hv, Basis.orientation_map, OrthonormalBasis.orientation_adjustToOrientation, ← ho,
        ← Orientation.map_symm]
      exact (Orientation.map _ A).symm_apply_apply _
  obtain ⟨R, hR, hball⟩ := (Metric.nhds_basis_closedBall.mem_iff).1
    (Filter.inter_mem hev (e.open_target.mem_nhds h0))
  refine ⟨e, R, hR, he, by rw [hsource]; exact mem_chart_source _ x₀, ?_,
    fun z hz => (hball hz).2, ?_, fun z hz => (hball hz).1⟩
  · rw [hefun, hc, sub_self, map_zero]
  · funext p q
    show g.inner (e.symm 0) (frame e p 0) (frame e q 0) = (1 : Matrix (Fin n) (Fin n) ℝ) p q
    rw [hframe p 0 h0, hframe q 0 h0, hx0,
      tangentCoordChange_self (mem_extChartAt_source x₀),
      tangentCoordChange_self (mem_extChartAt_source x₀)]
    show inner ℝ (u.toBasis.reindex (finCongr hn).symm p) (u.toBasis.reindex (finCongr hn).symm q)
      = _
    simp [Matrix.one_apply, OrthonormalBasis.inner_eq_ite]

end Gauge.ChartBridge

end
