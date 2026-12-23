/-
Forms in the charts read from a patch, and convergence with all derivatives of derivatives.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.Intertwiner
import Canon.Lemmas.GaugeAnalysis.WebConnection
import Canon.Lemmas.Gauge.Patching.GaugeLimit

/-!
# Reading a form in a chart from a patch

Near a point under a patch a connection is, in each chart, a fixed smooth expression in its
components pulled back to the patch, affine in them with a linear part that serves one-forms.
This passes convergence on the patches of a cover to all charts.

## Main definitions

* `GaugeAnalysis.Patch.chartInv`, `GaugeAnalysis.Patch.chartChange`.

## Main results

* `GaugeAnalysis.Patch.apply_eq_pullForm`: a connection in a chart from the patch.
* `GaugeAnalysis.Patch.sub_apply_eq_pullForm`: the same for a difference of connections.
* `GaugeAnalysis.tendstoNear_fderiv_apply`, `GaugeAnalysis.tendstoUniformlyOn_of_tendstoNear`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric InstantonWeb SmoothConvergence
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

/-- Derivatives along a vector converge with the maps. -/
theorem tendstoNear_fderiv_apply {ι : Type*} {l : Filter ι} {E F : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : ι → E → F} {g : E → F} {x : E}
    (h : TendstoNear l f g x) (v : E) :
    TendstoNear l (fun i y => fderiv ℝ (f i) y v) (fun y => fderiv ℝ g y v) x := by
  exact h.fderiv.comp isOpen_univ (Φ := fun L : E →L[ℝ] F => L v)
    ((ContinuousLinearMap.apply ℝ F v).contDiff).contDiffOn (mem_univ _)

/-- Convergence near each point of a compact set is uniform on it. -/
theorem tendstoUniformlyOn_of_tendstoNear {ι : Type*} {l : Filter ι} {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → E → F} {g : E → F} {K : Set E} (hK : IsCompact K)
    (h : ∀ x ∈ K, TendstoNear l f g x) : TendstoUniformlyOn f g l K := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  refine hK.induction_on (p := fun t => ∀ᶠ i in l, ∀ x ∈ t, dist (g x) (f i x) < ε)
    (Eventually.of_forall fun _ _ hx => hx.elim)
    (fun _ _ hst ht => ht.mono fun i hi x hx => hi x (hst hx))
    (fun _ _ hs ht => (hs.and ht).mono fun i hi x hx => hx.elim (hi.1 x) (hi.2 x))
    fun x hx => ?_
  obtain ⟨V, hV, hxV, -, -, hd⟩ := h x hx
  refine ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV), ?_⟩
  filter_upwards [(hd 0).eventually_norm_sub_lt hε] with i hi y hy
  rw [dist_comm, dist_eq_norm]
  exact hi y hy

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {Q : BifoldBundle A}

namespace Patch

variable (a : Patch A) (i : A.Index)

/-- The point of the patch over a point of a chart. -/
def chartInv (y : Coord 3) : Coord 3 :=
  a.pointInv (A.chart i y)

/-- The change of frames from a chart to the patch. -/
def chartChange (Q : BifoldBundle A) (y : Coord 3) : End3 :=
  Q.transition i a.index y (a.toFun (a.chartInv i y))

/-- Pulling back is additive. -/
theorem pullForm_add (B b : FrameOneForm A) (μ : Fin 3) (x : Coord 3) :
    a.pullForm (B + b) μ x = a.pullForm B μ x + a.pullForm b μ x := by
  simp [pullForm, formPotential_apply, smul_add, Finset.sum_add_distrib]

/-- A pulled back component through a field of frames and the form in it. -/
theorem pullForm_eq_gaugedForm (B : FrameOneForm A) {w : Coord 3 → End3} {x : Coord 3}
    (hw : IsRotation (w x)) (μ : Fin 3) :
    a.pullForm B μ x = w x * a.gaugedForm B w μ x * star (w x) -
      fderiv ℝ w x (EuclideanSpace.single μ 1) * star (w x) := by
  have h := mul_star_of_isRotation hw
  simp only [gaugedForm, Gauge.RadialGauge.transformed, mul_add, add_mul, mul_assoc, h, mul_one]
  simp only [← mul_assoc (w x) (star (w x)), h, one_mul]
  abel

variable [IsManifold I ∞ M] {i} {x : Coord 3}

/-- The point of the patch over a point of a chart changes smoothly. -/
theorem contDiffAt_chartInv (hx : x ∈ A.domain i) (hp : A.chart i x ∈ a.point '' a.source) :
    ContDiffAt ℝ ∞ (a.chartInv i) x :=
  contMDiffAt_iff_contDiffAt.1 ((a.contMDiffOn_pointInv.contMDiffAt
    ((a.isOpen_image a.isOpen_source subset_rfl).mem_nhds hp)).comp x
      (A.contMDiffAt_chart i x hx (Marking.isFree_of_mem_domain hx)))

/-- Near a point under the patch the chart and the patch have the same points. -/
theorem eventually_chartInv (hx : x ∈ A.domain i) (hp : A.chart i x ∈ a.point '' a.source) :
    ∀ᶠ y in 𝓝 x, y ∈ (rotationFrames Q).dom i ∧
      a.toFun (a.chartInv i y) ∈ (rotationFrames Q).dom a.index ∧
      (rotationFrames Q).chart i y =
        (rotationFrames Q).chart a.index (a.toFun (a.chartInv i y)) := by
  filter_upwards [(A.isOpen_domain i).mem_nhds hx,
    (A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds hx)
      |>.preimage_mem_nhds ((a.isOpen_image a.isOpen_source subset_rfl).mem_nhds hp)] with y hy hy'
  exact ⟨Marking.isRegularPoint_of_mem_domain hy, a.mapsTo (a.point_pointInv hy').1,
    (a.point_pointInv hy').2.symm⟩

/-- The map from the chart to the chart of the patch is smooth. -/
theorem contDiffAt_toFun_chartInv (hx : x ∈ A.domain i)
    (hp : A.chart i x ∈ a.point '' a.source) :
    ContDiffAt ℝ ∞ (fun y => a.toFun (a.chartInv i y)) x :=
  (a.contDiffOn_toFun.contDiffAt (a.isOpen_source.mem_nhds (a.point_pointInv hp).1)).comp x
    (a.contDiffAt_chartInv hx hp)

/-- The change of frames from the chart to the patch is smooth. -/
theorem contDiffAt_chartChange (hx : x ∈ A.domain i) (hp : A.chart i x ∈ a.point '' a.source) :
    ContDiffAt ℝ ∞ (a.chartChange i Q) x :=
  (rotationFrames Q).contDiffAt_trans contDiffAt_id (a.contDiffAt_toFun_chartInv hx hp)
    (a.eventually_chartInv hx hp)

/-- **A connection in a chart from a patch.** -/
theorem apply_eq_pullForm {B : FrameOneForm A} (hB : Q.IsConnection B) (hx : x ∈ A.domain i)
    (hp : A.chart i x ∈ a.point '' a.source) (μ : Fin 3) :
    B i x μ = star (a.chartChange i Q x) *
        fderiv ℝ (a.chartChange i Q) x (EuclideanSpace.single μ 1) +
      star (a.chartChange i Q x) *
        (∑ ν, fderiv ℝ (a.chartInv i) x (EuclideanSpace.single μ 1) ν •
          a.pullForm B ν (a.chartInv i x)) * a.chartChange i Q x := by
  set e : Coord 3 := EuclideanSpace.single μ 1
  have hev := a.eventually_chartInv (Q := Q) hx hp
  obtain ⟨h1, h2, h3⟩ := hev.self_of_nhds
  have hlaw := (isPotential_formPotential hB).2.2 i a.index x h1 _ h2
    (fun y => a.toFun (a.chartInv i y)) (a.chartChange i Q) (a.contDiffAt_toFun_chartInv hx hp)
    (a.contDiffAt_chartChange hx hp) rfl (hev.mono fun y hy => ⟨hy.2.1, hy.2.2.symm⟩)
    (Eventually.of_forall fun y _ => rfl) e
  have hB' : formPotential B i x e = B i x μ := by
    simp [formPotential_apply, e]
  have hd : formPotential B a.index (a.toFun (a.chartInv i x))
      (fderiv ℝ (fun y => a.toFun (a.chartInv i y)) x e) =
      ∑ ν, fderiv ℝ (a.chartInv i) x e ν • a.pullForm B ν (a.chartInv i x) := by
    rw [show (fun y => a.toFun (a.chartInv i y)) = a.toFun ∘ a.chartInv i from rfl,
      fderiv_comp x ((a.contDiffOn_toFun.contDiffAt
        (a.isOpen_source.mem_nhds (a.point_pointInv hp).1)).differentiableAt (by simp))
        ((a.contDiffAt_chartInv hx hp).differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply]
    conv_lhs => rw [show fderiv ℝ (a.chartInv i) x e =
      ∑ ν, fderiv ℝ (a.chartInv i) x e ν • EuclideanSpace.single ν (1 : ℝ) by
        ext j; simp [Pi.single_apply]]
    simp only [map_sum, map_smul]
    rfl
  have hT : star (a.chartChange i Q x) * a.chartChange i Q x = 1 :=
    (Q.isRotation i a.index x _ h1 h2 h3).1
  rw [hlaw, hB', hd, mul_sub, ← mul_assoc, hT, one_mul, ← mul_assoc, sub_add_cancel]

/-- A difference of connections in a chart from a patch. -/
theorem sub_apply_eq_pullForm {B B' : FrameOneForm A} (hB : Q.IsConnection B)
    (hB' : Q.IsConnection B') (hx : x ∈ A.domain i) (hp : A.chart i x ∈ a.point '' a.source)
    (μ : Fin 3) :
    B' i x μ - B i x μ = star (a.chartChange i Q x) *
      (∑ ν, fderiv ℝ (a.chartInv i) x (EuclideanSpace.single μ 1) ν •
        (a.pullForm B' ν (a.chartInv i x) - a.pullForm B ν (a.chartInv i x))) *
          a.chartChange i Q x := by
  rw [a.apply_eq_pullForm hB hx hp μ, a.apply_eq_pullForm hB' hx hp μ]
  simp only [smul_sub, Finset.sum_sub_distrib, mul_sub, sub_mul]
  abel

end Patch

end GaugeAnalysis
