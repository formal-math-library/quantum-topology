/-
The regular part of a bifold as a Riemannian manifold.
-/
import Canon.Lemmas.FurtherProofs.BifoldPart.Atlas
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.FrameMap
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Bundle
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Frame

/-!
# The regular part of a bifold

The points of a bifold off the singular set are the regular points of the orbifold.  As a manifold
with the restricted bifold metric they are isometric to the regular part of the orbifold.

## Main definition

* `FurtherProofs.Orbifold.Official.toRegular`: the regular part of a bifold is that of the
  orbifold.

## Main result

* `FurtherProofs.Orbifold.Official.isIsometry_toRegular`: it is an isometry.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open FurtherProofs.InstantonKnot.Official (wholeSection exists_mfderiv_frame)

noncomputable section

namespace FurtherProofs.Orbifold.Official

open OrbifoldSpace BifoldPart RegularPart

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}

/-- The regular points of the orbifold are the points off the singular set. -/
theorem lift_mem_regular_iff_notMem (p : Bifold A) :
    (lift p : Over A) ∈ (regular : Set (Over A)) ↔ p ∉ S := by
  have h : A.chart (Over.index (lift p)) (Over.coord (lift p)) = p :=
    (chart_coord (lift p : Over A)).trans (proj_lift p)
  have h1 := A.chart_mem_iff _ _ (Over.coord_mem (lift p : Over A))
  rw [h] at h1
  rw [mem_regular_iff, ← not_iff_not, ← h1, not_not]
  rfl

variable (A) in
/-- The regular part of a bifold is that of the orbifold. -/
def toRegular : regularPart A ≃ₜ RegularPart 𝓘(ℝ, Coord n) (Bifold A) where
  toFun p := ⟨p.1, (lift_mem_regular_iff_notMem _).2 p.2⟩
  invFun p := ⟨p.1, (lift_mem_regular_iff_notMem _).1 p.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

instance : LindelofSpace (regularPart A) :=
  have := (toRegular A).isInducing.secondCountableTopology
  inferInstance

/-- The chosen point over a regular point, in a piece of a chart. -/
private theorem exists_piece_lift (q : regularPart A) : ∃ p : Piece A (regularPart A),
    p.index = (Over.index (lift (toRegular A q).1 : Over A)).1 ∧
      Over.coord (lift (toRegular A q).1 : Over A) ∈ p.domain := by
  set y : Over A := lift (toRegular A q).1
  have hy : A.chart y.index y.coord = q := (chart_coord y).trans (proj_lift (toRegular A q).1)
  obtain ⟨p, hp, hx, -⟩ := exists_piece (A := A) (O := regularPart A) (i := y.index)
    (x := y.coord) ⟨y.coord_mem, mem_regular_iff.1 (toRegular A q).2⟩ (hy ▸ q.2) univ_mem
  exact ⟨p, hp, hx⟩

/-- The sheet through the chosen point over a regular point, in a chart. -/
private theorem sheetAt_comp_chart (q : regularPart A) {p : Piece A (regularPart A)}
    (hp : p.index = (Over.index (lift (toRegular A q).1 : Over A)).1)
    (hq : Over.coord (lift (toRegular A q).1 : Over A) ∈ p.domain) :
    (fun z => sheetAt (toRegular A q) (toRegular A z)) ∘ p.chart
      =ᶠ[𝓝 (Over.coord (lift (toRegular A q).1 : Over A))]
        Over.mk (Over.index (lift (toRegular A q).1 : Over A)) := by
  set y : Over A := lift (toRegular A q).1
  have h1 : sheetAt (toRegular A q) (toRegular A q) = y := sheetAt_self _
  have h2 : ∀ᶠ x in 𝓝 y.coord, Over.mk y.index x ∈ (sheetAt (toRegular A q)).target := by
    have h := (sheetAt (toRegular A q)).open_target.mem_nhds
      ((sheetAt (toRegular A q)).map_source (mem_source_sheetAt _))
    rw [h1, Over.nhds_eq] at h
    exact h
  filter_upwards [h2, p.isOpen_domain.mem_nhds hq] with x hx hxp
  refine (isSheet_sheetAt (toRegular A q)).apply_eq hx ?_
  have h3 : x ∈ A.domain y.index := hp ▸ (p.isRegularPoint hxp).1
  have h4 := chart_coord (Over.mk y.index x)
  rw [Over.index_mk, Over.coord_mk h3] at h4
  refine h4.symm.trans ?_
  rw [← hp]
  exact (p.coe_chart hxp).symm

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- The regular part in a chart near a point. -/
private theorem exists_local (q : regularPart A) :
    ∃ (p : Piece A (regularPart A)) (x : Coord n) (j : charts A), x ∈ p.domain ∧
      p.chart x = q ∧ p.index = j.1 ∧ Over.mk j x = lift (toRegular A q).1 ∧
        ContMDiffAt I 𝓘(ℝ, Coord n) ∞ (fun z => sheetAt (toRegular A q) (toRegular A z)) q ∧
          (∀ᶠ z in 𝓝 q, p.chart (Over.coord (sheetAt (toRegular A q) (toRegular A z))) = z) ∧
            (fun z => sheetAt (toRegular A q) (toRegular A z)) ∘ p.chart =ᶠ[𝓝 x] Over.mk j := by
  obtain ⟨p, hp, hx⟩ := exists_piece_lift q
  have hc := sheetAt_comp_chart q hp hx
  set y : Over A := lift (toRegular A q).1
  have hq : p.chart y.coord = q := Subtype.ext ((p.coe_chart hx).trans
    ((congrArg (fun i => A.chart i y.coord) hp).trans ((chart_coord y).trans
      (proj_lift (toRegular A q).1))))
  let B := atlas A (regularPart A) (disjoint_regularPart A)
  have hB : InjOn (B.chart p) (B.domain p) := injOn_chart p.convex_domain fun x hx =>
    isFree_of_mem_domain hx
  have hqp : q ∈ B.chart p '' B.domain p := ⟨y.coord, hx, hq⟩
  let σ := wholeSection (I := I) (A := B) (i := p) p.convex_domain
  have h1 : ContMDiffAt I 𝓘(ℝ, Coord n) ∞ (inv B p) q :=
    σ.contMDiffOn_toFun.contMDiffAt (σ.isOpen_baseSet.mem_nhds hqp)
  have h2 : inv B p q = y.coord := by
    rw [← hq]
    exact inv_chart hB hx
  have h3 : ∀ᶠ z in 𝓝 q, inv B p z ∈ p.domain ∧ p.chart (inv B p z) = z ∧
      sheetAt (toRegular A q) (toRegular A z) = Over.mk y.index (inv B p z) := by
    have h4 := h1.continuousAt.tendsto
    rw [h2] at h4
    filter_upwards [h4.eventually hc, σ.isOpen_baseSet.mem_nhds hqp] with z hz hz'
    have h5 : p.chart (inv B p z) = z := (inv_spec hz').2
    refine ⟨(inv_spec hz').1, h5, ?_⟩
    rw [← hz, Function.comp_apply, h5]
  refine ⟨p, y.coord, y.index, hx, hq, hp, Over.mk_coord y, ?_, ?_, hc⟩
  · refine ContMDiffAt.congr_of_eventuallyEq (ContMDiffAt.comp q (g := Over.mk y.index) ?_ h1)
      (h3.mono fun z hz => hz.2.2)
    rw [h2]
    exact (Over.contMDiffOn_mk y.index).contMDiffAt ((A.isOpen_domain _).mem_nhds y.coord_mem)
  · filter_upwards [h3] with z hz
    rw [hz.2.2, Over.coord_mk (hp ▸ (p.isRegularPoint hz.1).1), hz.2.1]

variable (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))

/-- **The regular part of a bifold** as a manifold is isometric to that of the orbifold. -/
theorem isIsometry_toRegular :
    (InstantonKnot.Official.frameCover (I := I) (metric (disjoint_regularPart A) g)
      (isOriented_atlas (disjoint_regularPart A) ho)
        fun p => p.convex_domain).toMetricFrame.IsIsometry (metricFrame g ho hA).onRegular
          (toRegular A).toOpenPartialHomeomorph := by
  have hs (q : regularPart A) := (isSheet_sheetAt (toRegular A q))
  have hd (q : regularPart A) : ContMDiffAt I 𝓘(ℝ, Coord n) ∞ (toRegular A) q := by
    obtain ⟨p, x, j, hx, hq, hp, hy, h1, h2, h3⟩ := exists_local q
    have h4 := (sheetAt (toRegular A q)).map_source (mem_source_sheetAt (toRegular A q))
    refine ContMDiffAt.congr_of_eventuallyEq (ContMDiffAt.comp q
      ((hs q).contMDiffOn_symm.contMDiffAt ((sheetAt (toRegular A q)).open_target.mem_nhds h4)) h1)
        ?_
    filter_upwards [(toRegular A).continuous.continuousAt.eventually_mem
      ((sheetAt (toRegular A q)).open_source.mem_nhds (mem_source_sheetAt _))] with z hz
    exact ((sheetAt (toRegular A q)).left_inv hz).symm
  refine ⟨fun q _ => (hd q).contMDiffWithinAt, fun z _ => ?_, fun q _ => ?_⟩
  · obtain ⟨q, rfl⟩ := (toRegular A).surjective z
    obtain ⟨p, x, j, hx, hq, hp, hy, h1, h2, h3⟩ := exists_local q
    have h4 : Over.coord (sheetAt (toRegular A q) (toRegular A q)) = x := by
      rw [sheetAt_self, ← hy, Over.coord_mk (hp ▸ (p.isRegularPoint hx).1)]
    have h5 : ContMDiffAt 𝓘(ℝ, Coord n) I ∞ p.chart
        (Over.coord (sheetAt (toRegular A q) (toRegular A q))) := by
      rw [h4]
      exact (atlas A _ (disjoint_regularPart A)).contMDiffAt_chart p x hx (isFree_of_mem_domain hx)
    have h6 := h5.comp (toRegular A q) (Over.contMDiff_coord.contMDiffAt.comp (toRegular A q)
      ((hs q).contMDiffOn.contMDiffAt ((sheetAt (toRegular A q)).open_source.mem_nhds
        (mem_source_sheetAt _))))
    refine (h6.congr_of_eventuallyEq ?_).contMDiffWithinAt
    have h7 := (toRegular A).symm.continuous.tendsto (toRegular A q)
    rw [(toRegular A).symm_apply_apply] at h7
    filter_upwards [h7.eventually h2] with w hw
    rw [(toRegular A).apply_symm_apply] at hw
    exact hw.symm
  · obtain ⟨p, x, j, hx, hq, hp, hy, h1, h2, h3⟩ := exists_local q
    have hJ : jacobian id x = 1 := by
      ext a b
      simp [jacobian, Matrix.one_apply]
    have hxj : x ∈ A.domain j := hp ▸ (p.isRegularPoint hx).1
    obtain ⟨R, hR, h4⟩ := exists_mfderiv_frame (metric (disjoint_regularPart A) g)
      (isOriented_atlas (disjoint_regularPart A) ho) (fun p => p.convex_domain) (overMetric g)
      (isOriented_overAtlas A) (fun i => hA i.1) (i := p) (j := j) (x := x) hx (ψ := id) hxj
      differentiableAt_id
      (by simp only [hJ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
          exact congrArg (fun i => g.gram i x) hp.symm) (by simp [hJ])
      (f := fun z => sheetAt (toRegular A q) (toRegular A z))
      (by rw [show (atlas A _ (disjoint_regularPart A)).chart p x = q from hq]
          exact h1.mdifferentiableAt (by simp)) h3
    rw [show (atlas A _ (disjoint_regularPart A)).chart p x = q from hq] at h4
    refine ⟨R, hR, fun a => ?_⟩
    have h5 (v : TangentSpace I q) : (mfderiv I 𝓘(ℝ, Coord n)
        (fun z => sheetAt (toRegular A q) (toRegular A z)) q v : Coord n) =
          mfderiv I 𝓘(ℝ, Coord n) (toRegular A) q v := by
      have h6 := mfderiv_comp q (((hs q).contMDiffOn.contMDiffAt
        ((sheetAt (toRegular A q)).open_source.mem_nhds
          (mem_source_sheetAt _))).mdifferentiableAt (by simp)) ((hd q).mdifferentiableAt (by simp))
      refine (congrArg (fun L : E →L[ℝ] Coord n => L v) h6).trans (mfderiv_sheetAt _ _)
    refine (h5 _).symm.trans ((h4 a).trans (Finset.sum_congr rfl fun b _ =>
      congrArg (R a b • ·) ?_))
    have h6 : (metricFrame g ho hA).onRegular.frame b (toRegular A q) =
        ∑ l, InvariantMetric.spin (isIsometry_move g ho hA) (base (lift (toRegular A q).1))
          (lift (toRegular A q).1) b l • (overFrame g hA).frame l (lift (toRegular A q).1) := rfl
    rw [InvariantMetric.spin_base_lift] at h6
    refine Eq.trans ?_ h6.symm
    have h7 : sheetAt (toRegular A q) (toRegular A q) = lift (toRegular A q).1 := sheetAt_self _
    refine (congrArg (fun y => ((overFrame g hA).frame b y : Coord n)) h7).trans ?_
    simp [Matrix.one_apply]
    rfl

end FurtherProofs.Orbifold.Official
