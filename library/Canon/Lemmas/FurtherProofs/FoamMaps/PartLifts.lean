/-
The lifts of parts of bifolds.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.PartMap
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceMap

/-!
# Lifts of parts of bifolds

A part of a bifold lifts near each point to a map between the manifolds over the two bifolds, which
is a change of charts in coordinates.  So it keeps the orientation.

## Main results

* `FurtherProofs.FoamMaps.IsPart.exists_isLift`: the lifts.
* `FurtherProofs.FoamMaps.IsPart.isPositive`: the orientation.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.Orbifold.OrbifoldSpace

namespace FurtherProofs.FoamMaps.IsPart

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] [LindelofSpace W] [T2Space W] {S : Set W} {A : BifoldAtlas n I W S}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W']
  [LindelofSpace W'] [T2Space W'] [Nonempty W'] {S' : Set W'} {A' : BifoldAtlas n I' W' S'}
  {j : W' → W} {k : A'.Index → A.Index} (h : IsPart A' A j k)
include h

/-- **The lifts of a part.** -/
theorem exists_isLift (x : Bifold A') :
    ∃ (i : charts A') (p : Coord n) (e : OpenPartialHomeomorph (Over A') (Over A)),
      i = Over.index (lift x : Over A') ∧ p = Over.coord (lift x : Over A') ∧
      OrbifoldSpace.IsLift (I' := 𝓘(ℝ, Coord n)) (I := 𝓘(ℝ, Coord n)) h.map x e ∧
        ∃ U, A.IsLift (k i) (chosen (k i) p).index U (toChosen (k i) p) ∧ ∀ y ∈ e.source,
          Over.index y = i ∧ Over.coord y ∈ U ∧
            e y = Over.mk (chosen (k i) p).index (toChosen (k i) p (Over.coord y)) := by
  obtain ⟨i, hi⟩ : ∃ i, i = Over.index (lift x : Over A') := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = Over.coord (lift x : Over A') := ⟨_, rfl⟩
  have hpi : p ∈ A'.domain i := hp ▸ hi ▸ Over.coord_mem _
  obtain ⟨d, hd, hpd, hdp, hdl, hda⟩ :=
    exists_chosenChart (A := A) (i := k i) (h.domain_eq i ▸ hpi)
  let e : OpenPartialHomeomorph (Over A') (Over A) :=
    (Over.diffeomorph A' i).toOpenPartialHomeomorph.symm.trans d
  have he (y : Over A') : e y = d (Over.coord y) := rfl
  have hs {y : Over A'} (hy : y ∈ e.source) : Over.index y = i ∧ Over.coord y ∈ d.source := hy
  refine ⟨i, p, e, hi, hp, ⟨?_, ?_, ⟨hi.symm, ?_⟩, ?_, fun _ => mem_univ _, fun {y} hy => ?_,
    fun {y} hy => ?_⟩, d.source, hdl, fun y hy => ⟨(hs hy).1, (hs hy).2,
      (he y).trans (hda _)⟩⟩
  · exact hd.contMDiffOn.comp Over.contMDiff_coord.contMDiffOn fun y hy => (hs hy).2
  · exact (Over.contMDiffOn_mk i).comp (hd.contMDiffOn_symm.mono inter_subset_left) fun y hy => hy.2
  · change Over.coord (lift x : Over A') ∈ d.source
    rwa [← hp]
  · rw [he, ← hp, hdp, chosen, h.chart_eq i hpi, hi, hp, chart_coord, proj_lift]
    rfl
  · have h1 := hdl.2.1 (hs hy).2
    rw [he, hda]
    refine (proj_mk_of_isLift hdl (hs hy).2).trans ((h.chart_eq i (h.domain_eq i ▸ h1)).trans ?_)
    rw [← (hs hy).1]
    rfl
  · have h1 := hdl.2.1 (hs hy).2
    have h2 := hdl.2.2.1 (hs hy).2
    rw [he, hda, mem_regular_iff, Over.index_mk, Over.coord_mk h2, ← not_iff_not,
      ← A.chart_mem_iff _ _ h2, hdl.2.2.2.2 _ (hs hy).2, A.chart_mem_iff _ _ h1, not_iff_not,
      h.axes_eq, mem_regular_iff, (hs hy).1]

/-- **A part keeps the orientation**, for any metrics. -/
theorem isPositive (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
    (g' : BifoldMetric A') (ho' : A'.IsOriented) (hA' : ∀ i, Convex ℝ (A'.domain i)) :
    (metricFrame g' ho' hA').IsPositive (metricFrame g ho hA) h.map := by
  refine MetricFrame.isPositive_of_det_pos fun x _ => ?_
  obtain ⟨i, p, e, hi, hp, he, U, hU, hy⟩ := h.exists_isLift x
  obtain ⟨hxi, hxU, -⟩ := hy _ he.lift_mem_source
  have hpi : p ∈ A'.domain i := hp ▸ hi ▸ Over.coord_mem _
  have hpU : p ∈ U := hp ▸ hxU
  have h1 : Over.mk i p = lift x := by rw [hi, hp, Over.mk_coord]
  have h2 : ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ (Over.mk i : Coord n → Over A') p :=
    (Over.contMDiffOn_mk i).contMDiffAt ((A'.isOpen_domain i).mem_nhds hpi)
  refine ⟨e, he, ?_⟩
  have h3 : e ∘ Over.mk i =ᶠ[𝓝 p] Over.mk (chosen (k i) p).index ∘ toChosen (k i) p := by
    filter_upwards [h2.continuousAt.eventually_mem (e.open_source.mem_nhds
      (h1 ▸ he.lift_mem_source)), (A'.isOpen_domain i).mem_nhds hpi] with z hz hz'
    refine (hy _ hz).2.2.trans (congrArg (fun z => Over.mk _ (toChosen (k i) p z)) ?_)
    exact Over.coord_mk hz'
  obtain ⟨R, hR, -, h4⟩ := (hasGram g' ho' hA' hpi).exists_matrix (hasGram g ho hA
    (hU.2.2.1 hpU)) (f := e)
    (h1.symm ▸ (he.contMDiffAt he.lift_mem_source).mdifferentiableAt (by simp))
    (h2.mdifferentiableAt (by simp))
    ((hU.2.2.2.1.contDiffAt (hU.1.mem_nhds hpU)).differentiableAt (by simp))
    (((Over.contMDiffOn_mk _).contMDiffAt ((A.isOpen_domain _).mem_nhds
      (hU.2.2.1 hpU))).mdifferentiableAt (by simp)) h3
  rw [h1] at h4
  have h5 : (metricFrame g' ho' hA').cover.derivMatrix (metricFrame g ho hA).cover e (lift x) = R :=
    (metricFrame g ho hA).cover.eq_of_sum_smul_frame_eq fun a =>
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum _ _ e _ a).symm.trans (h4 a)
  exact h5 ▸ hR (ho _ _ U _ hU _ hpU)

end FurtherProofs.FoamMaps.IsPart
