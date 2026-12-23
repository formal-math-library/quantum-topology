/-
The moves of a bifold as changes of charts.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldPositive
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Cover

/-!
# The moves of a bifold

The regular points of the manifold over a bifold are those which no sign change of their chart
fixes.  The moves are changes of charts.

## Main results

* `FurtherProofs.Orbifold.Official.mem_regular_iff`: the regular points.
* `FurtherProofs.Orbifold.Official.exists_isLift_move`: the moves.
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}

theorem proj_mk {i : charts A} {x : Coord n} (hx : x ∈ A.domain i) :
    (proj (Over.mk i x) : Bifold A) = A.chart i x := by
  rw [← chart_coord, Over.index_mk, Over.coord_mk hx]

/-- **The regular points** are the free ones. -/
theorem mem_regular_iff {y : Over A} :
    y ∈ (regular : Set (Over A)) ↔ IsFree (A.axes y.index) y.coord := by
  refine ⟨fun h s hs hsy => ?_, fun h => ?_⟩
  · obtain ⟨V, hV, hi⟩ : ∃ V : Set (Over A), V ∈ 𝓝 y ∧ InjOn (proj : Over A → Bifold A) V := h
    have h1 : Over.mk y.index ⁻¹' V ∈ 𝓝 y.coord := by
      rw [← Filter.mem_map, ← y.nhds_eq]
      exact hV
    have h2 : signAct s ⁻¹' (Over.mk y.index ⁻¹' V) ∈ 𝓝 y.coord :=
      (GaugeAnalysis.continuous_signAct s).continuousAt.preimage_mem_nhds (by rwa [hsy])
    obtain ⟨O, hO, hOo, hyO⟩ := mem_nhds_iff.1 (Filter.inter_mem
      ((A.isOpen_domain y.index).mem_nhds y.coord_mem) (Filter.inter_mem h1 h2))
    obtain ⟨x, hx, hxf⟩ := (closure_nonempty_iff (s := O ∩ {x | IsFree (A.axes y.index) x})).1
      ⟨_, GaugeAnalysis.mem_closure_isFree hOo hyO⟩
    obtain ⟨hxd, hxV, hsV⟩ := hO hx
    have hsd := A.stable_domain y.index s hs hxd
    refine hxf s hs ?_
    rw [← Over.coord_mk hsd, hi hsV hxV, Over.coord_mk hxd]
    rw [proj_mk hsd, proj_mk hxd]
    exact ((A.chart_eq_iff _ x hxd _ hsd).2 ⟨s, hs, rfl⟩).symm
  · exact (isOrbifoldAtlas A).isRegularPoint (i := y.index) (y := ⟨y.coord, y.coord_mem⟩)
      fun g hg => Subtype.ext (h g.1 g.2 (congrArg Subtype.val hg))

/-- **Near each point a move is a change of charts.** -/
theorem exists_isLift_move {m : Move 𝓘(ℝ, Coord n) (Bifold A)} {y : Over A}
    (hy : y ∈ (move m).source) : ∃ U ψ, A.IsLift y.index (Over.index (move m y)) U ψ ∧
      y.coord ∈ U ∧ ∀ x ∈ U, Over.mk y.index x ∈ (move m).source ∧
        move m (Over.mk y.index x) = Over.mk (Over.index (move m y)) (ψ x) := by
  set i := y.index
  set j := Over.index (move m y)
  set W : Set (Over A) := (move m).source ∩ move m ⁻¹' {z : Over A | z.index = j}
  have hW : IsOpen W := (move m).isOpen_inter_preimage (Over.isOpen_index_eq j)
  refine ⟨A.domain i ∩ Over.mk i ⁻¹' W, fun x => Over.coord (move m (Over.mk i x)),
    ⟨(Over.contMDiffOn_mk i).continuousOn.isOpen_inter_preimage (A.isOpen_domain i) hW,
      inter_subset_left, fun x hx => ?_, ?_, fun x hx => ?_⟩, ⟨y.coord_mem, ?_⟩,
    fun x hx => ⟨hx.2.1, ?_⟩⟩
  · have h := Over.coord_mem (move m (Over.mk i x))
    rwa [hx.2.2] at h
  · exact (Over.contMDiff_coord.comp_contMDiffOn ((contMDiffOn_move m).comp
      ((Over.contMDiffOn_mk i).mono inter_subset_left) fun x hx => hx.2.1)).contDiffOn
  · have h := chart_coord (move m (Over.mk i x))
    rw [hx.2.2, proj_move m hx.2.1, proj_mk hx.1] at h
    exact h
  · rw [mem_preimage, y.mk_coord]
    exact ⟨hy, rfl⟩
  · have h := Over.mk_coord (move m (Over.mk i x))
    rw [hx.2.2] at h
    exact h.symm

end FurtherProofs.Orbifold.Official
