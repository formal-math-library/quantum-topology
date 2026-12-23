/-
Lifts of a partial homeomorphism of orbifolds near regular points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Lift
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Space

/-!
# Lifts near regular points

Near a regular point two lifts of a partial homeomorphism of orbifolds differ by the moves between
the points over the same point.

## Main results

* `FurtherProofs.Orbifold.OrbifoldSpace.IsLift.comp_move_eventuallyEq`
* `FurtherProofs.Orbifold.OrbifoldSpace.IsLift.exists_comp_move_eventuallyEq`: a lift near any
  point of its domain.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace FurtherProofs.Orbifold.OrbifoldSpace.IsLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {j : OpenPartialHomeomorph X' X} {x : X'}
  {e e₁ : OpenPartialHomeomorph (Cover I' X') (Cover I X)} {y : Cover I' X'}

/-- **Near a regular point** two lifts differ by the moves from the chosen points. -/
theorem comp_move_eventuallyEq (h : IsLift j x e) (hy : y ∈ e.source) (hr : y ∈ regular)
    (h₁ : IsLift j (proj y) e₁) :
    e ∘ move (base y) =ᶠ[𝓝 (lift (proj y))] move (base (e y)) ∘ e₁ := by
  obtain ⟨W, hW, hyW, -, hinj⟩ := exists_injOn_proj ((h.mem_regular_iff hy).2 hr)
  have h2 : e₁ (lift (proj y)) = lift (proj (e y)) :=
    h₁.apply_lift.trans (congrArg lift (h.proj_apply hy).symm)
  have h3 : Tendsto (move (base y)) (𝓝 (lift (proj y))) (𝓝 y) := by
    have h4 := ((move (base y)).continuousAt (OrbifoldSpace.lift_mem_source y)).tendsto
    rwa [move_base] at h4
  have h4 : Tendsto e₁ (𝓝 (lift (proj y))) (𝓝 (lift (proj (e y)))) := by
    rw [h.proj_apply hy]
    exact h₁.tendsto_lift
  have h5 : Tendsto (move (base (e y))) (𝓝 (lift (proj (e y)))) (𝓝 (e y)) := by
    have h6 := ((move (base (e y))).continuousAt (OrbifoldSpace.lift_mem_source (e y))).tendsto
    rwa [move_base] at h6
  filter_upwards [(move (base y)).open_source.mem_nhds (OrbifoldSpace.lift_mem_source y),
    h3.eventually (e.open_source.mem_nhds hy),
    ((e.continuousAt hy).tendsto.comp h3).eventually (hW.mem_nhds hyW),
    e₁.open_source.mem_nhds h₁.lift_mem_source,
    h4.eventually ((move (base (e y))).open_source.mem_nhds (OrbifoldSpace.lift_mem_source (e y))),
    (h5.comp h4).eventually (hW.mem_nhds hyW)] with z hz hze hzW hz₁ hzm hzW'
  refine hinj hzW hzW' ?_
  exact (h.proj_apply hze).trans ((congrArg j (proj_move _ hz)).trans
    ((h₁.proj_apply hz₁).symm.trans (proj_move _ hzm).symm))

/-- **A lift near another point** of the domain of a lift. -/
theorem exists_comp_move_eventuallyEq (h : IsLift j x e) (hy : y ∈ e.source) :
    ∃ e₁, IsLift j (proj y) e₁ ∧
      e ∘ move (base y) =ᶠ[𝓝 (lift (proj y))] move (base (e y)) ∘ e₁ := by
  have h1 := OrbifoldSpace.lift_mem_source y
  have h2 := OrbifoldSpace.lift_mem_source (e y)
  have h3 : e y ∈ (move (base (e y))).target := by
    have h4 := (move (base (e y))).map_source h2
    rwa [move_base] at h4
  have h4 : (move (base (e y))).symm (e y) = lift (j (proj y)) := by
    have h5 := (move (base (e y))).left_inv h2
    rwa [move_base, h.proj_apply hy] at h5
  have h5 {z : Cover I X} (hz : z ∈ (move (base (e y))).target) :
      proj ((move (base (e y))).symm z) = proj z := by
    have h6 := proj_move (base (e y)) ((move (base (e y))).map_target hz)
    rwa [(move (base (e y))).right_inv hz, eq_comm] at h6
  have h6 {z : Cover I X} (hz : z ∈ (move (base (e y))).target) :
      (move (base (e y))).symm z ∈ regular ↔ z ∈ regular := by
    have h6 := move_mem_regular_iff (base (e y)) ((move (base (e y))).map_target hz)
    rwa [(move (base (e y))).right_inv hz, iff_comm] at h6
  refine ⟨(move (base y)).trans (e.trans (move (base (e y))).symm), ⟨?_, ?_, ⟨h1, ?_, ?_⟩, ?_,
    fun {z} hz => ?_, fun {z} hz => ?_, fun {z} hz => ?_⟩, ?_⟩
  · exact ((contMDiffOn_move_symm (base (e y))).comp' h.contMDiffOn).comp' (contMDiffOn_move _)
  · exact (contMDiffOn_move_symm (base y)).comp' (h.contMDiffOn_symm.comp'
      (contMDiffOn_move (base (e y))))
  · show move (base y) (lift (proj y)) ∈ e.source
    rwa [move_base]
  · show e (move (base y) (lift (proj y))) ∈ (move (base (e y))).target
    rwa [move_base]
  · show (move (base (e y))).symm (e (move (base y) (lift (proj y)))) = _
    rw [move_base, h4]
  · have h7 : proj (move (base y) z) ∈ j.source := h.proj_mem_source hz.2.1
    rwa [proj_move _ hz.1] at h7
  · exact (h5 hz.2.2).trans ((h.proj_apply hz.2.1).trans (congrArg j (proj_move _ hz.1)))
  · exact (h6 hz.2.2).trans ((h.mem_regular_iff hz.2.1).trans (move_mem_regular_iff _ hz.1))
  · have h7 : ContinuousAt (e ∘ move (base y)) (lift (proj y)) := by
      refine ContinuousAt.comp ?_ ((move (base y)).continuousAt h1)
      rw [move_base]
      exact e.continuousAt hy
    have h8 := h7.eventually ((move (base (e y))).open_target.eventually_mem (by
      rwa [Function.comp_apply, move_base]))
    filter_upwards [h8] with z hz using ((move (base (e y))).right_inv hz).symm

end FurtherProofs.Orbifold.OrbifoldSpace.IsLift
