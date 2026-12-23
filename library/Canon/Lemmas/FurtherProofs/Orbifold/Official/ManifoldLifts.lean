/-
Maps of manifolds to the regular part of a bifold.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.LocalIso
import Canon.Lemmas.FurtherProofs.Orbifold.ExistsLift
import Canon.Lemmas.FurtherProofs.Orbifold.Official.OverCharts

/-!
# Maps to the regular part of a bifold

Off the singular set a bifold is a manifold.  Local diffeomorphisms to this manifold lift to the
manifold over the bifold.

## Main result

* `FurtherProofs.Orbifold.Official.exists_isLift_of_notMem`
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb
open FurtherProofs.Orbifold.OrbifoldSpace

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M] [T2Space M]
  {S : Set M} {A : BifoldAtlas n I M S} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace J X]

/-- **Local diffeomorphisms to the regular points of a bifold** lift. -/
theorem exists_isLift_of_notMem {j : OpenPartialHomeomorph X (Bifold A)} {x : X}
    (hx : x ∈ j.source) (hS : j x ∉ S) (hr : (lift x : Cover J X) ∈ regular)
    (h : IsLocalDiffeomorphAt (N := M) J I ∞ (fun z : Cover J X => j (proj z)) (lift x)) :
    ∃ e, OrbifoldSpace.IsLift (I' := J) (I := 𝓘(ℝ, Coord n)) j x e := by
  obtain ⟨f, hf⟩ : ∃ f : Cover J X → M, f = fun z => j (proj z) := ⟨_, rfl⟩
  rw [← hf] at h
  have hfx : f (lift x) = j x := (congrFun hf _).trans (congrArg j (proj_lift x))
  let i := Over.index (lift (j x) : Over A)
  let r := Over.coord (lift (j x) : Over A)
  have hr' : A.chart i r = f (lift x) := (chart_coord _).trans ((proj_lift (j x)).trans hfx.symm)
  have h0 : A.IsRegularPoint i r := by
    have h1 : r ∈ A.domain i := Over.coord_mem (lift (j x) : Over A)
    exact ⟨h1, not_not.1 (mt (A.chart_mem_iff i r h1).2 (by rwa [hr', hfx]))⟩
  have h1 := BifoldAtlas.isLocalDiffeomorphAt_chart h0
  have h2 : (h1.localInverse ∘ f) (lift x) = r :=
    (congrArg h1.localInverse hr'.symm).trans (h1.localInverse_left_inv h1.localInverse_mem_target)
  have h3 := h.comp (g := h1.localInverse) _ _ (hr' ▸ h1.localInverse_isLocalDiffeomorphAt)
  have h4 : Tendsto (h1.localInverse ∘ f) (𝓝 (lift x)) (𝓝 r) := by
    simpa only [ContinuousAt, h2] using h3.contMDiffAt.continuousAt
  have h5 := h1.localInverse_eventuallyEq_right
  rw [hr'] at h5
  refine exists_isLift hx (φ := Over.mk i ∘ h1.localInverse ∘ f)
    (h3.comp (g := Over.mk i) _ _ ⟨Over.diffeomorph A i, mem_of_eq_of_mem h2 h0.1,
      fun _ _ => rfl⟩) ?_
  filter_upwards [h4.eventually (BifoldAtlas.eventually_isRegularPoint h0),
    h.contMDiffAt.continuousAt.eventually h5, isOpen_regular.mem_nhds hr] with z h6 h7 h8
  refine ⟨(proj_mk h6.1).trans (h7.trans (congrFun hf z)), iff_of_true ?_ h8⟩
  rw [Function.comp_apply, mem_regular_iff, Over.index_mk, Over.coord_mk h6.1]
  exact h6.2

end FurtherProofs.Orbifold.Official
