/-
First lemmas: the triangle of a dual pair of systems.
-/
import Canon.HeegaardFloer.AbsoluteGrading
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Mathlib.Topology.Separation.Connected

/-!
# The triangle of a dual pair of systems: first lemmas
-/

noncomputable section

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
    Manifold3
open scoped Manifold ContDiff Topology Matrix Real

namespace FloerTheory.GradingAgreement

/-- A point on a family of curves off finitely many others has one on each circle. -/
theorem exists_not_mem_union {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {d : ℕ} {g h h' : Fin d → Circle → S} (hg : IsCurveFamily g)
    (hh : IsCurveFamily h) (hh' : IsCurveFamily h') (hgh : Crosses g h) (hgh' : Crosses g h')
    (i : Fin d) : ∃ s, g i s ∉ circleSet h ∪ circleSet h' := by
  have : Nontrivial Circle := ⟨1, Circle.exp π, fun h => by
    have h' := congrArg (fun w : Circle => (w : ℂ)) h
    norm_num at h'⟩
  have : Infinite Circle := PreconnectedSpace.infinite
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (infinite_range_of_injective (hg.injective i)).exists_notMem_finset
    (((finite_curves_inter hg hh hgh).union (finite_curves_inter hg hh' hgh')).toFinset)
  refine ⟨s, fun hm => hs ?_⟩
  rw [Set.Finite.mem_toFinset]
  exact hm.imp (fun hm => ⟨mem_iUnion.2 ⟨i, mem_range_self s⟩, hm⟩)
    fun hm => ⟨mem_iUnion.2 ⟨i, mem_range_self s⟩, hm⟩

end FloerTheory.GradingAgreement

end
