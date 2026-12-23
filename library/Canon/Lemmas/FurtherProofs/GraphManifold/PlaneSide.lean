/-
A side of a closed plane in a simply connected space is simply connected.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# The sides of a closed plane

A closed plane in a simply connected space divides it into sides.  The plane is an absolute
retract, so that each side, together with the plane, is a retract of the space.

## Main results

* `GraphManifold.simplyConnectedSpace_side`: the sides are simply connected.
-/

open Set Topology

namespace FurtherProofs.GraphManifold

/-- **A side of a closed plane in a simply connected space is simply connected**, since it is a
retract of the space. -/
theorem simplyConnectedSpace_side {E : Type*} [TopologicalSpace E] [NormalSpace E]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {A B : Set E} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : A ∪ B = univ) (e : ↥(A ∩ B) ≃ₜ ℂ) :
    SimplyConnectedSpace A ∧ LocallyPathConnectedSpace A := by
  classical
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (hA.inter hB) (e : C(↥(A ∩ B), ℂ))
  let r (y : E) : E := if y ∈ A then y else e.symm (g y)
  have hr₁ (y) (hy : y ∈ A) : r y = y := if_pos hy
  have hr₂ (y) (hy : y ∈ B) : r y = e.symm (g y) := by
    by_cases h : y ∈ A
    · rw [hr₁ y h, show g y = e ⟨y, h, hy⟩ from DFunLike.congr_fun hg ⟨y, h, hy⟩,
        e.symm_apply_apply]
    · exact if_neg h
  have hr : Continuous r := by
    rw [← continuousOn_univ, ← hAB]
    exact (continuousOn_id.congr hr₁).union_of_isClosed
      ((by fun_prop : Continuous fun y => (e.symm (g y) : E)).continuousOn.congr hr₂) hA hB
  have hrA (y) : r y ∈ A := by
    by_cases h : y ∈ A
    · rwa [hr₁ y h]
    · rw [show r y = e.symm (g y) from if_neg h]
      exact (e.symm (g y)).2.1
  have hinv : Function.LeftInverse (fun y => ⟨r y, hrA y⟩ : E → A) (↑) := fun a =>
    Subtype.ext (hr₁ a a.2)
  refine ⟨isSimplyConnected_iff_exists_homotopy_refl_forall_mem.2 ⟨?_, fun x p hp => ?_⟩,
    (IsQuotientMap.of_inverse continuous_subtype_val (hr.subtype_mk hrA)
      hinv).locallyPathConnectedSpace⟩
  · have := hinv.surjective.pathConnectedSpace (hr.subtype_mk hrA)
    exact isPathConnected_iff_pathConnectedSpace.2 this
  · obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic p (.refl x)
    have hx : x ∈ A := p.source ▸ hp 0
    refine ⟨⟨⟨⟨fun t => r (H t), hr.comp H.continuous⟩, fun t => ?_, fun t => ?_⟩,
      fun s t ht => ?_⟩, fun t => hrA _⟩
    · exact (congrArg r (H.apply_zero t)).trans (hr₁ _ (hp t))
    · exact (congrArg r (H.apply_one t)).trans (hr₁ _ hx)
    · exact (congrArg r (H.eq_fst s ht)).trans (hr₁ _ (hp t))

end FurtherProofs.GraphManifold
