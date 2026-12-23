/-
Lifts of local diffeomorphisms of orbifolds through given points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ExistsLift
import Canon.Lemmas.FurtherProofs.Orbifold.LocalDiffeomorph

/-!
# Lifts through given points

A lift of a partial homeomorphism of orbifolds is taken at the chosen points over the given ones.
With moves before and after it lifts are obtained near all points of the manifolds, and such a lift
gives one at the chosen points.

## Main results

* `FurtherProofs.Orbifold.OrbifoldSpace.IsLocalDiffeomorphAt.exists_lift`: lifts through given
  points.
* `FurtherProofs.Orbifold.OrbifoldSpace.exists_isLift_proj`: the lift at the chosen point.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace FurtherProofs.Orbifold.OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {Y : Type*}
  [TopologicalSpace Y] [OrbifoldSpace J Y] {f : X → Y}

/-- The inverse of a move lies over the identity. -/
private theorem move_symm (m : Move I X) {z : Cover I X} (hz : z ∈ (move m).target) :
    proj ((move m).symm z) = proj z ∧ ((move m).symm z ∈ regular ↔ z ∈ regular) := by
  have h1 := (move m).map_target hz
  have h2 := proj_move m h1
  have h3 := move_mem_regular_iff m h1
  rw [(move m).right_inv hz] at h2 h3
  exact ⟨h2.symm, h3.symm⟩

private theorem mem_target_base (u : Cover I X) : u ∈ (move (base u)).target := by
  have h := (move (base u)).map_source (lift_mem_source u)
  rwa [move_base] at h

private theorem move_base_symm (u : Cover I X) : (move (base u)).symm u = lift (proj u) :=
  (congrArg (move (base u)).symm (move_base u)).symm.trans
    ((move (base u)).left_inv (lift_mem_source u))

/-- **Lifts through given points.**  A local diffeomorphism lifts near each two points which lie
over one point and its value. -/
theorem IsLocalDiffeomorphAt.exists_lift {u : Cover I X} {w : Cover J Y}
    (hf : IsLocalDiffeomorphAt I J f (proj u)) (hw : proj w = f (proj u)) :
    ∃ g : OpenPartialHomeomorph (Cover I X) (Cover J Y), u ∈ g.source ∧ g u = w ∧
      ContMDiffOn I J ∞ g g.source ∧ ContMDiffOn J I ∞ g.symm g.target ∧
        ∀ z ∈ g.source, proj (g z) = f (proj z) ∧ (g z ∈ regular ↔ z ∈ regular) := by
  obtain ⟨j, e, he, hj⟩ := hf
  obtain ⟨W, hWj, hW, huW⟩ := mem_nhds_iff.1 hj
  let a := (move (base u)).symm
  have hau : a u = lift (proj u) := move_base_symm u
  have hew : e (a u) = lift (proj w) := by rw [hau, he.apply_lift, hw, hj.self_of_nhds]
  refine ⟨(a.trans (e.trans (move (base w)))).restrOpen (proj ⁻¹' W) (hW.preimage continuous_proj),
    ⟨⟨mem_target_base u, ?_, ?_⟩, huW⟩, (congrArg (move (base w)) hew).trans (move_base w),
    (((contMDiffOn_move (base w)).comp' he.contMDiffOn).comp'
      (contMDiffOn_move_symm (base u))).mono inter_subset_left,
    ((contMDiffOn_move (base u)).comp' (he.contMDiffOn_symm.comp'
      (contMDiffOn_move_symm (base w)))).mono inter_subset_left, ?_⟩
  · exact (hau ▸ he.lift_mem_source : a u ∈ e.source)
  · exact (hew ▸ lift_mem_source w : e (a u) ∈ (move (base w)).source)
  · rintro z ⟨⟨hz, hz1, hz2⟩, hzW⟩
    have h1 := move_symm (base u) hz
    exact ⟨(proj_move (base w) hz2).trans ((he.proj_apply hz1).trans
      ((congrArg j h1.1).trans (hWj hzW).symm)), (move_mem_regular_iff (base w) hz2).trans
        ((he.mem_regular_iff hz1).trans h1.2)⟩

/-- **Lifts from local diffeomorphisms at any point**: a local diffeomorphism of the manifolds over
a partial homeomorphism gives a lift. -/
theorem exists_isLift_proj {j : OpenPartialHomeomorph X Y} {u : Cover I X}
    {g : Cover I X → Cover J Y} (hu : proj u ∈ j.source)
    (hg : _root_.IsLocalDiffeomorphAt I J ∞ g u)
    (h : ∀ᶠ z in 𝓝 u, proj (g z) = j (proj z) ∧ (g z ∈ regular ↔ z ∈ regular)) :
    ∃ e, IsLift (I := J) (I' := I) j (proj u) e := by
  set m := move (base u)
  have hm : lift (proj u) ∈ m.source := lift_mem_source u
  have hmu : m (lift (proj u)) = u := move_base u
  have h1 : _root_.IsLocalDiffeomorphAt I I ∞ m (lift (proj u)) :=
    ⟨⟨m.toPartialEquiv, m.open_source, m.open_target, contMDiffOn_move _, contMDiffOn_move_symm _⟩,
      hm, fun _ _ => rfl⟩
  refine exists_isLift hu (h1.comp J (Cover J Y) (hmu.symm ▸ hg)) ?_
  filter_upwards [(m.continuousAt hm).eventually (hmu.symm ▸ h), m.open_source.mem_nhds hm] with
    y h2 hy
  exact ⟨h2.1.trans (congrArg j (proj_move _ hy)), h2.2.trans (move_mem_regular_iff _ hy)⟩

end FurtherProofs.Orbifold.OrbifoldSpace
