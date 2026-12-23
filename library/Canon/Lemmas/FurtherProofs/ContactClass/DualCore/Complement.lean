import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold3.HeegaardManifold
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Lemmas.Topology.EquivariantMap

/-!
# Handlebodies without a knot

A handlebody in a 3-manifold is a topological manifold with boundary, and stays one when a knot is
taken out of it.  A knot does not disconnect the handlebody, as its punctured tube is connected.
So the complement of the knot in the handlebody has the properties under which its coverings are
classified by its fundamental group.

## Main results

* `good_complement`: a handlebody without a knot in it is paracompact, path connected, locally path
  connected and semilocally simply connected.
-/

open scoped Manifold
open Set Metric Topology TopManifold

namespace FurtherProofs.ContactClass.DualCore

/-- A closed set does not disconnect a connected set, if it has a neighbourhood in it that it does
not disconnect. -/
theorem isPreconnected_diff {X : Type*} [TopologicalSpace X] {U O Z : Set X}
    (hU : IsPreconnected U) (hZ : IsClosed Z) (hO : IsOpen O) (hZO : Z ⊆ O) (hOU : O ⊆ U)
    (hc : IsPreconnected (O \ Z)) : IsPreconnected (U \ Z) := by
  have key (P Q : Set X) (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : U \ Z ⊆ P ∪ Q) (hOP : O \ Z ⊆ P) :
      ((U \ Z) ∩ P).Nonempty → ((U \ Z) ∩ Q).Nonempty → ((U \ Z) ∩ (P ∩ Q)).Nonempty := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩
    obtain ⟨x, hx, hxP | hxO, hxQ⟩ := hU ((P \ Z) ∪ O) (Q \ Z) ((hP.sdiff hZ).union hO)
      (hQ.sdiff hZ) (fun x hx => by
        by_cases hxZ : x ∈ Z
        · exact .inl (.inr (hZO hxZ))
        · exact (hPQ ⟨hx, hxZ⟩).imp (fun h => .inl ⟨h, hxZ⟩) fun h => ⟨h, hxZ⟩)
      ⟨p, hp.1.1, .inl ⟨hp.2, hp.1.2⟩⟩ ⟨q, hq.1.1, hq.2, hq.1.2⟩
    · exact ⟨x, ⟨hx, hxP.2⟩, hxP.1, hxQ.1⟩
    · exact ⟨x, ⟨hx, hxQ.2⟩, hOP ⟨hxO, hxQ.2⟩, hxQ.1⟩
  intro P Q hP hQ hPQ hp hq
  have hOPQ : O \ Z ⊆ P ∪ Q := (sdiff_subset_sdiff_left hOU).trans hPQ
  by_cases hOP : O \ Z ⊆ P
  · exact key P Q hP hQ hPQ hOP hp hq
  by_cases hOQ : O \ Z ⊆ Q
  · rw [inter_comm P]
    exact key Q P hQ hP (union_comm P Q ▸ hPQ) hOQ hq hp
  obtain ⟨p, hpO, hpP⟩ := not_subset.1 hOP
  obtain ⟨q, hqO, hqQ⟩ := not_subset.1 hOQ
  exact (hc P Q hP hQ hOPQ ⟨q, hqO, (hOPQ hqO).resolve_right hqQ⟩
    ⟨p, hpO, (hOPQ hpO).resolve_left hpP⟩).mono (inter_subset_inter_left _
      (sdiff_subset_sdiff_left hOU))

variable {M : Type*} [TopologicalSpace M] [T2Space M] {n : ℕ} {U : Set M}
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)

/-- A handlebody without a knot in it is paracompact, path connected, locally path connected and
semilocally simply connected. -/
theorem good_complement (e : U ≃ₜ Manifold3.handlebody n) (hT : T.closedTube ⊆ U) :
    ParacompactSpace ↥(U \ range (K 0)) ∧ PathConnectedSpace ↥(U \ range (K 0)) ∧
      LocallyPathConnectedSpace ↥(U \ range (K 0)) ∧
      SemilocallySimplyConnected ↥(U \ range (K 0)) := by
  have hK : IsClosed (range (K 0)) := (K.isCompact_range_component 0).isClosed
  have : SecondCountableTopology U := e.isEmbedding.secondCountableTopology
  have hU : IsTopologicalManifold 3 U := isTopologicalManifold_of_forall_exists_chart
    (Manifold3.exists_halfSpaceChart_of_homeomorph_handlebody e)
  have h : IsTopologicalManifold 3 ↥(U \ range (K 0)) := hU.of_isOpenEmbedding
    ⟨.inclusion sdiff_subset, by
      rw [range_inclusion]
      convert hK.isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ U))) using 1
      ext x
      simp⟩
  let f (p : ℝ × ℝ × ℝ) : M := T 0 (p.1, p.2.1 * Complex.exp (p.2.2 * Complex.I))
  have hf : Continuous f := (T.continuous 0).comp (by fun_prop)
  have hO : T.openTube \ range (K 0) = f '' univ ×ˢ Ioo 0 1 ×ˢ univ := by
    ext x
    constructor
    · rintro ⟨hx, hxK⟩
      obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
      obtain rfl := Subsingleton.elim i 0
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact hxK ⟨t, (T.core 0 t).symm⟩
      exact ⟨(t, ‖w‖, w.arg), ⟨trivial, ⟨norm_pos_iff.2 hw0, by simpa using hw⟩, trivial⟩,
        by simp [f]⟩
    · rintro ⟨⟨t, r, s⟩, ⟨-, hr, -⟩, rfl⟩
      refine ⟨T.apply_mem_openTube_iff.2 (by simpa [abs_of_pos hr.1] using hr.2), ?_⟩
      rintro ⟨u, hu⟩
      rw [← T.core] at hu
      simpa [hr.1.ne'] using T.disc_eq_of_apply_eq hu
  have hOc : IsConnected (T.openTube \ range (K 0)) := hO ▸ (isConnected_univ.prod
    ((isConnected_Ioo one_pos).prod isConnected_univ)).image f hf.continuousOn
  have hOU : T.openTube ⊆ U :=
    (iUnion_mono fun i => image_mono (prod_mono_right ball_subset_closedBall)).trans hT
  have hc : IsConnected (U \ range (K 0)) := by
    refine ⟨hOc.nonempty.mono (sdiff_subset_sdiff_left hOU), isPreconnected_diff ?_ hK
      T.isOpen_openTube ?_ hOU hOc.isPreconnected⟩
    · have := isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_handlebody n)
      exact isPreconnected_iff_preconnectedSpace.2
        (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous)
    · rintro _ ⟨t, rfl⟩
      rw [← T.core, T.apply_mem_openTube_iff]
      simp
  have := isConnected_iff_connectedSpace.1 hc
  exact ⟨h.paracompactSpace, h.pathConnectedSpace, h.locallyPathConnectedSpace,
    h.semilocallySimplyConnected⟩

end FurtherProofs.ContactClass.DualCore
