/-
A spine handlebody of a connected surface is connected.
-/
import Canon.DGGPR.SpineHandlebody
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.RibbonGraph.SupportComplement

/-!
# Spine handlebodies of connected surfaces

The complement of the spine is the product of the connected surface without the marked points
with an interval, and it is dense, as a drawing has no interior.

## Main results

* `SkeinStructure.GraphBasis.dense_compl_graph_support`: a graph has no interior.
* `SkeinStructure.GraphBasis.IsSpine.connectedSpace`.
-/

open Set Function Manifold Topology Filter CategoryTheory MonoidalCategory BordismB DGGPR
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C}

/-- A graph in a filling has no interior. -/
theorem dense_compl_graph_support (M : DecoratedCobordism DecoratedSurface.empty S) :
    Dense M.graph.supportᶜ := by
  set W := M.toBordismB
  set F := W.outEnd '' (MarkedPoint.pt '' S.marks)
  have hFfin : F.Finite := (S.finite_marks.image _).image _
  have hin : W.inEnd '' (MarkedPoint.pt ''
      (DecoratedSurface.empty : DecoratedSurface C).marks) = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x hx => by
      obtain ⟨p, -, -⟩ := hx
      exact isEmptyElim p
  rw [dense_iff_inter_open]
  intro O hO hne
  -- `O` contains a point away from the marked ends
  obtain ⟨x, hxO, hxF⟩ : ∃ x ∈ O, x ∉ F := by
    obtain ⟨x, hx⟩ := hne
    by_cases hxF : x ∈ F
    · obtain ⟨_, ⟨p, -, rfl⟩, rfl⟩ := hxF
      have hc : ContinuousAt (fun t : ℝ => W.outCollar (Manifold.halfLineMk t, p.pt)) 0 :=
        (W.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
          (Manifold.continuous_halfLineMk.prodMk continuous_const)).continuousAt
      obtain ⟨t, htO, ht⟩ := ((hc.eventually (hO.mem_nhds hx)).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin |>.exists
      refine ⟨_, htO, ?_⟩
      rintro ⟨q, -, hq⟩
      have h := congrArg Prod.fst (W.injective_outCollar hq)
      have h' := congrArg (fun z : EuclideanHalfSpace 1 => z.1 0) h
      simp [Manifold.halfLineMk] at h'
      exact absurd h' (not_le.2 ht)
    · exact ⟨x, hx, hxF⟩
  by_contra hcon
  rw [Set.not_nonempty_iff_eq_empty] at hcon
  have hsub : ∀ y ∈ O, y ∈ M.graph.support := fun y hy => by
    by_contra h
    exact (eq_empty_iff_forall_notMem.1 hcon y) ⟨hy, h⟩
  have hmem : ∀ y ∈ O, y ∉ F →
      ∃ h, ∃ q ∈ M.graph.diagram.support ∩ RibbonGraphB.openCube, M.graph.chart h q = y := by
    intro y hy hyF
    rcases hsub y hy with (h | h) | h
    · obtain ⟨hn, q, hq, e⟩ := mem_iUnion.1 h
      exact ⟨hn, q, hq, e⟩
    · exact absurd h (by rw [hin]; exact fun h' => h')
    · exact absurd h hyF
  obtain ⟨hn, q₀, hq₀, hx⟩ := hmem x hxO hxF
  have hq₀n : q₀ ∈ M.graph.nhd := M.graph.support_subset_nhd hq₀
  have hP : IsOpen (M.graph.nhd ∩ M.graph.chart hn ⁻¹' (O \ F)) :=
    (M.graph.contMDiffOn_chart hn).continuousOn.isOpen_inter_preimage M.graph.isOpen_nhd
      (hO.sdiff hFfin.isClosed)
  obtain ⟨q, ⟨hqn, hqO, hqF⟩, hqD⟩ := (M.graph.diagram.dense_compl_support).inter_open_nonempty
    _ hP ⟨q₀, hq₀n, by rw [mem_preimage, hx]; exact ⟨hxO, hxF⟩⟩
  obtain ⟨hn', q', hq', e⟩ := hmem _ hqO hqF
  exact hqD ((M.graph.injOn_chart hn (M.graph.support_subset_nhd hq') hqn e) ▸ hq'.1)

/-- **A spine handlebody of a connected surface is connected.** -/
theorem IsSpine.connectedSpace [ConnectedSpace S.surface.carrier]
    {M : DecoratedCobordism DecoratedSurface.empty S} (hM : M.graph.IsSpine) :
    ConnectedSpace M.toBordismB.carrier := by
  obtain ⟨h, -⟩ := hM.2
  have hP : IsPreconnected (univ \ (MarkedPoint.pt '' S.marks) : Set S.surface.carrier) :=
    isPreconnected_diff_finite (I := 𝓡 2) (E := EuclideanSpace ℝ (Fin 2))
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) isOpen_univ
      isPreconnected_univ
      (fun _ _ => BoundarylessManifold.isInteriorPoint) (S.finite_marks.image _)
  have : PreconnectedSpace {p : S.surface.carrier // p ∉ MarkedPoint.pt '' S.marks} :=
    isPreconnected_iff_preconnectedSpace.1 (by rwa [← compl_eq_univ_sdiff] at hP)
  have : PreconnectedSpace (Ico (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ico
  have hX : IsPreconnected M.graph.supportᶜ := by
    have h' := (isPreconnected_univ.image _ h.symm.continuous.continuousOn).image _
      continuous_subtype_val.continuousOn
    rwa [image_univ, h.symm.surjective.range_eq, image_univ, Subtype.range_coe_subtype] at h'
  have hu : IsPreconnected (univ : Set M.toBordismB.carrier) := by
    rw [← (dense_compl_graph_support M).closure_eq]
    exact hX.closure
  exact { isPreconnected_univ := hu
          toNonempty := ⟨M.toBordismB.outEnd (Classical.arbitrary S.surface.carrier)⟩ }

end SkeinStructure.GraphBasis

end
