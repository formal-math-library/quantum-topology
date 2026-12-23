/-
Half discs on one boundary circle of a capped surface.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.SimplyConnected

/-!
# Half discs on one boundary circle

The half discs on a boundary circle of a capped surface follow each other.

## Main results

* `StatementNotions.OpenModuli.CappedSurface.sameCycle_of_mem`
-/

open Set Function Topology Manifold OpenClosedTFT
open scoped ContDiff

noncomputable section

namespace StatementNotions.OpenModuli.CappedSurface

variable {ι : Type} [Finite ι] (M : CappedSurface ι)

/-- Half discs on one boundary circle follow each other. -/
theorem sameCycle_of_mem {i k : ι} (h : M.cap i (edgePoint 0) ∈
    connectedComponentIn ((𝓡∂ 2).boundary M.carrier) (M.cap k (edgePoint 0))) :
    M.arcs.succ.SameCycle k i := by
  obtain ⟨C⟩ := M.nonempty_collar
  obtain ⟨A, h₁, h₂, h₃, -⟩ := M.exists_arcs_of_collar C
  obtain rfl := eq_arcs h₁ h₂
  rw [h₃, C.arcs.circleArcs.sameCycle_succ_iff]
  by_contra hki
  have hmk : ∀ i, ConnectedComponents.mk (C.arcs.arc i 0) = C.arcs.comp i := fun i => by
    rw [C.arcs.arc_eq i (by norm_num)]
    exact C.base.mk_param _ _
  have hf : ∀ i, C.collar (halfLineMk 0, C.arcs.arc i 0) = M.cap i (edgePoint 0) := fun i => by
    rw [C.collar_arc, neg_zero]
  have hc : Continuous fun x => C.collar (halfLineMk 0, x) :=
    C.isLocalDiffeomorph_collar.contMDiff.continuous.comp (Continuous.prodMk_right _)
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) C.base.carrier
  let V : Set C.base.carrier := ConnectedComponents.mk ⁻¹' {C.arcs.comp k}
  have hV : IsClopen V := (isClopen_discrete _).preimage ConnectedComponents.continuous_coe
  have hb : (𝓡∂ 2).boundary M.carrier ⊆
      (fun x => C.collar (halfLineMk 0, x)) '' V ∪ (fun x => C.collar (halfLineMk 0, x)) '' Vᶜ := by
    rw [← image_union, union_compl_self, image_univ, C.boundary_eq]
    rintro _ ⟨⟨t, x⟩, ht, rfl⟩
    exact ⟨x, congrArg C.collar (Prod.ext (halfLine_ext
      ((halfLineCoord_mk_of_nonneg le_rfl).trans (Eq.symm ht))) rfl)⟩
  obtain ⟨_, -, ⟨x, hx, rfl⟩, y, hy, hyx⟩ := isPreconnected_closed_iff.1
    isPreconnected_connectedComponentIn _ _ (hV.isClosed.isCompact.image hc).isClosed
      (hV.compl.isClosed.isCompact.image hc).isClosed ((connectedComponentIn_subset _ _).trans hb)
      ⟨_, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩), _, hmk k, hf k⟩
      ⟨_, h, _, fun hi => hki ((hmk i).symm.trans hi).symm, hf i⟩
  obtain rfl : y = x := (Prod.ext_iff.1 (C.injective_collar hyx)).2
  exact hy hx

end StatementNotions.OpenModuli.CappedSurface
