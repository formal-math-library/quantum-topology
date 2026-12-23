/-
The twists of the Y-graphs into which fission splits one clasper.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.PieceClasper

/-!
# The twists of the pieces of a cut clasper

The pieces of a clasper over star charts without twists, read over star charts again, are twisted
exactly at the new edges whose node is at their second end.

## Main results

* `FurtherTheorems.LMOFunctor.edgeTwist_splitPiece`
-/

open Set Function Clasper Canon.Clasper FiniteTypeFoundations.Cutting Clasper.ModelBridge
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.LMOFunctor

/-- The two ways to join a band differ on the joint. -/
theorem eq_of_joinMap_eq {s s' : Bool} (h : ∀ p ∈ joint, joinMap s p = joinMap s' p) : s = s' := by
  have := congrArg (fun q => q 1) (h !₂[5, 1, 0] ⟨by norm_num, by norm_num, by simp⟩)
  cases s <;> cases s' <;> simp [joinMap] at this ⊢ <;> norm_num at this

/-- On a joint the map of a constituent is the arm. -/
theorem kindMap_turn (k : Constituent) (j : Fin k.numEnds) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ joint) : kindMap k (k.turn j p) = slotRot (endSlotOf k j) (armPoint p) := by
  obtain ⟨⟨h4, h6⟩, ⟨-, h1⟩, -, h2⟩ := hp
  cases k
  · show nodeMap (nodeTurn _ p) = _
    rw [nodeMap_nodeTurn, nodeMap_arm (by linarith) (by linarith) (by linarith)]
    rfl
  all_goals
    have hj : endSlotOf _ j = 0 := Fin.ext (Nat.lt_one_iff.1 j.isLt)
    rw [hj, slotRot_zero]
    show endMap (nodeTurn (endSlotOf _ j) p) = _
    rw [hj, show nodeTurn 0 p = p by ext i; simp [nodeTurn], endMap_arm (by linarith)]
    rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The reversal at a joint is the one way in which the two charts agree. -/
theorem reversalAt_eq {P : Canon.GraphClasper o.toOther} {x : Σ v, Fin (P.kind v).numEnds}
    {s : Bool} (h : ∀ p ∈ joint, P.constituentChart x.1 ((P.kind x.1).turn x.2 p) =
      P.edgeChart (P.endEquiv x).1 (edgeTurn (P.endEquiv x).2 (joinMap s p))) :
    StarModel.reversalAt P x = s :=
  eq_of_joinMap_eq fun p hp => injective_edgeTurn _ ((isOpenEmbedding_of_isPositiveEmbeddingOn
    (P.edgeChart_isPositiveEmbeddingOn _)).injective
      ((StarModel.joined_reversalAt P x hp).symm.trans (h p hp)))

variable {γ : Set M} {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
  {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- A clasper over star charts without twists is reversed at the first ends of its edges. -/
theorem reversalAt_toOtherClasper
    (h : IsAtlas o γ leaf diskLeaf node edge ends (fun _ => false) χ) (v : Fin (nl + (nd + nn)))
    (j : Fin (kindOf (constituentEquiv nl nd nn v)).numEnds) :
    StarModel.reversalAt (h.toOtherClasper forthModel) ⟨v, j⟩ =
      !(ends (endPlace (constituentEquiv nl nd nn v) j)).2 := by
  refine reversalAt_eq fun p hp => ?_
  have h4 : joint ⊆ Constituent.leaf.region := fun p hp =>
    ⟨⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩,
      show (1 / 4 : ℝ) ≤ _ by nlinarith [sq_nonneg (p 1), hp.1.1]⟩
  have e1 := h.image_toOtherClasper_constituent forthModel v (singleton_subset_iff.2
    (turn_image_subset_region j h4 (mem_image_of_mem _ hp)))
  generalize hi : endPlace (constituentEquiv nl nd nn v) j = i
  have hr : edgeTurn (ends i).2 (joinMap (!(ends i).2) p) ∈ edgeRegion :=
    edgeTurn_image_subset_edgeRegion _ (fun p hp => (h4 hp).1)
      (mem_image_of_mem _ (mapsTo_joinMap _ hp))
  have e2 := h.image_toOtherClasper_edge forthModel (ends i).1 (singleton_subset_iff.2 hr)
  simp only [image_singleton, singleton_eq_singleton_iff] at e1 e2
  subst hi
  refine e1.trans (Eq.trans ?_ e2.symm)
  rw [← h.chart_endFlip _ (forthModel.mapsTo_edge _ (forthModel.edgeRegion_subset hr)),
    endConstituent_endPlace, endSlot_endPlace]
  refine congrArg _ ((kindMap_turn _ j hp).trans (congrArg _ ?_))
  cases hi : (ends (endPlace (constituentEquiv nl nd nn v) j)).2
  · exact (edgeMap_join_false false hp).symm
  · exact ((congrArg (stdFlip false) (edgeMap_join_true false hp)).trans
      (stdFlip_stdFlip _ _)).symm

variable {Q : Canon.GraphClasper o.toOther} {v : Fin Q.numConstituents}
  {K : Bool → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {k : Fin 3 → Constituent}

/-- A piece keeps the reversals at the node. -/
theorem reversalAt_splitPiece_node (hK : IsEdgeCut K) (hv : Q.kind v = .node)
    (hk : Q.IsPieceKind hv k) (j : Fin 3) :
    StarModel.reversalAt (Q.splitPiece hK hv k hk) ⟨(0 : Fin 4), j⟩ =
      StarModel.reversalAt Q ⟨v, Fin.cast (by rw [hv]; rfl) j⟩ := by
  refine reversalAt_eq fun p hp => ?_
  have h := StarModel.joined_reversalAt Q ⟨v, Fin.cast (by rw [hv]; rfl) j⟩ hp
  rw [show (Q.kind v).turn (Fin.cast _ j) p = nodeTurn j p from rfl] at h
  refine Eq.trans h ?_
  show _ = Q.pieceEdge K (Q.nodeEnd hv (pieceEnds k _ _ ⟨0, j⟩).1)
    (edgeTurn (pieceEnds k _ _ ⟨0, j⟩).2 _)
  rw [boxEnds_node]
  by_cases hc : Q.IsCutEnd (Q.nodeEnd hv j)
  · simp only [Canon.GraphClasper.pieceEdge, hc, if_true, comp_apply]
    exact congrArg _ (hK.fix_joint _ (mem_image_of_mem _ (mapsTo_joinMap _ hp))).symm
  · simp only [Canon.GraphClasper.pieceEdge, hc, if_false]
    rfl

/-- The new leaf of a cut edge is not reversed, and an old one keeps its reversal. -/
theorem reversalAt_splitPiece_leaf (hK : IsEdgeCut K) (hv : Q.kind v = .node)
    (hk : Q.IsPieceKind hv k) (j : Fin 3)
    (a : Fin (Canon.ClasperModels.starKind k j.succ).numEnds)
    [Decidable (Q.IsCutEnd (Q.nodeEnd hv j))] :
    StarModel.reversalAt (Q.splitPiece hK hv k hk) ⟨j.succ, a⟩ =
      if Q.IsCutEnd (Q.nodeEnd hv j) then false
        else StarModel.reversalAt Q (Q.attach (Q.farEnd (Q.nodeEnd hv j))) := by
  refine reversalAt_eq fun p hp => ?_
  show Q.pieceLeaf K (Q.nodeEnd hv j)
      (Constituent.turn (Canon.ClasperModels.starKind k j.succ) a p) =
    Q.pieceEdge K (Q.nodeEnd hv (pieceEnds k _ _ ⟨j.succ, a⟩).1)
      (edgeTurn (pieceEnds k _ _ ⟨j.succ, a⟩).2 _)
  rw [boxEnds_leaf, turn_of_ne_node (k := Canon.ClasperModels.starKind k j.succ) (hk j).1.1]
  by_cases hc : Q.IsCutEnd (Q.nodeEnd hv j)
  · simp only [Canon.GraphClasper.pieceEdge, Canon.GraphClasper.pieceLeaf, hc, if_true, comp_apply]
    rfl
  · have h := StarModel.joined_reversalAt Q (Q.attach (Q.farEnd (Q.nodeEnd hv j))) hp
    rw [show Q.endEquiv (Q.attach _) = _ from Q.endEquiv.apply_symm_apply _,
      turn_of_ne_node ((hk j).1.2 hc ▸ (hk j).1.1)] at h
    simp only [Canon.GraphClasper.pieceEdge, Canon.GraphClasper.pieceLeaf, hc, if_false]
    exact h

/-- If the edges of a clasper are reversed at their first ends alone, then an edge of a piece is
twisted if and only if it is a new one and its node is at its second end. -/
theorem edgeTwist_splitPiece_of_reversalAt
    (hQ : ∀ x, StarModel.reversalAt Q x = !(Q.endEquiv x).2) (hK : IsEdgeCut K)
    (hv : Q.kind v = .node) (hk : Q.IsPieceKind hv k) (j : Fin 3) :
    backModel.edgeTwist (Q.splitPiece hK hv k hk) j = true ↔
      Q.IsCutEnd (Q.nodeEnd hv j) ∧ (Q.nodeEnd hv j).2 = true := by
  classical
  set i := Q.nodeEnd hv j
  let P := Q.splitPiece hK hv k hk
  have h1 : (StarModel.edgeData P j i.2).2 = !i.2 := by
    have e := congrArg Prod.snd (StarModel.edgeData_endEquiv P ⟨(0 : Fin 4), j⟩)
    rw [show P.endEquiv ⟨(0 : Fin 4), j⟩ = (j, i.2) from boxEnds_node _ _ _ j] at e
    exact e.trans ((reversalAt_splitPiece_node hK hv hk j).trans (hQ _))
  have h2 : (StarModel.edgeData P j (!i.2)).2 = if Q.IsCutEnd i then false else i.2 := by
    let a : Fin (Canon.ClasperModels.starKind k j.succ).numEnds :=
      ⟨0, (numEnds_of_ne_node (hk j).1.1).symm ▸ Nat.one_pos⟩
    have e := congrArg Prod.snd (StarModel.edgeData_endEquiv P ⟨j.succ, a⟩)
    rw [show P.endEquiv ⟨j.succ, a⟩ = (j, !i.2) from boxEnds_leaf _ _ _ j _] at e
    refine e.trans ((reversalAt_splitPiece_leaf hK hv hk j a).trans ?_)
    rw [hQ, show Q.endEquiv (Q.attach _) = _ from Q.endEquiv.apply_symm_apply _]
    exact if_congr Iff.rfl rfl (Bool.not_not _)
  show ((StarModel.edgeData P j false).2 == (StarModel.edgeData P j true).2) = true ↔ _
  by_cases hc : Q.IsCutEnd i <;> cases hi : i.2 <;> simp_all

/-- **The twists of the pieces**: for a clasper over star charts without twists, an edge of a piece
is twisted if and only if it is a new one and its node is at its second end. -/
theorem edgeTwist_splitPiece
    (h : IsAtlas o γ leaf diskLeaf node edge ends (fun _ => false) χ) (hK : IsEdgeCut K)
    (ha : (h.toOtherClasper forthModel).IsAllowable)
    (v : {v // (h.toOtherClasper forthModel).kind v = .node}) (j : Fin 3) :
    backModel.edgeTwist
        ((h.toOtherClasper forthModel).splitPiece hK v.2 _ (isPieceKind_of_isAllowable ha v.2)) j =
          true ↔
      (h.toOtherClasper forthModel).IsCutEnd ((h.toOtherClasper forthModel).nodeEnd v.2 j) ∧
        ((h.toOtherClasper forthModel).nodeEnd v.2 j).2 = true :=
  edgeTwist_splitPiece_of_reversalAt (fun x => reversalAt_toOtherClasper h x.1 x.2) hK v.2 _ j

end FurtherTheorems.LMOFunctor

end
