import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Unsplit
import Canon.Published3.BassSerre.AbelianTree

/-!
# Abelian trees

The proofs about the universal pairing of three-manifolds ask that two elements of a group which fix
one edge of a tree commute.  This says that the stabilisers of the edges are abelian.
-/

namespace Published3.Links.AbelianTree

/-- **The abelian trees agree.**  An action on a tree has commutative stabilisers of edges in the
sense of the proofs exactly when the tree is an official abelian tree of the group. -/
theorem isCommutativeTree_iff {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V} :
    UniversalPairing.IsCommutativeTree G T ↔ BassSerre.IsAbelianTree G T := by
  constructor
  · exact fun h => ⟨h.isTree, h.adj_smul, fun v w hvw => ⟨⟨fun x y =>
      Subtype.ext (h.commute hvw x y x.2.1 x.2.2 y.2.1 y.2.2)⟩⟩⟩
  · exact fun h => ⟨h.1, h.2.1, fun v w hvw g k hg hg' hk hk' =>
      have := h.2.2 v w hvw
      congrArg Subtype.val (mul_comm' (⟨g, hg, hg'⟩ : ↥(MulAction.stabilizer G v ⊓
        MulAction.stabilizer G w)) ⟨k, hk, hk'⟩)⟩

end Published3.Links.AbelianTree
