/-
The split of a connected clasper into Y-graphs, for all cobordisms around it at once.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.Fission
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.PieceClasper

/-!
# Fission in a smooth piece

A connected clasper with `n` nodes in a smooth oriented 3-manifold splits into `n` disjoint
Y-graphs there.  In every cobordism with this manifold as an interior piece the surgery along all
of them gives what the surgery along the clasper gives, and the surgery along fewer changes
nothing.

Route: the split of a clasper at its edges, as in `Cobordism.IsYkSurgery.exists_fission`, before a
cobordism is chosen.

## Main definitions and results

* `FurtherTheory.SurgeryBracket.IsFission`, `exists_isFission_pieceClasper`, `exists_fission`
-/

open Set Filter Topology Clasper FiniteTypeFoundations
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.SurgeryBracket

/-- The Y-graphs `S`, with the disjoint solid tori `θ`, **split** the solid tori `κ` in the smooth
piece `W`: in every cobordism around the piece the surgery along all of them gives what the surgery
along `κ` gives, and the surgery along fewer changes nothing. -/
structure IsFission {W : Manifold.OrientedManifold.{0} (𝓡 3)} {ι : Type}
    (κ : ι → ℝ × ℂ → W.carrier) {n : ℕ}
    (S : Fin n → GraphClasper W.orientation (∅ : Set W.carrier)) (V : Fin n → Set W.carrier)
    (θ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → W.carrier) : Prop where
  isYGraph : ∀ i, (S i).IsYGraph
  isSurgeryTube : ∀ i, (S i).IsSurgeryTube (V i) (θ i)
  disjoint : Pairwise fun i j => Disjoint (V i) (V j)
  all : ∀ {g f : ℕ} {M : Cobordism g f} (j : W.carrier → M.carrier)
    (hj : IsOrientedPiece W.orientation M.orientation j) (N : Cobordism g f),
    M.IsSurgeryAlong ⟨W, j, hj⟩ κ N → M.IsSurgeryAlong ⟨W, j, hj⟩
      (fun x : (Σ i : (Finset.univ : Finset (Fin n)), Fin (S i).numEdges × Bool) => θ x.1 x.2) N
  part : ∀ {g f : ℕ} {M : Cobordism g f} (j : W.carrier → M.carrier)
    (hj : IsOrientedPiece W.orientation M.orientation j) (T : Finset (Fin n)), T ≠ Finset.univ →
    M.IsSurgeryAlong ⟨W, j, hj⟩
      (fun x : (Σ i : T, Fin (S i).numEdges × Bool) => θ x.1 x.2) M

/-- **Fission in a smooth piece**: the pieces of a connected clasper, cut at all edges between nodes
with given maps, split its solid tori. -/
theorem exists_isFission_pieceClasper {W : Manifold.OrientedManifold.{0} (𝓡 3)}
    {G : GraphClasper W.orientation (∅ : Set W.carrier)} (hc : IsConnected G.carrier)
    (ha : G.IsAllowable)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → W.carrier}
    (hχ : IsAtlas W.orientation ∅ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → W.carrier}
    (hκ : ∀ x t w, ‖w‖ ≤ 1 →
      κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    {K : Bool → Space → Space} {τm σm : Bool → Circle × ℂ → Space} {φ : Space → Space}
    {B : Set Space} (hsplit : Cutting.IsEdgeSplit K τm σm φ B)
    (hQ : (hχ.toOtherClasper ModelBridge.forthModel).IsAllowable) {n : ℕ}
    (ν : Fin n ≃ {v // (hχ.toOtherClasper ModelBridge.forthModel).kind v = .node}) :
    ∃ V θ, IsFission κ (fun i => Cutting.pieceClasper hsplit.isEdgeCut hQ (ν i)) V θ := by
  have hto := fun τ hl hτ => Cutting.exists_toOtherClasper_gluing hc ha hχ (τ := τ) hl hτ
  generalize hχ.toOtherClasper ModelBridge.forthModel = Q at hQ ν hto
  obtain ⟨τ, hl, hτ⟩ := Cutting.exists_circleTubes hχ
  replace hto := hto τ hl hτ
  have hagree : ∀ i t w, ‖w‖ ≤ 1 → κ i (t, w) = τ i (Circle.exp t, w) := fun i t w hw => by
    obtain ⟨x, rfl⟩ := ends.surjective i
    rw [hτ x t w hw, hκ x t w hw]
  clear hκ hτ hχ
  have : Nonempty (Fin G.numEdges × Bool) :=
    ⟨ends (.inr (.inr (⟨0, ha.numNodes_pos hc.nonempty⟩, 0)))⟩
  obtain ⟨W', _, _, _, _, o', σ, ψ, hg⟩ := Cutting.exists_open_gluing hl
  obtain ⟨ρ, σ₁, ψ₁, hρ, hg₁, hψ₁⟩ :=
    hto.2.2 (o' := Manifold.Orientation.ofOther o') hg
  obtain ⟨η, hR, hd, ⟨σ₂, ψ₂, hg₂, hψ₂⟩, hself⟩ :=
    Cutting.exists_splitPiece_gluing hsplit hto.1 hQ ν hρ hg₁
  obtain ⟨θ, hS, hV, hmove⟩ := Cutting.exists_starFamily hR hd
    (fun _ => Cutting.starNumbering) fun _ => Cutting.starKind_starNumbering
  refine ⟨_, fun i x => Canon.solidTorusCover (θ i x), fun i => (hS i).1, fun i => (hS i).2, hV,
    fun {g f M} j hj N hN => ?_, fun {g f M} j hj T hT => ?_⟩
  · obtain ⟨σ₃, ψ₃, hg₃, hψ₃⟩ := hmove Finset.univ (hg₂.reindex (Equiv.sigmaCongrLeft
      (β := fun _ => Fin 3 × Bool) (Equiv.subtypeUnivEquiv fun i => Finset.mem_univ i)))
    exact Cobordism.IsSurgeryAlong.of_eventuallyEq hg hg₃ (hψ₃.trans (hψ₂.trans hψ₁)) hagree
      (fun _ _ _ _ => rfl) hN
  · obtain ⟨σ₃, χ, hχ, hid⟩ := hself T hT
    obtain ⟨σ₄, χ', hχ', hid'⟩ := hmove T hχ
    exact Cobordism.IsSurgeryAlong.of_eventuallyEq (ι := PEmpty.{1}) (τ := fun i => i.elim)
      (Cutting.isFramedSurgeryGluing_id _ fun i => i.elim) hχ' (hid'.trans hid)
      (κ := fun i => i.elim) (fun i => i.elim) (fun _ _ _ _ => rfl)
      (isSurgeryRelBoundary_self_of_isEmpty _ _)

/-- The Y-graphs of a connected clasper in a smooth piece, and the surgeries along them in every
cobordism around the piece. -/
theorem exists_fission {W : Manifold.OrientedManifold.{0} (𝓡 3)}
    {G : GraphClasper W.orientation (∅ : Set W.carrier)} (hc : IsConnected G.carrier)
    (ha : G.IsAllowable) {n : ℕ} (hn : G.numNodes = n) {U : Set W.carrier}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → W.carrier} (hκ : G.IsSurgeryTube U κ) :
    ∃ (S : Fin n → GraphClasper W.orientation (∅ : Set W.carrier)) (V : Fin n → Set W.carrier)
      (θ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → W.carrier), IsFission κ S V θ := by
  obtain ⟨ends, twist, χ, hχ, -, hκ⟩ := hκ
  obtain ⟨τ, hl, hτ⟩ := Cutting.exists_circleTubes hχ
  obtain ⟨K, τm, σm, φ, B, hsplit⟩ := Cutting.exists_isEdgeSplit
  exact ⟨_, exists_isFission_pieceClasper hc ha hχ hκ hsplit
    (Cutting.exists_toOtherClasper_gluing hc ha hχ hl hτ).2.1
    ((finCongr (hn.symm.trans (hχ.numNodes_toOtherClasper _).symm)).trans (Finite.equivFin _).symm)⟩

end FurtherTheory.SurgeryBracket

end
