/-
Fission of null claspers into null Y-graphs.
-/
import Canon.Lemmas.Clasper.PieceComponents
import Canon.Lemmas.FurtherNotions.NullFission.Part
import Canon.Lemmas.FurtherNotions.NullFission.Proofs.Connected

/-!
# Fission of null claspers

A null clasper splits into null Y-graphs, one for each node: the connected claspers of which it is
made split one after the other.

## Main results

* `FurtherNotions.NullFission.exists_isNullFission`
-/

open Set Clasper
open scoped Manifold ContDiff

namespace FurtherNotions.NullFission

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1}

/-- An allowable clasper with null leaves splits into null Y-graphs, one for each node. -/
theorem exists_isNullFission_of_isAllowable [PathConnectedSpace K.complement] {n : ℕ} :
    ∀ {G : GraphClasper o K.carrier}, G.numNodes = n → G.IsAllowable →
      (∀ l (g : C(Circle, K.complement)), (∀ z, (g z : M) ∈ G.leaf l) → loopClass ℤ g = 0) →
      ∀ {U : Set M} {κ : Fin G.numEdges × Bool → ℝ × ℂ → M}, G.IsSurgeryTube U κ →
        ∃ (S : Fin n → GraphClasper o K.carrier) (V : Fin n → Set M)
          (θ : ∀ v, Fin (S v).numEdges × Bool → ℝ × ℂ → M), IsNullFission K U κ S V θ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G hn ha hnull U κ hκ
    rcases n.eq_zero_or_pos with rfl | hpos
    · have : IsEmpty (Fin G.numEdges × Bool) := ⟨fun x => (ha.numNodes_pos
        ((G.edge_nonempty x.1).mono (G.edge_subset_carrier x.1))).ne' hn⟩
      exact ⟨isEmptyElim, isEmptyElim, isEmptyElim, .of_isEmpty⟩
    · obtain ⟨C₁, C₂, U₁, U₂, e, hs, hc, ha₁, ha₂, hl₁, hl₂, hT₁, hT₂, hU, rfl⟩ :=
        exists_connected_part ha (hn ▸ hpos) hκ
      have hn₁ := ha₁.numNodes_pos hc.nonempty
      obtain ⟨S₁, V₁, θ₁, h₁⟩ := exists_isNullFission_of_isConnected
        (isNullClasper_iff_forall_mem_leaf.2 ⟨ha₁, hn₁, fun l g hg =>
          (hl₁ l).elim fun l' h => hnull l' g (h ▸ hg)⟩) hc hT₁
      obtain ⟨S₂, V₂, θ₂, h₂⟩ := ih C₂.numNodes (by omega) rfl ha₂
        (fun l g hg => (hl₂ l).elim fun l' h => hnull l' g (h ▸ hg)) hT₂
      exact ⟨_, _, _, ((h₁.sum h₂ hU fun x q hq => hT₂.apply_mem x q.1
        (mem_closedBall_zero_iff.1 hq.2)).of_equiv e (Sum.rec (fun _ => rfl) fun _ => rfl)).comp
          ((finCongr (hn.symm.trans hs.symm)).trans finSumFinEquiv.symm)⟩

/-- **A null clasper splits into null Y-graphs**, one for each node. -/
theorem exists_isNullFission [PathConnectedSpace K.complement] {G : GraphClasper o K.carrier}
    (hG : G.IsNullClasper K) {U : Set M} {κ : Fin G.numEdges × Bool → ℝ × ℂ → M}
    (hκ : G.IsSurgeryTube U κ) :
    ∃ (S : Fin G.numNodes → GraphClasper o K.carrier) (V : Fin G.numNodes → Set M)
      (θ : ∀ v, Fin (S v).numEdges × Bool → ℝ × ℂ → M), IsNullFission K U κ S V θ :=
  have h := isNullClasper_iff_forall_mem_leaf.1 hG
  exists_isNullFission_of_isAllowable rfl h.1 h.2.2 hκ

end FurtherNotions.NullFission
