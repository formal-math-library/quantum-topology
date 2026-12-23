/-
The mark next to an outer torus is the one that is seen in the boundary.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.EdgeFields
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.OuterMarks

/-!
# The mark next to an outer torus

The outer vertices of the tree of a part of a closed manifold are the leaves, which belong to tori
of the boundary, and the pieces at the other components of the boundary.  Of the marks beside a
torus at an outer vertex only one is visible in the boundary at this vertex: the one next to the
torus.

## Main results

* `UniversalPairing.IsSideTree.nearFootprint_eq_of_isBeside`: the mark next to an outer torus.
-/

open Function SimpleGraph MulAction

namespace UniversalPairing

variable {G Γ Γ' V U Q W N C : Type} [Group G] [Group Γ] [Group Γ'] [MulAction G V] [MulAction Γ U]
  [MulAction Γ Q] [MulAction Γ N] [MulAction G C] {f : G →* Γ} {E : EdgeMarks V W} {L : Set V}
  {R : SimpleGraph U} {u : V → V → U} {r : V → Q} {κ : U → Q} {S : SimpleGraph N} {o : N}
  {ε : C → N} {τ : C → V}

/-- **The mark next to an outer torus** is the only one beside the torus that is visible at the
component `e` of the boundary.  It is enough to know in one manifold, with the group `Γ'`, that the
mark is beside the torus. -/
theorem IsSideTree.nearFootprint_eq_of_isBeside (h : IsSideTree f E L R u r κ)
    (hS : IsSeamMap f E.tree r S o ε τ)
    (hmir : ∀ e, ∃ (f' : G →* Γ) (ε' : C → N), IsVertexModel S (ε e) f' ε' ∧ ε' e = o ∧
      ∀ x ∈ stabilizer G e, f' x = f x) (hτ : ∀ e, stabilizer G e ≤ stabilizer G (τ e))
    (hout : ∀ a ∈ E.outer, IsCuspVertex G E.tree a)
    (hcomm : ∀ a ∈ (E.inner ∪ E.outer) \ L, ∃ x y : G, x • a = a ∧ y • a = a ∧ ¬ Commute x y)
    (hL : ∀ a ∈ L, ∀ x ∈ stabilizer G a, ∀ y ∈ stabilizer G a, Commute x y)
    (hL₁ : ∀ a ∈ L, ∀ b c, E.tree.Adj a b → E.tree.Adj a c → c = b)
    (hL₂ : ∀ e e', τ e ∈ L → τ e' = τ e → e' = e)
    {d : V × V} (hd : E.tree.Adj d.1 d.2) (ho : d.1 ∈ E.outer) {e : C} (he : τ e = d.1)
    {f' : G →* Γ'} (hf' : Injective f') {m : Mark Γ} {m' : Mark Γ'}
    (hm : m'.footprint f' = m.footprint f) (hm' : m'.IsBeside ((stabilizer G d).map f'))
    (hv : m.IsVisibleIn ((stabilizer G e).map f)) :
    nearFootprint f R u d = m.footprint f := by
  obtain ⟨a, b⟩ := d
  rw [stabilizer_prod] at hm'
  have hb := hm'.of_footprint_eq hf' (by
    rw [← h.isSideMap.stabilizer_eq hd]
    exact h.isTorusTree.isFlat h.mem_or h.not_isKleinVertex_of_adj (h.isSideMap.adj hd)) hm
  by_cases haL : a ∈ L
  · have hbL := h.mem_of_adj hd haL
    obtain ⟨x, y, hx, hy, hxy⟩ := hcomm b hbL
    exact hS.nearFootprint_eq_of_leaf h.isSideMap h.isTorusTree_part h.isTorusTree hd h.mem_or
      (h.not_isKleinVertex hd (.inr ho)) h.not_isKleinVertex_of_adj (hL₁ a haL b · hd)
      (fun e' => ⟨fun h1 => hL₂ _ _ (he ▸ haL) (h1.trans he.symm), fun h1 => h1 ▸ he⟩) hmir
      (h.not_isKleinVertex hd.symm hbL.1) hx hy hxy (hL a haL) (he ▸ hτ e) hb hv
  · obtain ⟨x, y, hx, hy, hxy⟩ := hcomm a ⟨.inr ho, haL⟩
    obtain ⟨f₁, ε₁, h1, h2, h3⟩ := hmir e
    have h4 := hS.isAtVertex_of_isVisibleIn h.isSideMap h.isTorusTree_part h.isTorusTree hd h.mem_or
      (h.not_isKleinVertex hd (.inr ho)) (hout a ho) he (he ▸ hτ e) h1 h2 h3 hx hy hxy hb hv
    exact IsEndFootprint.nearFootprint_eq ⟨h.isVisible hd ⟨.inr ho, haL⟩ h4, m, h4, rfl⟩

end UniversalPairing
