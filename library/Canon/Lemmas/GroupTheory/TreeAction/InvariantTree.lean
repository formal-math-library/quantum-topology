/-
The tree of a subgroup on a part of a tree that it keeps.
-/
import Canon.Lemmas.GroupTheory.TreeAction.Extend
import Canon.Lemmas.GroupTheory.TreeAction.OneRelator

/-!
# The tree of a subgroup on a part of a tree

A group acts freely on the edges of a tree with one orbit of edges.  A subgroup keeps a connected
part of the tree in which no other element matches two edges, with locally indicable stabilisers,
and one of its elements moves each vertex there.  The subgroup then has a tree with free edges and
one orbit of edges, and what the normal closure of that element meets in it is the normal closure
in the subgroup.

## Main results

* `TreeAction.exists_tree_of_invariant`

This file contains lemmas and auxiliary definitions only.
-/

open MulAction SimpleGraph TreeSpelling

universe u

namespace TreeAction

/-- **The tree of the subgroup.** -/
theorem exists_tree_of_invariant {P : Type u} [Group P] {V : Type u} [MulAction P V]
    {T : SimpleGraph V} (hT : IsFreeOnEdges P T) (G : Subgroup P) (r : G) {W : Set V}
    (hWc : (T.induce W).Preconnected) (hGW : ∀ γ ∈ G, ∀ v ∈ W, γ • v ∈ W)
    {a b : V} (hab : T.Adj a b) (ha : a ∈ W) (hb : b ∈ W)
    (hone : ∀ ⦃x y⦄, T.Adj x y → ∃ γ : P, s(γ • a, γ • b) = s(x, y))
    (hW : ∀ ⦃x y⦄, T.Adj x y → x ∈ W → y ∈ W → ∀ γ : P, γ • x ∈ W → γ • y ∈ W → γ ∈ G)
    (hloc : ∀ v ∈ W, IsLocallyIndicable (stabilizer G v))
    (hrfix : ∀ v ∈ W, (r : P) • v ≠ v) :
    ∃ (V₀ : Type u) (_ : MulAction G V₀) (T₀ : SimpleGraph V₀) (a₀ b₀ : V₀),
      IsFreeOnEdges G T₀ ∧ T₀.Adj a₀ b₀ ∧
      (∀ ⦃x y⦄, T₀.Adj x y → ∃ γ : G, s(γ • a₀, γ • b₀) = s(x, y)) ∧
      (∀ v : V₀, IsLocallyIndicable (stabilizer G v)) ∧ (∀ v : V₀, r • v ≠ v) ∧
      (∀ γ : G, (γ : P) ∈ Subgroup.normalClosure {(r : P)} → γ ∈ Subgroup.normalClosure {r}) ∧
      ∀ γ : G, (∃ v ∈ W, (γ : P) • v = v) → ∃ v₀ : V₀, γ • v₀ = v₀ := by
  let act : MulAction G W :=
    { smul := fun γ v => ⟨(γ : P) • (v : V), hGW _ γ.2 _ v.2⟩
      one_smul := fun v => Subtype.ext (one_smul P (v : V))
      mul_smul := fun γ δ v => Subtype.ext (mul_smul (γ : P) (δ : P) (v : V)) }
  have hTW : IsFreeOnEdges G (T.induce W) :=
    ⟨⟨{ preconnected := hWc, nonempty := ⟨⟨a, ha⟩⟩ }, hT.isTree.isAcyclic.induce W⟩,
      fun γ x y h => hT.adj (γ : P) h,
      fun γ x y h hγ => Subtype.ext <| hT.eq_one (g := (γ : P)) (show T.Adj (x : V) y from h)
        (congrArg (Sym2.map (Subtype.val : W → V)) hγ)⟩
  have hlocW : ∀ v : W, IsLocallyIndicable (stabilizer G v) := fun v => by
    rw [show stabilizer G v = stabilizer G (v : V) from Subgroup.ext fun γ => by
      rw [mem_stabilizer_iff, mem_stabilizer_iff, Subtype.ext_iff]
      rfl]
    exact hloc v v.2
  have hr : ∀ v : W, r • v ≠ v := fun v h => hrfix v v.2 (congrArg Subtype.val h)
  refine ⟨W, act, T.induce W, ⟨a, ha⟩, ⟨b, hb⟩, hTW, hab, fun x y h => ?_, hlocW, hr,
    fun γ hγ => ?_, fun γ ⟨v, hv, h⟩ => ⟨⟨v, hv⟩, Subtype.ext h⟩⟩
  · obtain ⟨δ, hδ⟩ := hone h
    have hδW : δ • a ∈ W ∧ δ • b ∈ W := by
      rcases Sym2.eq_iff.1 hδ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [⟨h1 ▸ x.2, h2 ▸ y.2⟩, ⟨h1 ▸ y.2, h2 ▸ x.2⟩]
    exact ⟨⟨δ, hW hab ha hb δ hδW.1 hδW.2⟩, Sym2.map.injective Subtype.val_injective hδ⟩
  · refine normalClosure_inf_le G W hT.isTree hT.adj hGW ⟨a, ha⟩ hWc (fun x y hxy => ?_) hW _
      (fun v hv δ hδv hδN => ?_) (by rwa [Set.image_singleton])
    · obtain ⟨δ, hδ⟩ := hone hxy
      refine ⟨δ⁻¹, ?_⟩
      rcases Sym2.eq_iff.1 hδ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by rw [← h1, inv_smul_smul]; exact ha, by rw [← h2, inv_smul_smul]; exact hb⟩
      · exact ⟨by rw [← h2, inv_smul_smul]; exact hb, by rw [← h1, inv_smul_smul]; exact ha⟩
    · exact Subgroup.mem_bot.1 ((hTW.stabilizer_inf_normalClosure hlocW hr ⟨v, hv⟩).le
        ⟨Subtype.ext hδv, hδN⟩)

end TreeAction
