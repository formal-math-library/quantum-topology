import Canon.Lemmas.GroupTheory.TreeAction.FreeEdges
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Ends that lie on one side of every edge

A group acts freely on the edges of a tree, and a space on which it acts is labelled equivariantly
by vertices of the tree, with only finitely many labels near each point up to the translates of a
compact set. If the complement of each compact set has a connected part that reaches all of a
family of sets with constant labels, as for the lifts of the ends of an open surface other than
the plane, then all sets of the family carry one label: the labels change sides of a given edge on
a compact set only.

## Main results

* `TreeAction.IsFreeOnEdges.label_eq_of_ends`
-/

open Filter SimpleGraph Topology
open scoped Pointwise

universe u v

namespace TreeAction

variable {G : Type u} [Group G] {V : Type v} [MulAction G V] {T : SimpleGraph V}
  {E ι : Type*} [TopologicalSpace E] [MulAction G E] [ContinuousConstSMul G E]

/-- The family of sets with constant labels has a single label. -/
theorem IsFreeOnEdges.label_eq_of_ends (hT : IsFreeOnEdges G T) (lab : E → V) {D : Set E}
    (hD : IsCompact D) {F : Set V} (hF : F.Finite)
    (hloc : ∀ x, (∀ᶠ y in 𝓝 x, lab y = lab x) ∨
      ∃ g : G, x ∈ g • D ∧ ∀ᶠ y in 𝓝 x, g⁻¹ • lab y ∈ F)
    (L : ι → Set E)
    (hends : ∀ C : Set E, IsCompact C →
      ∃ U : Set E, IsPreconnected U ∧ Disjoint U C ∧ ∀ i, (U ∩ L i).Nonempty)
    (v : ι → V) (hv : ∀ i, ∀ x ∈ L i, lab x = v i) (i j : ι) : v i = v j := by
  classical
  by_contra hne
  obtain ⟨b, hab, hnot⟩ :
      ∃ b, T.Adj (v i) b ∧ ¬ (T.deleteEdges {s(v i, b)}).Reachable (v i) (v j) := by
    obtain ⟨p, hp⟩ := (hT.isTree.connected.preconnected (v i) (v j)).exists_isPath
    obtain ⟨b, h, q, rfl⟩ := Walk.exists_eq_cons_of_ne hne p
    refine ⟨b, h, fun hr => hT.not_reachable_deleteEdges h (hr.trans ?_)⟩
    have hmem : s(v i, b) ∉ q.edges := fun he =>
      (Walk.cons_isPath_iff h q |>.1 hp).2 (q.fst_mem_support_of_mem_edges he)
    exact (q.toDeleteEdges _ fun e he hh =>
      hmem (by rw [← Set.mem_singleton_iff.1 hh]; exact he)).reverse.reachable
  -- the finitely many edges between labels near one point of the compact set
  choose P hP using fun p q => (hT.isTree.connected.preconnected p q).exists_isPath
  let Se : Set (Sym2 V) := ⋃ p ∈ F, ⋃ q ∈ F, {e | e ∈ (P p q).edges}
  have hSe : Se.Finite := hF.biUnion fun p _ => hF.biUnion fun q _ => List.finite_toSet _
  let bad : Set G := (fun g : G => s(g⁻¹ • v i, g⁻¹ • b)) ⁻¹' Se
  have hbad : bad.Finite := hSe.preimage fun g _ h _ hgh =>
    inv_injective (hT.eq_of_sym2_eq hab hgh)
  let side : V → Prop := fun z => (T.deleteEdges {s(v i, b)}).Reachable (v i) z
  -- off the bad translates the side is locally constant
  have hconst : ∀ x, x ∉ ⋃ g ∈ bad, g • D → ∀ᶠ y in 𝓝 x, (side (lab y) ↔ side (lab x)) := by
    intro x hx
    rcases hloc x with h | ⟨g, hxD, h⟩
    · exact h.mono fun y hy => by rw [hy]
    have hg : g ∉ bad := fun hg => hx (Set.mem_biUnion hg hxD)
    refine h.mono fun y hy => ?_
    have hr : (T.deleteEdges {s(v i, b)}).Reachable (lab y) (lab x) := by
      have hsub : ∀ e ∈ (P (g⁻¹ • lab y) (g⁻¹ • lab x)).edges,
          e ∉ ({s(g⁻¹ • v i, g⁻¹ • b)} : Set (Sym2 V)) := fun e he hh => hg (by
        show s(g⁻¹ • v i, g⁻¹ • b) ∈ Se
        rw [← Set.mem_singleton_iff.1 hh]
        exact Set.mem_biUnion hy (Set.mem_biUnion h.self_of_nhds he))
      have h1 := ((P (g⁻¹ • lab y) (g⁻¹ • lab x)).toDeleteEdges _ hsub).reachable.map
        (⟨(g • ·), fun {p q} hpq => deleteEdges_adj.2 ⟨hT.adj g (deleteEdges_adj.1 hpq).1,
          fun hh => (deleteEdges_adj.1 hpq).2 <| Set.mem_singleton_iff.2 <| by
            simpa using smul_sym2_eq (g := g⁻¹) (Set.mem_singleton_iff.1 hh)⟩⟩ :
          T.deleteEdges {s(g⁻¹ • v i, g⁻¹ • b)} →g T.deleteEdges {s(v i, b)})
      simpa using h1
    exact ⟨fun hs => hs.trans hr, fun hs => hs.trans hr.symm⟩
  obtain ⟨U, hU, hUC, hUL⟩ := hends _ (hbad.isCompact_biUnion fun g _ => hD.smul g)
  obtain ⟨x, hxU, hx⟩ := hUL i
  obtain ⟨y, hyU, hy⟩ := hUL j
  have := Subtype.preconnectedSpace hU
  have hlc : IsLocallyConstant fun z : U => side (lab z) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun z =>
      ((continuous_subtype_val.continuousAt (x := z)).eventually
        (hconst z.1 (Set.disjoint_left.1 hUC z.2))).mono fun w hw => propext hw
  have hsame := hlc.apply_eq_of_preconnectedSpace ⟨x, hxU⟩ ⟨y, hyU⟩
  dsimp only at hsame
  rw [hv i x hx, hv j y hy] at hsame
  have : side (v i) := Reachable.refl _
  rw [hsame] at this
  exact hnot this

end TreeAction
