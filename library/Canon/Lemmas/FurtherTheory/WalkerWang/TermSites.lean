/-
The sets of sites on which the terms of the Walker–Wang model act.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.LoopEdges
import Canon.Lemmas.HigherFusion.WalkerWang.TermBounds

/-!
# The sites of a term

A vertex term acts on the sites of its node and a plaquette term on those of the nodes of its
loop. Every such set holds a node, so only finitely many terms lie inside a finite set of sites,
and different terms have different sets.

## Main results

* `FurtherTheory.WalkerWang.exists_terms_within`: finitely many terms lie inside a finite set.
* `FurtherTheory.WalkerWang.exists_terms_eq`: finitely many terms act on exactly one set.
* `FurtherTheory.WalkerWang.ne_union_nodeSites`: no term acts on just two distant nodes.
* `FurtherTheory.WalkerWang.sites_injective`: no two terms act on the same set.
-/

namespace FurtherTheory.WalkerWang

open HigherFusion.WalkerWang HalfSpaceLattice

variable (S : HalfSpaceLattice)

/-- Every term acts on some node. -/
theorem exists_node_mem_sites (k : Node ⊕ Plaquette) :
    ∃ y : Node, Sum.inr y ∈ Sum.elim (nodeSites S) (plaquetteSites S) k := by
  rcases k with x | P
  · exact ⟨x, Finset.mem_insert_self _ _⟩
  · exact ⟨(visit S P 0).node,
      Finset.mem_biUnion.2 ⟨0, Finset.mem_univ _, Finset.mem_insert_self _ _⟩⟩

/-- Only finitely many terms lie inside a finite set of sites. -/
theorem exists_terms_within (Λ : Finset Site) :
    ∃ G : Finset (Node ⊕ Plaquette),
      ∀ k, k ∈ G ↔ Sum.elim (nodeSites S) (plaquetteSites S) k ⊆ Λ := by
  classical
  choose N Q _ _ hN hQ using fun y : Node => exists_nearby_terms S y
  let K := Λ.preimage Sum.inr Sum.inr_injective.injOn
  refine ⟨((K.biUnion N).disjSum (K.biUnion Q)).filter fun k =>
    Sum.elim (nodeSites S) (plaquetteSites S) k ⊆ Λ,
    fun k => ⟨fun hk => (Finset.mem_filter.1 hk).2, fun hk => Finset.mem_filter.2 ⟨?_, hk⟩⟩⟩
  obtain ⟨y, hy⟩ := exists_node_mem_sites S k
  have hy' : y ∈ K := Finset.mem_preimage.2 (hk hy)
  have hy0 : Sum.inr y ∈ nodeSites S y := Finset.mem_insert_self _ _
  rcases k with x | P
  · refine Finset.inl_mem_disjSum.2 (Finset.mem_biUnion.2 ⟨y, hy', ?_⟩)
    by_contra hx
    exact Finset.disjoint_left.1 (hN y x hx) hy0 hy
  · refine Finset.inr_mem_disjSum.2 (Finset.mem_biUnion.2 ⟨y, hy', ?_⟩)
    by_contra hP
    exact Finset.disjoint_left.1 (hQ y P hP) hy0 hy

/-- Only finitely many terms act on exactly one set of sites. -/
theorem exists_terms_eq (X : Finset Site) :
    ∃ G : Finset (Node ⊕ Plaquette),
      ∀ k, k ∈ G ↔ Sum.elim (nodeSites S) (plaquetteSites S) k = X := by
  classical
  obtain ⟨G, hG⟩ := exists_terms_within S X
  refine ⟨G.filter fun k => Sum.elim (nodeSites S) (plaquetteSites S) k = X, fun k => ?_⟩
  rw [Finset.mem_filter, hG]
  exact ⟨And.right, fun h => ⟨h.le, h⟩⟩

/-- No term acts on exactly the sites of two nodes more than four steps apart. -/
theorem ne_union_nodeSites {x y : Node} (h : 4 < |x.1.1 - y.1.1|) (k : Node ⊕ Plaquette) :
    Sum.elim (nodeSites S) (plaquetteSites S) k ≠ nodeSites S x ∪ nodeSites S y := by
  intro hk
  have hx : Sum.inr x ∈ Sum.elim (nodeSites S) (plaquetteSites S) k :=
    hk ▸ Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have hy : Sum.inr y ∈ Sum.elim (nodeSites S) (plaquetteSites S) k :=
    hk ▸ Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  rcases k with z | P
  · obtain ⟨h₁, -⟩ := sitePoint_nodeSites S z hx
    obtain ⟨h₂, -⟩ := sitePoint_nodeSites S z hy
    simp only [sitePoint, abs_le] at h₁ h₂
    rw [lt_abs] at h
    omega
  · obtain ⟨h₁, -⟩ := sitePoint_plaquetteSites S P hx
    obtain ⟨h₂, -⟩ := sitePoint_plaquetteSites S P hy
    simp only [sitePoint, abs_le] at h₁ h₂
    rw [lt_abs] at h
    omega

/-- The only node among the sites of a node is that node. -/
theorem inr_mem_nodeSites {x y : Node} : (Sum.inr y : Site) ∈ nodeSites S x ↔ y = x := by
  simp [nodeSites]

/-- The nodes among the sites of a plaquette lie over its four corners, and over each of them lies
at least one. -/
theorem exists_inr_mem_plaquetteSites (P : Plaquette) (q : Point) :
    (∃ x : Node, x.1 = q ∧ (Sum.inr x : Site) ∈ plaquetteSites S P) ↔
      q = P.1 ∨ q = step P.1 (P.2 + 1) ∨ q = step (step P.1 (P.2 + 1)) (P.2 + 2) ∨
        q = step P.1 (P.2 + 2) := by
  have key : ∀ x : Node, (Sum.inr x : Site) ∈ plaquetteSites S P ↔ ∃ v ∈ S.visits P, v.node = x := by
    intro x
    simp only [plaquetteSites, Finset.mem_biUnion, Finset.mem_univ, true_and, inr_mem_nodeSites]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, List.get_mem _ i, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨i, rfl⟩ := List.get_of_mem hv
      exact ⟨i, rfl⟩
  have hcor : ∀ p u w, (∃ v ∈ S.cornerVisits p u w, v.node.1 = q) ↔ q = p := fun p u w => by
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact cornerVisits_fst S p u w hv
    · rintro rfl
      obtain ⟨v, hv, hn, -⟩ := cornerVisits_head S q u w
      exact ⟨v, List.mem_of_mem_head? hv, by rw [hn]⟩
  simp only [key]
  constructor
  · rintro ⟨x, rfl, v, hv, rfl⟩
    simp only [visits, List.mem_append, or_assoc] at hv
    rcases hv with hv | hv | hv | hv
    · exact Or.inl (cornerVisits_fst S _ _ _ hv)
    · exact Or.inr (Or.inl (cornerVisits_fst S _ _ _ hv))
    · exact Or.inr (Or.inr (Or.inl (cornerVisits_fst S _ _ _ hv)))
    · exact Or.inr (Or.inr (Or.inr (cornerVisits_fst S _ _ _ hv)))
  · intro h
    have : ∃ v ∈ S.visits P, v.node.1 = q := by
      simp only [visits, List.mem_append, or_and_right, exists_or, hcor, or_assoc]
      exact h
    obtain ⟨v, hv, h⟩ := this
    exact ⟨_, h, v, hv, rfl⟩

/-- Different terms act on different sets of sites: a node is the only one among its sites, and the
nodes of a plaquette lie over its four corners. -/
theorem sites_injective :
    Function.Injective (Sum.elim (nodeSites S) (plaquetteSites S) : Node ⊕ Plaquette → _) := by
  have hne : ∀ x P, nodeSites S x ≠ plaquetteSites S P := by
    intro x P h
    obtain ⟨y, hy, hy'⟩ := (exists_inr_mem_plaquetteSites S P P.1).2 (Or.inl rfl)
    obtain ⟨z, hz, hz'⟩ := (exists_inr_mem_plaquetteSites S P _).2 (Or.inr (Or.inl rfl))
    rw [← h, inr_mem_nodeSites] at hy' hz'
    have h' : step P.1 (P.2 + 1) = P.1 :=
      hz.symm.trans ((congrArg Sigma.fst (hz'.trans hy'.symm)).trans hy)
    obtain ⟨⟨a, b, c⟩, i⟩ := P
    fin_cases i <;> simp [step] at h'
  rintro (x | P) (y | Q) h
  · have : (Sum.inr x : Site) ∈ nodeSites S y := by
      rw [show nodeSites S y = nodeSites S x from h.symm]
      exact Finset.mem_insert_self _ _
    rw [(inr_mem_nodeSites S).1 this]
  · exact absurd h (hne x Q)
  · exact absurd h.symm (hne y P)
  · have h : plaquetteSites S P = plaquetteSites S Q := h
    have key : ∀ q, (q = P.1 ∨ q = step P.1 (P.2 + 1) ∨ q = step (step P.1 (P.2 + 1)) (P.2 + 2) ∨
        q = step P.1 (P.2 + 2)) ↔ (q = Q.1 ∨ q = step Q.1 (Q.2 + 1) ∨
          q = step (step Q.1 (Q.2 + 1)) (Q.2 + 2) ∨ q = step Q.1 (Q.2 + 2)) := fun q => by
      rw [← exists_inr_mem_plaquetteSites S P, ← exists_inr_mem_plaquetteSites S Q, h]
    obtain ⟨⟨a, b, c⟩, i⟩ := P
    obtain ⟨⟨a', b', c'⟩, j⟩ := Q
    have h₁ := (key (a, b, c)).1 (Or.inl rfl)
    have h₂ := (key (a', b', c')).2 (Or.inl rfl)
    have h₃ := (key _).1 (Or.inr (Or.inr (Or.inl rfl)))
    fin_cases i <;> fin_cases j <;> simp [step] at h₁ h₂ h₃ ⊢ <;> omega

end FurtherTheory.WalkerWang
