import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Tree
import Canon.Lemmas.Links3.Proofs.BassSerre.GraphGroup
import Canon.Published3.BassSerre.Tree

/-!
# The tree of a graph of groups

The proofs form the tree of a graph of groups whose vertex groups lie in one ambient group. They
build it from the normal words: the neighbour of a vertex towards the root drops the last step. The
isomorphism of the fundamental groups turns it into the Bass–Serre tree.

## Main definitions and results

* `Published3.Links.GraphGroups.vertexEquiv`: the vertices are those of the Bass–Serre tree.
* `Published3.Links.GraphGroups.vertexEquiv_smul`: the groups act on them in the same way.
* `Published3.Links.GraphGroups.treeIso`: the tree is the Bass–Serre tree.
-/

namespace Published3.Links.GraphGroups

open LowDimensionalTopology Published3.BassSerre

variable {K : Type} [Group K] {V D : Type} {Γ : GraphGroup K V D} {O : Set D}
  (hO : IsOrientation Γ O)

/-- The groups of the vertices correspond. -/
theorem groupEquiv_mem_range_iff {v : V} {x : Γ.Group} :
    groupEquiv hO x ∈ (ofVertex (Γ := graph hO) (tree Γ O) v).range ↔ x ∈ (Γ.vert v).range := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, (groupEquiv hO).injective ((groupEquiv_vert hO v g).trans hg)⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g, (groupEquiv_vert hO v g).symm⟩

/-- **The vertices of the tree** are the vertices of the Bass–Serre tree. -/
noncomputable def vertexEquiv : Γ.Vertex ≃ TreeVertex (Γ := graph hO) (tree Γ O) :=
  Equiv.sigmaCongrRight fun v =>
    Quotient.congr (groupEquiv hO).toEquiv fun x y => by
      refine QuotientGroup.leftRel_apply.trans (.trans ?_ QuotientGroup.leftRel_apply.symm)
      refine (groupEquiv_mem_range_iff hO).symm.trans ?_
      rw [map_mul, map_inv]
      rfl

/-- The coset of an element corresponds to the coset of the corresponding element. -/
theorem vertexEquiv_mk (v : V) (x : Γ.Group) :
    vertexEquiv hO ⟨v, (x : Γ.Group)⟩ =
      ⟨v, (groupEquiv hO x : FundamentalGroup (graph hO) (tree Γ O))⟩ :=
  rfl

/-- The fundamental groups act on the vertices in the same way. -/
theorem vertexEquiv_smul (x : Γ.Group) (a : Γ.Vertex) :
    vertexEquiv hO (x • a) = groupEquiv hO x • vertexEquiv hO a := by
  obtain ⟨v, a⟩ := a
  induction a using QuotientGroup.induction_on with | H y =>
  exact (vertexEquiv_mk hO v (x * y)).trans (by rw [map_mul]; rfl)

/-- **The tree** is the Bass–Serre tree. -/
noncomputable def treeIso : Γ.tree ≃g BassSerre.tree (Γ := graph hO) (tree Γ O) where
  toEquiv := vertexEquiv hO
  map_rel_iff' {a b} := by
    have key : ∀ a b, (∃ (e : (graph hO).E) (g : FundamentalGroup (graph hO) (tree Γ O)),
        vertexEquiv hO a = ⟨(graph hO).tail e, g⟩ ∧
          vertexEquiv hO b = ⟨(graph hO).head e,
            (g * stableLetter _ (e, true) : FundamentalGroup (graph hO) (tree Γ O))⟩) ↔
        ∃ d ∈ O, ∃ x : Γ.Group, a = ⟨Γ.src d, (x : Γ.Group)⟩ ∧
          b = ⟨Γ.tgt d, (x * Γ.dart d : Γ.Group)⟩ := fun a b => by
      have hdart := fun e => groupEquiv_dart hO (e, true)
      constructor
      · rintro ⟨e, g, ha, hb⟩
        obtain ⟨x, rfl⟩ := (groupEquiv hO).surjective g
        rw [← hdart, ← map_mul] at hb
        exact ⟨e, e.2, x, (vertexEquiv hO).injective ha, (vertexEquiv hO).injective hb⟩
      · rintro ⟨d, hd, x, rfl, rfl⟩
        refine ⟨⟨d, hd⟩, groupEquiv hO x, rfl, ?_⟩
        rw [← hdart, ← map_mul]
        rfl
    rw [BassSerre.tree, SimpleGraph.fromRel_adj, key, key]
    constructor
    · rintro ⟨-, ⟨d, -, h⟩ | ⟨d, -, h⟩⟩
      · exact Γ.tree_adj_iff.2 ⟨d, h⟩
      · exact (Γ.tree_adj_iff.2 ⟨d, h⟩).symm
    · intro h
      refine ⟨(vertexEquiv hO).injective.ne h.ne, ?_⟩
      obtain ⟨d, x, ha, hb⟩ := Γ.tree_adj_iff.1 h
      by_cases hd : d ∈ O
      · exact .inl ⟨d, hd, x, ha, hb⟩
      · refine .inr ⟨Γ.rev d, (hO d).2 hd, x * Γ.dart d, hb, ?_⟩
        rw [ha, mul_assoc, Γ.dart_mul_dart_rev, mul_one, Γ.tgt_rev]

end Published3.Links.GraphGroups
