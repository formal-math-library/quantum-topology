import Canon.Lemmas.Jacobi.GlueStages
import Canon.Lemmas.Jacobi.Wheeling.ChainEmb

/-!
# Gluing a graph on both sides

Let a graph `G₂` be glued into a graph `G₃` along an injection `ψ` of the legs, and let the
result be glued into a graph `G₄` along an injection `χ` of the legs that stayed free. This
gives the same graph as gluing `G₃` into the disjoint union of `G₂` and `G₄` at once, along
`Jacobi.Diagram.chainEmb ψ χ`, and a closed circle arises in the gluing at once exactly when it
arises at one of the two stages.

## Main results

* `Jacobi.Diagram.glue_chain`: the two graphs agree, up to the evident renaming.
* `Jacobi.Diagram.glueProper_chain_iff`: the closed circles of the two descriptions.
* `Jacobi.Diagram.exists_linked_left_of_glue_sum`: if every trivalent vertex is joined to a leg
  after a graph is glued into another one, then every trivalent vertex of the graph glued in is
  joined to one of its own legs.
-/

namespace Jacobi

namespace Diagram

section incl

variable (V₂ V₃ V₄ L₂ L₃ L₄ : Type*)

/-- The vertices of three graphs, the second and the third taken together first, as the
vertices of the third graph followed by those of the second and of the fourth. -/
def chainVertexEquiv : (V₂ ⊕ V₃) ⊕ V₄ ≃ V₃ ⊕ (V₂ ⊕ V₄) :=
  (Equiv.sumCongr (Equiv.sumComm V₂ V₃) (Equiv.refl V₄)).trans (Equiv.sumAssoc V₃ V₂ V₄)

/-- The half-edges of the disjoint union of the graphs `G₂` and `G₃`, as half-edges of the
disjoint union of `G₃` with the disjoint union of `G₂` and `G₄`. -/
def chainSub (x : HalfEdge (V₂ ⊕ V₃) (L₂ ⊕ L₃)) : HalfEdge (V₃ ⊕ (V₂ ⊕ V₄)) (L₃ ⊕ (L₂ ⊕ L₄)) :=
  Sum.map (Prod.map (fun v => chainVertexEquiv V₂ V₃ V₄ (Sum.inl v)) id)
    (fun l => chainVertexEquiv L₂ L₃ L₄ (Sum.inl l)) x

variable {V₂ V₃ V₄ L₂ L₃ L₄}

/-- Distinct half-edges of the disjoint union of `G₂` and `G₃` stay distinct. -/
theorem chainSub_injective : Function.Injective (chainSub V₂ V₃ V₄ L₂ L₃ L₄) :=
  Function.Injective.sumMap
    (Function.Injective.prodMap ((chainVertexEquiv V₂ V₃ V₄).injective.comp Sum.inl_injective)
      Function.injective_id)
    ((chainVertexEquiv L₂ L₃ L₄).injective.comp Sum.inl_injective)

/-- A half-edge of `G₂`, in the disjoint union of the three graphs. -/
theorem chainSub_sumEquiv_inl (x : HalfEdge V₂ L₂) :
    chainSub V₂ V₃ V₄ L₂ L₃ L₄ (sumEquiv V₂ V₃ L₂ L₃ (Sum.inl x)) =
      sumEquiv V₃ (V₂ ⊕ V₄) L₃ (L₂ ⊕ L₄) (Sum.inr (sumEquiv V₂ V₄ L₂ L₄ (Sum.inl x))) := by
  rcases x with ⟨v, i⟩ | l <;> rfl

/-- A half-edge of `G₃`, in the disjoint union of the three graphs. -/
theorem chainSub_sumEquiv_inr (x : HalfEdge V₃ L₃) :
    chainSub V₂ V₃ V₄ L₂ L₃ L₄ (sumEquiv V₂ V₃ L₂ L₃ (Sum.inr x)) =
      sumEquiv V₃ (V₂ ⊕ V₄) L₃ (L₂ ⊕ L₄) (Sum.inl x) := by
  rcases x with ⟨v, i⟩ | l <;> rfl

/-- The pairing of the disjoint union of the three graphs restricts to the pairing of the
disjoint union of `G₂` and `G₃`. -/
theorem sum_sum_pair_chainSub (G₂ : Diagram V₂ L₂) (G₃ : Diagram V₃ L₃) (G₄ : Diagram V₄ L₄)
    (x : HalfEdge (V₂ ⊕ V₃) (L₂ ⊕ L₃)) :
    (G₃.sum (G₂.sum G₄)).pair (chainSub V₂ V₃ V₄ L₂ L₃ L₄ x) =
      chainSub V₂ V₃ V₄ L₂ L₃ L₄ ((G₂.sum G₃).pair x) := by
  obtain ⟨y, rfl⟩ := (sumEquiv V₂ V₃ L₂ L₃).surjective x
  rcases y with y | y
  · rw [chainSub_sumEquiv_inl, sum_pair_inr, sum_pair_inl, sum_pair_inl, chainSub_sumEquiv_inl]
  · rw [chainSub_sumEquiv_inr, sum_pair_inl, sum_pair_inr, chainSub_sumEquiv_inr]

end incl

section stage

variable {V₂ V₃ V₄ L₂ L₃ L₄ : Type*} [Fintype L₂] [DecidableEq L₃]

/-- The matching of the legs of the three graphs that glues the legs of `G₂` to legs of `G₃`
along `ψ` and leaves the other legs alone. -/
def chainStage (L₄ : Type*) (ψ : L₂ ↪ L₃) (z : L₃ ⊕ (L₂ ⊕ L₄)) : L₃ ⊕ (L₂ ⊕ L₄) :=
  chainVertexEquiv L₂ L₃ L₄ (Sum.map (matching ψ) id ((chainVertexEquiv L₂ L₃ L₄).symm z))

/-- The matching of the first stage on a leg of `G₂` or `G₃`. -/
theorem chainStage_apply (ψ : L₂ ↪ L₃) (a : L₂ ⊕ L₃) :
    chainStage L₄ ψ (chainVertexEquiv L₂ L₃ L₄ (Sum.inl a)) =
      chainVertexEquiv L₂ L₃ L₄ (Sum.inl (matching ψ a)) := by
  rw [chainStage, Equiv.symm_apply_apply]
  rfl

/-- The matching of the first stage is an involution. -/
theorem chainStage_chainStage (ψ : L₂ ↪ L₃) (z : L₃ ⊕ (L₂ ⊕ L₄)) :
    chainStage L₄ ψ (chainStage L₄ ψ z) = z := by
  obtain ⟨z, rfl⟩ := (chainVertexEquiv L₂ L₃ L₄).surjective z
  unfold chainStage
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases z with a | b
  · exact congrArg (fun a => chainVertexEquiv L₂ L₃ L₄ (Sum.inl a)) (matching_matching ψ a)
  · rfl

/-- The matching of the first stage acts on the half-edges of `G₂` and `G₃` as the matching
along `ψ`. -/
theorem legMap_chainStage_chainSub (ψ : L₂ ↪ L₃) (x : HalfEdge (V₂ ⊕ V₃) (L₂ ⊕ L₃)) :
    legMap (chainStage L₄ ψ) (chainSub V₂ V₃ V₄ L₂ L₃ L₄ x) =
      chainSub V₂ V₃ V₄ L₂ L₃ L₄ (legMap (matching ψ) x) := by
  rcases x with ⟨v, i⟩ | a
  · rfl
  · exact congrArg Sum.inr (chainStage_apply ψ a)

/-- The matching of the first stage glues some of the pairs of legs glued at once and moves no
other leg. -/
theorem chainStage_eq_or [Fintype L₃] [DecidableEq L₂] [DecidableEq L₄] (ψ : L₂ ↪ L₃)
    (χ : {x : L₂ ⊕ L₃ // matching ψ x = x} ↪ L₄) (z : L₃ ⊕ (L₂ ⊕ L₄)) :
    chainStage L₄ ψ z = z ∨ chainStage L₄ ψ z = matching (chainEmb ψ χ) z := by
  rcases z with l | w | y
  · by_cases hl : ∃ w, ψ w = l
    · obtain ⟨w, rfl⟩ := hl
      refine Or.inr ?_
      have h1 := chainStage_apply (L₄ := L₄) ψ (Sum.inr (ψ w))
      rw [matching_inr_apply] at h1
      rw [matching_inl, chainEmb_apply]
      exact h1
    · refine Or.inl ?_
      have h1 := chainStage_apply (L₄ := L₄) ψ (Sum.inr l)
      rw [matching_inr_of_not_exists ψ hl] at h1
      exact h1
  · refine Or.inr ?_
    have h1 := chainStage_apply (L₄ := L₄) ψ (Sum.inl w)
    rw [matching_inl] at h1
    have h2 : matching (chainEmb ψ χ) (Sum.inr (Sum.inl w)) = Sum.inl (ψ w) :=
      (congrArg (fun a => matching (chainEmb ψ χ) (Sum.inr a)) (chainEmb_apply ψ χ w).symm).trans
        (matching_inr_apply _ _)
    exact h1.trans h2.symm
  · exact Or.inl rfl

/-- The half-edges of the graph of the second stage, the disjoint union of `G₄` and of `G₂`
glued into `G₃`, as half-edges of the disjoint union of the three graphs: the vertices are
reordered, and a leg left free by the first stage is a leg of `G₃`. -/
def chainIncl (V₂ V₃ V₄ : Type*) (ψ : L₂ ↪ L₃)
    (a : HalfEdge ((V₂ ⊕ V₃) ⊕ V₄) ({x : L₂ ⊕ L₃ // matching ψ x = x} ⊕ L₄)) :
    HalfEdge (V₃ ⊕ (V₂ ⊕ V₄)) (L₃ ⊕ (L₂ ⊕ L₄)) :=
  Sum.map (Prod.map (chainVertexEquiv V₂ V₃ V₄) id)
    (Sum.elim (fun x => Sum.inl (freeLeg ψ x)) fun y => Sum.inr (Sum.inr y)) a

/-- Distinct half-edges of the graph of the second stage are distinct half-edges of the
disjoint union of the three graphs. -/
theorem chainIncl_injective (ψ : L₂ ↪ L₃) :
    Function.Injective (chainIncl (L₄ := L₄) V₂ V₃ V₄ ψ) := by
  refine Function.Injective.sumMap
    (Function.Injective.prodMap (chainVertexEquiv V₂ V₃ V₄).injective Function.injective_id) ?_
  rintro (a | a) (b | b) h
  · exact congrArg Sum.inl (freeLeg_injective ψ (Sum.inl_injective h))
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · exact congrArg Sum.inr (Sum.inr_injective (Sum.inr_injective h))

/-- A half-edge of `G₂` glued into `G₃`, seen in the graph of the second stage and then in the
disjoint union of the three graphs. -/
theorem chainIncl_sumEquiv_inl (ψ : L₂ ↪ L₃)
    (y : HalfEdge (V₂ ⊕ V₃) {x : L₂ ⊕ L₃ // matching ψ x = x}) :
    chainIncl (L₄ := L₄) V₂ V₃ V₄ ψ (sumEquiv (V₂ ⊕ V₃) V₄ _ L₄ (Sum.inl y)) =
      chainSub V₂ V₃ V₄ L₂ L₃ L₄ (glueIncl (matching ψ) y) := by
  rcases y with ⟨v, i⟩ | x
  · rfl
  · change Sum.inr (Sum.inl (freeLeg ψ x)) =
      Sum.inr (chainVertexEquiv L₂ L₃ L₄ (Sum.inl x.1))
    rw [← inr_freeLeg ψ x]
    rfl

/-- A half-edge of `G₄`, seen in the graph of the second stage and then in the disjoint union
of the three graphs. -/
theorem chainIncl_sumEquiv_inr (ψ : L₂ ↪ L₃) (y : HalfEdge V₄ L₄) :
    chainIncl V₂ V₃ V₄ ψ (sumEquiv (V₂ ⊕ V₃) V₄ _ L₄ (Sum.inr y)) =
      sumEquiv V₃ (V₂ ⊕ V₄) L₃ (L₂ ⊕ L₄) (Sum.inr (sumEquiv V₂ V₄ L₂ L₄ (Sum.inr y))) := by
  rcases y with ⟨v, i⟩ | l <;> rfl

/-- The matching of the first stage moves no half-edge of the graph of the second stage. -/
theorem legMap_chainStage_chainIncl (ψ : L₂ ↪ L₃)
    (a : HalfEdge ((V₂ ⊕ V₃) ⊕ V₄) ({x : L₂ ⊕ L₃ // matching ψ x = x} ⊕ L₄)) :
    legMap (chainStage L₄ ψ) (chainIncl V₂ V₃ V₄ ψ a) = chainIncl V₂ V₃ V₄ ψ a := by
  rcases a with ⟨v, i⟩ | x | y
  · rfl
  · have h1 := chainStage_apply (L₄ := L₄) ψ (Sum.inr (freeLeg ψ x))
    rw [inr_freeLeg ψ x, x.2, ← inr_freeLeg ψ x] at h1
    exact congrArg Sum.inr h1
  · rfl

/-- Every half-edge of the disjoint union of the three graphs that the matching of the first
stage does not move is a half-edge of the graph of the second stage. -/
theorem exists_chainIncl_eq (ψ : L₂ ↪ L₃) (z : HalfEdge (V₃ ⊕ (V₂ ⊕ V₄)) (L₃ ⊕ (L₂ ⊕ L₄)))
    (hz : legMap (chainStage L₄ ψ) z = z) : ∃ a, chainIncl V₂ V₃ V₄ ψ a = z := by
  rcases z with ⟨v, i⟩ | l | w | y
  · refine ⟨Sum.inl ((chainVertexEquiv V₂ V₃ V₄).symm v, i), ?_⟩
    change Sum.inl (chainVertexEquiv V₂ V₃ V₄ ((chainVertexEquiv V₂ V₃ V₄).symm v), i) = _
    rw [Equiv.apply_symm_apply]
  · have h1 := chainStage_apply (L₄ := L₄) ψ (Sum.inr l)
    have h2 : chainStage L₄ ψ (Sum.inl l) = Sum.inl l := Sum.inr_injective hz
    have h3 : matching ψ (Sum.inr l) = Sum.inr l :=
      Sum.inl_injective ((chainVertexEquiv L₂ L₃ L₄).injective (h1.symm.trans h2))
    exact ⟨Sum.inr (Sum.inl ⟨Sum.inr l, h3⟩), rfl⟩
  · have h1 := chainStage_apply (L₄ := L₄) ψ (Sum.inl w)
    have h2 : chainStage L₄ ψ (Sum.inr (Sum.inl w)) = Sum.inr (Sum.inl w) := Sum.inr_injective hz
    rw [matching_inl] at h1
    exact absurd (h1.symm.trans h2)
      (show (Sum.inl (ψ w) : L₃ ⊕ (L₂ ⊕ L₄)) ≠ Sum.inr (Sum.inl w) from Sum.inl_ne_inr)
  · exact ⟨Sum.inr (Sum.inr y), rfl⟩

/-- The matching of the second stage is the matching at once, on the half-edges of the graph of
the second stage. -/
theorem chainIncl_legMap [Fintype L₃] [DecidableEq L₂] [DecidableEq L₄] (ψ : L₂ ↪ L₃)
    (χ : {x : L₂ ⊕ L₃ // matching ψ x = x} ↪ L₄)
    (a : HalfEdge ((V₂ ⊕ V₃) ⊕ V₄) ({x : L₂ ⊕ L₃ // matching ψ x = x} ⊕ L₄)) :
    chainIncl V₂ V₃ V₄ ψ (legMap (matching χ) a) =
      legMap (matching (chainEmb ψ χ)) (chainIncl V₂ V₃ V₄ ψ a) := by
  rcases a with ⟨v, i⟩ | x | y
  · rfl
  · change Sum.inr (Sum.inr (Sum.inr (χ x))) =
      Sum.inr (matching (chainEmb ψ χ) (Sum.inl (freeLeg ψ x)))
    rw [matching_inl, chainEmb_freeLeg]
  · by_cases hy : ∃ x, χ x = y
    · obtain ⟨x, rfl⟩ := hy
      change chainIncl V₂ V₃ V₄ ψ (Sum.inr (matching χ (Sum.inr (χ x)))) =
        Sum.inr (matching (chainEmb ψ χ) (Sum.inr (Sum.inr (χ x))))
      rw [matching_inr_apply, ← chainEmb_freeLeg ψ χ x, matching_inr_apply]
      rfl
    · have hy' : ¬ ∃ l, chainEmb ψ χ l = Sum.inr y := fun ⟨l, hl⟩ => by
        obtain ⟨x, -, hx⟩ := exists_of_chainEmb_eq_inr ψ χ hl
        exact hy ⟨x, hx⟩
      change chainIncl V₂ V₃ V₄ ψ (Sum.inr (matching χ (Sum.inr y))) =
        Sum.inr (matching (chainEmb ψ χ) (Sum.inr (Sum.inr y)))
      rw [matching_inr_of_not_exists χ hy, matching_inr_of_not_exists _ hy']
      rfl

/-- The half-edges of the graph glued at once, seen in the disjoint union of the three graphs,
are the half-edges of the graph glued in two stages, seen there through the graph of the second
stage. -/
theorem glueIncl_halfEdgeEquiv_chainLegEquiv [Fintype L₃] [DecidableEq L₂] [DecidableEq L₄]
    (ψ : L₂ ↪ L₃) (χ : {x : L₂ ⊕ L₃ // matching ψ x = x} ↪ L₄)
    (y : HalfEdge ((V₂ ⊕ V₃) ⊕ V₄)
      {y : {x : L₂ ⊕ L₃ // matching ψ x = x} ⊕ L₄ // matching χ y = y}) :
    glueIncl (matching (chainEmb ψ χ))
        (TangleDiagram.halfEdgeEquiv (chainVertexEquiv V₂ V₃ V₄) (chainLegEquiv ψ χ) y) =
      chainIncl V₂ V₃ V₄ ψ (glueIncl (matching χ) y) := by
  rcases y with ⟨v, i⟩ | y
  · rfl
  · have h2 : glueIncl (matching χ) (Sum.inr y : HalfEdge ((V₂ ⊕ V₃) ⊕ V₄) _) =
        Sum.inr (Sum.inr (freeLeg χ y)) := congrArg Sum.inr (inr_freeLeg χ y).symm
    rw [h2]
    rfl

end stage

variable {V₂ V₃ V₄ L₂ L₃ L₄ : Type*} [DecidableEq V₂] [DecidableEq V₃] [DecidableEq V₄]
  [Fintype V₂] [Fintype V₃] [Fintype V₄] [DecidableEq L₂] [DecidableEq L₃] [DecidableEq L₄]
  [Fintype L₂] [Fintype L₃] [Fintype L₄]
  (G₂ : Diagram V₂ L₂) (G₃ : Diagram V₃ L₃) (G₄ : Diagram V₄ L₄)
  (ψ : L₂ ↪ L₃) (χ : {x : L₂ ⊕ L₃ // matching ψ x = x} ↪ L₄)
  (h₂ : (G₂.sum G₃).GlueValid (matching ψ))

/-- The pairing of the graph of the second stage is the far end, in the disjoint union of the
three graphs, of the chains of the first stage. -/
theorem chainIncl_pair
    (a : HalfEdge ((V₂ ⊕ V₃) ⊕ V₄) ({x : L₂ ⊕ L₃ // matching ψ x = x} ⊕ L₄)) :
    chainIncl V₂ V₃ V₄ ψ ((((G₂.sum G₃).glue (matching ψ) h₂).sum G₄).pair a) =
      (G₃.sum (G₂.sum G₄)).glueEnd (chainStage L₄ ψ) (chainIncl V₂ V₃ V₄ ψ a) := by
  obtain ⟨a, rfl⟩ := (sumEquiv (V₂ ⊕ V₃) V₄ _ L₄).surjective a
  rcases a with y | y
  · rw [sum_pair_inl, chainIncl_sumEquiv_inl, chainIncl_sumEquiv_inl, glueIncl_glue_pair]
    exact (glueEnd_embed (G₂.sum G₃) (G₃.sum (G₂.sum G₄)) (chainSub V₂ V₃ V₄ L₂ L₃ L₄)
      chainSub_injective (sum_sum_pair_chainSub G₂ G₃ G₄) (legMap_chainStage_chainSub ψ) h₂
      (glueValid_of_involutive _ (chainStage_chainStage ψ))
      (legMap_glueIncl (matching ψ) y)).symm
  · have h1 : (G₃.sum (G₂.sum G₄)).pair
        (chainIncl V₂ V₃ V₄ ψ (sumEquiv (V₂ ⊕ V₃) V₄ _ L₄ (Sum.inr y))) =
        chainIncl V₂ V₃ V₄ ψ (sumEquiv (V₂ ⊕ V₃) V₄ _ L₄ (Sum.inr (G₄.pair y))) := by
      rw [chainIncl_sumEquiv_inr, chainIncl_sumEquiv_inr, sum_pair_inr, sum_pair_inr]
    rw [sum_pair_inr, glueEnd, h1, chase_of_fixed]
    exact legMap_chainStage_chainIncl ψ _

/-- Gluing `G₂` into `G₃` along `ψ` and then the result into `G₄` along `χ` gives the same graph
as gluing `G₃` into the disjoint union of `G₂` and `G₄` at once, up to the evident renaming of
the vertices and of the legs. -/
theorem glue_chain (h : (G₃.sum (G₂.sum G₄)).GlueValid (matching (chainEmb ψ χ)))
    (h₁ : (((G₂.sum G₃).glue (matching ψ) h₂).sum G₄).GlueValid (matching χ)) :
    (G₃.sum (G₂.sum G₄)).glue (matching (chainEmb ψ χ)) h
      = ((((G₂.sum G₃).glue (matching ψ) h₂).sum G₄).glue (matching χ) h₁).map
          (TangleDiagram.halfEdgeEquiv (chainVertexEquiv V₂ V₃ V₄) (chainLegEquiv ψ χ)) := by
  ext x
  obtain ⟨y, rfl⟩ :=
    (TangleDiagram.halfEdgeEquiv (chainVertexEquiv V₂ V₃ V₄) (chainLegEquiv ψ χ)).surjective x
  apply glueIncl_injective (matching (chainEmb ψ χ))
  rw [map_pair_apply, glueIncl_glue_pair, glueIncl_halfEdgeEquiv_chainLegEquiv,
    glueIncl_halfEdgeEquiv_chainLegEquiv, glueIncl_glue_pair]
  exact glueEnd_two_stage (G₃.sum (G₂.sum G₄)) (((G₂.sum G₃).glue (matching ψ) h₂).sum G₄)
    (matching_matching (chainEmb ψ χ)) (matching_matching χ) (chainStage_eq_or ψ χ)
    (chainIncl V₂ V₃ V₄ ψ) (chainIncl_injective ψ) (chainIncl_pair G₂ G₃ G₄ ψ h₂)
    (chainIncl_legMap ψ χ) (legMap_glueIncl (matching χ) y)

/-- Gluing at once closes no circle exactly when neither of the two stages does. -/
theorem glueProper_chain_iff :
    (G₃.sum (G₂.sum G₄)).GlueProper (matching (chainEmb ψ χ)) ↔
      (G₂.sum G₃).GlueProper (matching ψ) ∧
        (((G₂.sum G₃).glue (matching ψ) h₂).sum G₄).GlueProper (matching χ) := by
  have hstage : (G₃.sum (G₂.sum G₄)).GlueProper (chainStage L₄ ψ) ↔
      (G₂.sum G₃).GlueProper (matching ψ) := by
    refine glueProper_embed_iff (G₂.sum G₃) (G₃.sum (G₂.sum G₄)) (chainSub V₂ V₃ V₄ L₂ L₃ L₄)
      chainSub_injective (sum_sum_pair_chainSub G₂ G₃ G₄) (legMap_chainStage_chainSub ψ)
      (matching_injective ψ)
      (Function.LeftInverse.injective (chainStage_chainStage ψ)) (fun l => ?_)
    rcases l with l | l | l
    · exact Or.inl ⟨Sum.inr (Sum.inr l), rfl⟩
    · exact Or.inl ⟨Sum.inr (Sum.inl l), rfl⟩
    · exact Or.inr rfl
  rw [← hstage]
  exact glueProper_two_stage (G₃.sum (G₂.sum G₄)) (((G₂.sum G₃).glue (matching ψ) h₂).sum G₄)
    (matching_matching (chainEmb ψ χ)) (chainStage_chainStage ψ) (matching_matching χ)
    (chainStage_eq_or ψ χ) (chainIncl V₂ V₃ V₄ ψ) (chainIncl_injective ψ)
    (legMap_chainStage_chainIncl ψ) (exists_chainIncl_eq ψ) (chainIncl_pair G₂ G₃ G₄ ψ h₂)
    (chainIncl_legMap ψ χ)

section left

variable {V W L N : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq L] [DecidableEq N]
  [Fintype L] [Fintype N]

/-- If, after a graph `G` is glued into a graph `E`, every trivalent vertex is joined to a leg
that is left, then already in `G` every trivalent vertex is joined to a leg of `G`. -/
theorem exists_linked_left_of_glue_sum (G : Diagram V L) (E : Diagram W N) (φ : L ↪ N)
    (h : (G.sum E).GlueValid (matching φ))
    (hl : ∀ v : V ⊕ W, ∃ l, ((G.sum E).glue (matching φ) h).Linked (Sum.inl v) (Sum.inr l)) :
    ∀ v : V, ∃ l : L, G.Linked (Sum.inl v) (Sum.inr l) := by
  intro v
  obtain ⟨l, hvl⟩ := hl (Sum.inl v)
  -- along a chain of edges of the glued graph that starts at `v`, either a leg of `G` has
  -- been reached inside `G`, or the chain is still at a vertex of `G` reached inside `G`
  have key : ∀ b, ((G.sum E).glue (matching φ) h).Linked (Sum.inl (Sum.inl v)) b →
      (∃ n : L, G.Linked (Sum.inl v) (Sum.inr n)) ∨
        ∃ v' : V, b = Sum.inl (Sum.inl v') ∧ G.Linked (Sum.inl v) (Sum.inl v') := by
    intro b hb
    induction hb with
    | refl => exact Or.inr ⟨v, rfl, Linked.refl G _⟩
    | tail _ hbc ih =>
      rcases ih with ih | ⟨v', rfl, hv'⟩
      · exact Or.inl ih
      · obtain ⟨x, hx, rfl⟩ := hbc
        rcases x with ⟨u, i⟩ | l'
        · obtain rfl : u = Sum.inl v' := Sum.inl_injective hx
          have hpair := glueIncl_glue_pair (G.sum E) h (Sum.inl (Sum.inl v', i))
          have hp : (G.sum E).pair (Sum.inl (Sum.inl v', i)) =
              sumEquiv V W L N (Sum.inl (G.pair (Sum.inl (v', i)))) :=
            sum_pair_inl G E (Sum.inl (v', i))
          have hlink := G.linked_pair (Sum.inl (v', i))
          rcases hq : G.pair (Sum.inl (v', i)) with ⟨v'', i'⟩ | n
          · -- the edge ends at a vertex of `G`: the chain of glued edges stops there
            rw [hq] at hp hlink
            have hend : (G.sum E).glueEnd (matching φ)
                (glueIncl (matching φ) (Sum.inl (Sum.inl v', i))) = Sum.inl (Sum.inl v'', i') := by
              show (G.sum E).chase (matching φ) _ ((G.sum E).pair (Sum.inl (Sum.inl v', i))) = _
              rw [hp]
              exact chase_of_fixed _ _ _ rfl
            rw [hend] at hpair
            have hx' : ((G.sum E).glue (matching φ) h).pair (Sum.inl (Sum.inl v', i)) =
                Sum.inl (Sum.inl v'', i') := glueIncl_injective (matching φ) hpair
            rw [hx']
            exact Or.inr ⟨v'', rfl, hv'.trans hlink⟩
          · -- the edge ends at a leg of `G`
            rw [hq] at hlink
            exact Or.inl ⟨n, hv'.trans hlink⟩
        · exact absurd hx (by simp [vertexOf])
  rcases key _ hvl with h1 | ⟨v', hv', -⟩
  · exact h1
  · exact absurd hv' (by simp)

end left

end Diagram

end Jacobi
