import Canon.Lemmas.Jacobi.GlueFuse
import Canon.Lemmas.Jacobi.JoinEmb

/-!
# Gluing a graph into a part of a larger graph

Let a graph `H` sit inside a graph `H'`, its edges being edges of `H'`. Gluing the legs of a graph
`G` to legs of `H` is then the same inside `H` and inside `H'`: the chains of glued edges stay
inside `G` and `H`, and the rest of `H'` is not touched. This is the graph part of the fact that
the diagrammatic differential operators act on a product of two diagrams through one factor when
the other has no legs of the colour.

## Main definitions

* `Jacobi.Diagram.subIncl eV eL`: the half-edges of `G ⊔ H` as half-edges of `G ⊔ H'`.

## Main results

* `Jacobi.Diagram.glueEnd_subIncl`: chains of glued edges of `G ⊔ H` are chains of `G ⊔ H'`.
* `Jacobi.Diagram.glueProper_sub_iff`: no closed circle arises in `G ⊔ H'` exactly when none
  arises in `G ⊔ H`.
* `Jacobi.Diagram.glueEnd_sumEquiv_inr_of_fixed`: an edge of `H'` that ends at a half-edge which
  is not glued is an edge of the glued graph.
-/

namespace Jacobi

namespace Diagram

variable {V W W' L M M' : Type*}

/-- The half-edges of the disjoint union of a graph with a graph `H`, as half-edges of its
disjoint union with a graph `H'` that contains `H`: the vertices of `H` go to vertices of `H'`
by `eV` and its legs to legs of `H'` by `eL`. -/
def subIncl (eV : W → W') (eL : M → M') :
    HalfEdge (V ⊕ W) (L ⊕ M) → HalfEdge (V ⊕ W') (L ⊕ M') :=
  Sum.map (Prod.map (Sum.map id eV) id) (Sum.map id eL)

/-- Distinct half-edges stay distinct in the larger graph. -/
theorem subIncl_injective {eV : W → W'} {eL : M → M'} (hV : Function.Injective eV)
    (hL : Function.Injective eL) :
    Function.Injective (subIncl (V := V) (L := L) eV eL) :=
  ((Function.injective_id.sumMap hV).prodMap Function.injective_id).sumMap
    (Function.injective_id.sumMap hL)

/-- A half-edge of the first summand is the same half-edge in both disjoint unions. -/
theorem subIncl_sumEquiv_inl (eV : W → W') (eL : M → M') (x : HalfEdge V L) :
    subIncl eV eL (sumEquiv V W L M (Sum.inl x)) = sumEquiv V W' L M' (Sum.inl x) := by
  rcases x with ⟨v, i⟩ | l <;> rfl

/-- A half-edge of `H`, seen in the disjoint union with `H'`. -/
theorem subIncl_sumEquiv_inr (eV : W → W') (eL : M → M') (y : HalfEdge W M) :
    subIncl eV eL (sumEquiv V W L M (Sum.inr y))
      = sumEquiv V W' L M' (Sum.inr (Sum.map (Prod.map eV id) eL y)) := by
  rcases y with ⟨v, i⟩ | l <;> rfl

section pair

variable (G : Diagram V L) (H : Diagram W M) (H' : Diagram W' M') (eV : W → W') (eL : M → M')
  (hpair : ∀ y, H'.pair (Sum.map (Prod.map eV id) eL y) = Sum.map (Prod.map eV id) eL (H.pair y))

include hpair in
/-- The edges of the disjoint union with `H` are edges of the disjoint union with `H'`. -/
theorem sum_pair_subIncl (x : HalfEdge (V ⊕ W) (L ⊕ M)) :
    (G.sum H').pair (subIncl eV eL x) = subIncl eV eL ((G.sum H).pair x) := by
  obtain ⟨x, rfl⟩ := (sumEquiv V W L M).surjective x
  rcases x with x | y
  · rw [subIncl_sumEquiv_inl, sum_pair_inl, sum_pair_inl, subIncl_sumEquiv_inl]
  · rw [subIncl_sumEquiv_inr, sum_pair_inr, sum_pair_inr, subIncl_sumEquiv_inr, hpair]

end pair

section matching

variable [Fintype L] [DecidableEq M'] (eV : W → W') (eL : M ↪ M')

/-- The legs of `H'` that are not legs of `H` are not glued. -/
theorem matching_trans_inr_of_not_range (φ : L ↪ M) {y : M'} (hy : ∀ m, eL m ≠ y) :
    matching (φ.trans eL) (Sum.inr y) = Sum.inr y :=
  matching_inr_of_not_exists _ fun ⟨l, hl⟩ => hy (φ l) hl

variable [DecidableEq M] (φ : L ↪ M)

/-- The matching that glues the legs of `G` to legs of `H` is the same in `H` and in `H'`. -/
theorem matching_trans_map (x : L ⊕ M) :
    matching (φ.trans eL) (Sum.map id eL x) = Sum.map id eL (matching φ x) := by
  rcases x with l | y
  · rfl
  · by_cases h : ∃ l, φ l = y
    · obtain ⟨l, rfl⟩ := h
      have h1 : matching (φ.trans eL) (Sum.inr (eL (φ l))) = Sum.inl l :=
        matching_inr_apply (φ.trans eL) l
      change matching (φ.trans eL) (Sum.inr (eL (φ l))) = _
      rw [h1, matching_inr_apply]
      rfl
    · have h' : ¬ ∃ l, (φ.trans eL) l = eL y := by
        rintro ⟨l, hl⟩
        exact h ⟨l, eL.injective hl⟩
      change matching (φ.trans eL) (Sum.inr (eL y)) = _
      rw [matching_inr_of_not_exists _ h', matching_inr_of_not_exists _ h]
      rfl

/-- The inclusion of the half-edges commutes with the matchings. -/
theorem legMap_subIncl (x : HalfEdge (V ⊕ W) (L ⊕ M)) :
    legMap (matching (φ.trans eL)) (subIncl eV eL x)
      = subIncl eV eL (legMap (matching φ) x) := by
  rcases x with a | l
  · rfl
  · exact congrArg Sum.inr (matching_trans_map eL φ l)

end matching

section glue

variable [DecidableEq V] [DecidableEq W] [DecidableEq W'] [DecidableEq L] [DecidableEq M]
  [DecidableEq M'] [Fintype L] [Fintype M] [Fintype M'] [Finite V] [Finite W] [Finite W']
  (G : Diagram V L) (H : Diagram W M) (H' : Diagram W' M') {eV : W → W'} (eL : M ↪ M')
  (hV : Function.Injective eV)
  (hpair : ∀ y, H'.pair (Sum.map (Prod.map eV id) eL y) = Sum.map (Prod.map eV id) eL (H.pair y))
  (φ : L ↪ M)

include hV hpair in
/-- The far end of a chain of glued edges is the same in the disjoint union with `H` and in the
disjoint union with `H'`. -/
theorem glueEnd_subIncl {x : HalfEdge (V ⊕ W) (L ⊕ M)} (hx : legMap (matching φ) x = x) :
    (G.sum H').glueEnd (matching (φ.trans eL)) (subIncl eV eL x)
      = subIncl eV eL ((G.sum H).glueEnd (matching φ) x) :=
  glueEnd_embed (G.sum H) (G.sum H') (subIncl eV eL) (subIncl_injective hV eL.injective)
    (sum_pair_subIncl G H H' eV eL hpair) (legMap_subIncl eV eL φ)
    (glueValid_of_involutive _ (matching_matching φ))
    (glueValid_of_involutive _ (matching_matching (φ.trans eL))) hx

omit [Finite V] [Finite W] [Finite W'] in
include hV hpair in
/-- No closed circle arises when `G` is glued into `H'` along legs of `H` exactly when none
arises when `G` is glued into `H`. -/
theorem glueProper_sub_iff :
    (G.sum H').GlueProper (matching (φ.trans eL)) ↔ (G.sum H).GlueProper (matching φ) := by
  refine glueProper_embed_iff (G.sum H) (G.sum H') (subIncl eV eL)
    (subIncl_injective hV eL.injective) (sum_pair_subIncl G H H' eV eL hpair)
    (legMap_subIncl eV eL φ) (Function.Involutive.injective (matching_matching φ))
    (Function.Involutive.injective (matching_matching (φ.trans eL))) fun l' => ?_
  rcases l' with l | y
  · exact Or.inl ⟨Sum.inr (Sum.inl l), rfl⟩
  · by_cases hy : ∃ m, eL m = y
    · obtain ⟨m, rfl⟩ := hy
      exact Or.inl ⟨Sum.inr (Sum.inr m), rfl⟩
    · exact Or.inr (matching_trans_inr_of_not_range eL φ fun m hm => hy ⟨m, hm⟩)

omit [Finite V] [Finite W'] in
/-- An edge of `H'` whose far end is not glued is an edge of the glued graph. -/
theorem glueEnd_sumEquiv_inr_of_fixed (m : L ⊕ M' → L ⊕ M') (y : HalfEdge W' M')
    (hy : legMap m (sumEquiv V W' L M' (Sum.inr (H'.pair y)))
      = sumEquiv V W' L M' (Sum.inr (H'.pair y))) :
    (G.sum H').glueEnd m (sumEquiv V W' L M' (Sum.inr y))
      = sumEquiv V W' L M' (Sum.inr (H'.pair y)) := by
  rw [glueEnd, sum_pair_inr]
  exact chase_of_fixed _ _ _ hy

end glue

end Diagram

end Jacobi
