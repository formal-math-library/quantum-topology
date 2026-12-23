import Canon.Lemmas.InfinityCat.CoherentIndexed

/-!
# coCartesian edges of coherent nerves, with Kan fibrations out of one object

The criteria for coCartesian edges of coherent nerves in `CoherentRelative` and `CoherentIndexed`
take a simplicial functor all of whose maps on mapping objects are Kan fibrations.  For the edge of
one morphism it is enough that those out of its source are.

## Main results

* `CoherentNerve.isCoCartesianEdge_mapOfEnriched_of_source`.
* `CoherentNerve.isCoCartesianEdge_pairing_of_source`.
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory Opposite SSet HomotopicalAlgebra
  SSet.modelCategoryQuillen

namespace CoherentNerve

section Source

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] (G : EnrichedFunctor SSet.{v} C D)

/-- The edge of a morphism that is strictly coCartesian relative to a simplicial functor is
coCartesian for the map of coherent nerves, if the maps of the functor on the mapping objects out of
the source of the morphism are Kan fibrations. -/
theorem isCoCartesianEdge_mapOfEnriched_of_source {X Y : C}
    (hX : ∀ Z : C, Fibration (G.map X Z)) (e : X ⟶ Y) (he : IsStrictlyCoCartesianRel G e) :
    InfinityCat.IsCoCartesianEdge (mapOfEnriched G)
      ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ e)) := by
  intro n σ₀ τ hτ hedge
  have hzo : (ULift.up (0 : Fin (n + 3)) : ULift.{v} (Fin (n + 3))) < ULift.up 1 :=
    (Fin.zero_lt_one : (0 : Fin (n + 3)) < 1)
  have hot : (ULift.up (1 : Fin (n + 3)) : ULift.{v} (Fin (n + 3))) < ULift.up (Fin.last _) := by
    change (1 : Fin (n + 3)) < Fin.last _
    rw [Fin.lt_def]
    simp
  have key := hornDiagram_app_edge σ₀ (HornDiagram.ofHorn σ₀) (HornDiagram.isFace_ofHorn σ₀) hzo.le
    (ULift.up (Fin.last _)) (hzo.trans hot).ne' (Chains.mem_avoid_of_lt hot _)
  rw [hedge] at key
  have hrel : ∀ t : Σ X Y : C, X ⟶ Y, t = ⟨X, Y, e⟩ →
      (∀ Z : C, Fibration (G.map t.1 Z)) ∧ IsStrictlyCoCartesianRel G t.2.2 := by
    rintro t rfl
    exact ⟨hX, he⟩
  obtain ⟨hfib, hrel⟩ := hrel _ (key.trans
    (congrArg (fun f : X ⟶ Y => (⟨X, Y, f⟩ : Σ X Y : C, X ⟶ Y))
      (underlying_ofOrderFunctor_map_edgePath _ _ _ _)))
  have := hfib (hornObj σ₀ (ULift.up (Fin.last _)))
  obtain ⟨F, hF, hFT⟩ := (HornDiagram.ofHorn σ₀).exists_diagramOver G (z := ULift.up 0)
    (o := ULift.up 1) (t := ULift.up (Fin.last _)) (fun x => Fin.zero_le x.down) hzo
    (fun x hx => Fin.one_le_of_ne_zero (Fin.pos_iff_ne_zero.1 hx)) hot
    (fun x => Fin.le_last x.down) (Diagram.ofBase G σ₀ τ hτ) (map_app_ofHorn G σ₀ τ hτ) hrel
  exact exists_fill_of_diagramOver G σ₀ τ hτ F hF hFT

end Source

variable {C D : Type max u v} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] {F : Type max u v} [Category.{0} F]
  (G : EnrichedFunctor SSet.{v} C D) (H : C ⥤ F) (hH : IsConstantOnEdges H)
  (q : SimplicialNerve C ⟶ SimplicialNerve D ⊗ nerve F)
  (hq : ∀ (d : SimplexCategoryᵒᵖ) (S : (SimplicialNerve C).obj d),
    q.app d S = ((mapOfEnriched G).app d S, toNerveApp hH d.unop.len S))

include hq in
/-- A morphism strictly coCartesian for a pair gives a coCartesian edge over the product, if the
maps of the functor to pairs on the mapping objects out of its source are Kan fibrations. -/
theorem isCoCartesianEdge_pairing_of_source {X Y : C}
    (hX : ∀ Z : C, Fibration ((pairFunctor G H hH).map X Z)) (e : X ⟶ Y)
    (he : IsStrictlyCoCartesianPair G H e) :
    InfinityCat.IsCoCartesianEdge q ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ e)) :=
  InfinityCat.IsCoCartesianEdge.of_isPullback (isPullback_pairing G H hH q hq)
    (isCoCartesianEdge_mapOfEnriched_of_source _ hX e (he.rel G H hH))

end CoherentNerve
