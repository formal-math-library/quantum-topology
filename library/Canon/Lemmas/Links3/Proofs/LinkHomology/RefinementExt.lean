import Canon.Burnside.SpatialRefinement
import Canon.Lemmas.Burnside.IdentityBoxes

/-!
# Spatial refinements are determined by the sequences of non-identity morphisms

An official spatial refinement assigns little boxes to every sequence of composable morphisms. Those
of the sequences of non-identity morphisms determine all others, and the diagram of wedges of
spheres.

## Main results

* `Published3.Links.Refinements.eq_of_boxes_eq`: two refinements with the same boxes on these
  sequences are equal.
-/

universe v₁ u₁ u

open CategoryTheory Bicategory BoxMap HomotopyCoherentDiagram Burnside

namespace Published3.Links.Refinements

variable {C : Type u₁} [Category.{v₁} C]
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}} {k : ℕ}

/-- Two homotopy coherent diagrams with the same maps are equal. -/
theorem diagram_ext {X : C → Type u} [∀ c, TopologicalSpace (X c)] {base : ∀ c, X c}
    {D D' : HomotopyCoherentDiagram X base}
    (h : ∀ {x y : C} (p : Quiver.Path x y), D.map p = D'.map p) : D = D' := by
  obtain ⟨m, _, _, _, _, _, _, _⟩ := D
  obtain ⟨m', _, _, _, _, _, _, _⟩ := D'
  obtain rfl : @m = @m' := by
    funext x y p
    exact h p
  rfl

/-- Two spatial refinements with the same boxes on all nonempty sequences of non-identity morphisms
are equal. -/
theorem eq_of_boxes_eq {R R' : SpatialRefinement F k}
    (h : ∀ ⦃x y : C⦄ (p : Quiver.Path x y), NoIdentity p → 0 < p.length →
      ∀ t : ℕ → unitInterval, R.boxes p (fun j => t j) = R'.boxes p fun j => t j) : R = R' := by
  have hred : ∀ (S : SpatialRefinement F k) {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval),
      S.boxes p (fun j => t j) =
        relabel (castHom F (composePath_red p)) (S.boxes (red p) fun l => par t p l) :=
    fun S _ _ p t => boxes_eq_red S.boxes (fun q t => S.boxes_id_first q t)
      (fun p q t => S.boxes_id_middle p q t) (fun p t => S.boxes_id_last p t) p t
  have hseq : ∀ {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval), NoIdentity p →
      R.boxes p (fun j => t j) = R'.boxes p fun j => t j := fun p t hp => by
    rcases Nat.eq_zero_or_pos p.length with h0 | h0
    · obtain rfl := Quiver.Path.eq_of_length_zero p h0
      obtain rfl := Quiver.Path.eq_nil_of_length_zero p h0
      rw [R.boxes_nil, R'.boxes_nil]
    · exact h p hp h0 t
  have hboxes : R.boxes = R'.boxes := by
    funext x y p
    refine ContinuousMap.ext fun s => ?_
    have hs : s = fun j : Fin (p.length - 1) => extendSeq s j :=
      (funext fun j => extendSeq_of_lt s j.2).symm
    rw [hs, hred R, hred R', hseq _ _ (noIdentity_red p)]
  have hdiagram : R.diagram = R'.diagram := diagram_ext fun p =>
    ContinuousMap.ext fun ⟨t, a⟩ => by rw [R.map_eq, R'.map_eq, hboxes]
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := R
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := R'
  subst hboxes hdiagram
  rfl

end Published3.Links.Refinements
