import Canon.Lemmas.Bordism.Higher.StripCover
import Canon.Lemmas.IntegralTransform.Surface.Proofs.GoodCoverStacks

/-!
# Mapping stacks out of the pieces of cut bordisms are iterated fibre products

The pieces of a simplex of the bordism category have finite open covers with empty or
contractible intersections.  So a property of prestacks that is invariant under equivalence,
stable under fibre products and true of `X` and `S` is true of all the values of the diagram of
mapping stacks; in this way they are perfect.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Corollary 6.8.

## Main results

* `IntegralTransform.Surface.exists_finite_contractible_cover_piece`
* `IntegralTransform.Surface.prop_surfaceStacks`
-/

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat InfinityCat DerivedGeometry HigherBord
open DerivedGeometry.Prestack Set

noncomputable section

namespace IntegralTransform.Surface

variable {n m l : ℕ} {K : Fin 1 → ℕ}

/-- **Pieces have finite good covers.** -/
theorem exists_finite_contractible_cover_piece (p : StablePBordTuple n 1 m K l)
    (E : Set (Fin m)) {i j : Fin (K 0 + 1)} (h : i ≤ j) :
    ∃ (ι : Type) (_ : Finite ι) (U : ι → Set ↥(piece p E i j)),
      (∀ a, IsOpen (U a)) ∧ ⋃ a, U a = univ ∧
        ∀ s : Set ι, s.Nonempty →
          IsEmpty ↥(⋂ a ∈ s, U a) ∨ ContractibleSpace ↥(⋂ a ∈ s, U a) := by
  obtain ⟨r, ρ, hρ⟩ := exists_simplex_piece p E h
  rw [hρ]
  exact ρ.exists_finite_contractible_cover

variable {k : Type u} [CommRing k] {X S : Prestack k} (f : X ⟶ S)

/-- **The values of the diagram of mapping stacks.** A property of prestacks invariant under
equivalence, stable under fibre products and true of `X` and `S` holds of every mapping stack out
of a piece of a simplex of bordisms. -/
theorem prop_surfaceStacks {P : Prestack k → Prop}
    (hequiv : ∀ {Y Z : Prestack k} (e : Y.obj ⟶ Z.obj),
      IsEquivalenceOver Y.obj.hom Z.obj.hom e.left → (P Y ↔ P Z))
    (hprod : ∀ {Y Z W : Prestack k} (a : Y ⟶ W) (b : Z ⟶ W), P Y → P Z → P W →
      P (fibreProduct a b))
    (hX : P X) (hS : P S) (p : StablePBordTuple n 1 m K l) (E : Set (Fin m))
    (a : (CutInterval (K 0) × Over (⦋l⦌ : SimplexCategory))ᵒᵖ) :
    P ((surfaceStacks f p E).obj a).left := by
  obtain ⟨⟨q, b⟩⟩ := a
  have general : ∀ {D : Set (TotalInf 1 b.left.len)}
      (_ : D = piece (p.spatial b.hom.toOrderHom) E q.first q.last),
      P (mappingStackOver (singular.{u}.obj (TopCat.of D)) f) := by
    rintro D rfl
    obtain ⟨ι, hι, U, hU, hc, hg⟩ :=
      exists_finite_contractible_cover_piece (p.spatial b.hom.toOrderHom) E q.2
    exact prop_mappingStackOver_of_goodCover f hequiv hprod hX hS _ U hU hc hg
  exact general (piece_spatial _ _ _ _ _).symm

end IntegralTransform.Surface
