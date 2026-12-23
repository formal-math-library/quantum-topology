import Canon.Lemmas.IntegralTransform.Surface.Components
import Canon.Lemmas.IntegralTransform.Surface.Diagram
import Canon.Lemmas.IntegralTransform.Surface.Proofs.PieceFamilies
import Canon.Lemmas.IntegralTransform.Surface.Proofs.PieceGluing

/-!
# The properties of the diagram of a cut family of bordisms

In the diagram of spaces of a simplex of the bordism category the maps in the directions of the
simplex are weak equivalences, adjacent intervals of cuts give homotopy pushout squares and
disjoint sets of entries give homotopy coproducts.  These are the properties that make the
diagram a family of composable cospans and the assignment symmetric monoidal.

## Main results

* `IntegralTransform.Surface.isWeakEquivalence_piecesFunctor_map`
* `IntegralTransform.Surface.isWeakEquivalence_desc_disjoint`
-/

open CategoryTheory Limits HigherBord Set
open scoped Simplicial

noncomputable section

namespace IntegralTransform.Surface

variable {n m l : ℕ} {K : Fin 1 → ℕ}

/-- The maps of the diagram in the directions of the simplex are weak equivalences. -/
theorem isWeakEquivalence_piecesFunctor_map (p : StablePBordTuple n 1 m K l) (S : Set (Fin m))
    (q : CutInterval (K 0)) {a b : Over (⦋l⦌ : SimplexCategory)} (f : a ⟶ b) :
    HigherCat.IsWeakEquivalence
      (TopCat.toSSet.map ((piecesFunctor p S).map ((𝟙 q, f) : (q, a) ⟶ (q, b)))) := by
  have general : ∀ {X : Set (TotalInf 1 b.left.len)} {Y : Set (TotalInf 1 a.left.len)}
      (_ : Y = piece ((p.spatial b.hom.toOrderHom).spatial f.left.toOrderHom) S q.first q.last)
      (_ : X = piece (p.spatial b.hom.toOrderHom) S q.first q.last) (φ : C(↥Y, ↥X))
      (_ : ∀ x, (φ x).1 = TotalInf.map f.left.toOrderHom x.1),
      HigherCat.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom φ)) := by
    rintro X Y rfl rfl φ hφ
    exact isWeakEquivalence_pieceMap _ S q.2 _ φ hφ
  refine general (Y := pieceAt p S (q, a)) (X := pieceAt p S (q, b)) ?_ ?_
    ((piecesFunctor p S).map ((𝟙 q, f) : (q, a) ⟶ (q, b))).hom fun x => rfl
  · have hw : b.hom.toOrderHom ∘ f.left.toOrderHom = a.hom.toOrderHom :=
      congrArg (fun φ : a.left ⟶ ⦋l⦌ => ⇑φ.toOrderHom) (Over.w f)
    rw [← StablePBordTuple.spatial_comp, hw, piece_spatial]
    exact rfl
  · exact (piece_spatial _ _ _ _ _).symm

/-- **Disjoint union.** The piece of a union of disjoint sets of entries is a homotopy coproduct
of their pieces. -/
theorem isWeakEquivalence_desc_disjoint (p : StablePBordTuple n 1 m K l) {S S' : Set (Fin m)}
    (hS : Disjoint S S') {i j : Fin (K 0 + 1)} (h : i ≤ j) {P : SSet.{0}}
    {inl : TopCat.toSSet.obj (TopCat.of (piece p S i j)) ⟶ P}
    {inr : TopCat.toSSet.obj (TopCat.of (piece p S' i j)) ⟶ P}
    (sq : IsPushout (singIncl (inter_subset_left : piece p S i j ∩ piece p S' i j ⊆ piece p S i j))
      (singIncl (inter_subset_right : piece p S i j ∩ piece p S' i j ⊆ piece p S' i j)) inl inr)
    (q : P ⟶ TopCat.toSSet.obj (TopCat.of ↥(piece p S i j ∪ piece p S' i j)))
    (h₁ : inl ≫ q = singIncl subset_union_left) (h₂ : inr ≫ q = singIncl subset_union_right) :
    HigherCat.IsWeakEquivalence q := by
  refine isWeakEquivalence_desc_union (isOpen_piece_preimage_union p hS h) ?_ sq q h₁ h₂
  have h' := isOpen_piece_preimage_union p hS.symm h
  exact h'.preimage (f := fun x : ↥(piece p S i j ∪ piece p S' i j) =>
    (⟨x.1, union_comm (piece p S i j) (piece p S' i j) ▸ x.2⟩ :
      ↥(piece p S' i j ∪ piece p S i j)))
    (continuous_subtype_val.subtype_mk _)

end IntegralTransform.Surface
