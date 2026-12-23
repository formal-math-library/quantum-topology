/-
The Kac–Moody 2-category with bubbles of degree zero equal to one.
-/
import Canon.Lemmas.Checks.KacMoody.CautisLaudaRelations

/-!
# The Kac–Moody 2-category with bubbles of degree zero equal to one

The 2-category `KacMoody.U` has bubbles of degree zero equal to given units.  Webster, and Cautis
and Lauda before him, set them equal to `1` and let the scalars of the relations depend on the
colours.  This gives an isomorphic 2-category with the same weights, words and generating diagrams.
-/

universe u v w

open CategoryTheory PresentedBicategory Checks.CautisLauda

noncomputable section

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {t : I → I → kˣ}

/-- **The 2-category `KacMoody.U` by the relations of Webster.** Let `t i j` be the leading
coefficient of `Q i j`, and `1` for `i = j`.  For all bubble parameters `c` the 2-category is
isomorphic to the one of the same diagrams in which bubbles of degree zero are `1` and crossings of
strands of different colours and directions cancel with the scalar `t`.  The isomorphism is the
identity on weights and words, and it takes generating diagrams to their multiples by units. -/
theorem exists_isIsomorphism_bubbles_eq_one (ht₁ : ∀ i, t i i = 1)
    (ht : ∀ i j, i ≠ j → (Q i j).coeff (Finsupp.single 0 (-h i (α j)).toNat) = (t i j : k))
    (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)] :
    ∃ F : StrictPseudofunctor (U k α h Q c) (Cat α h Q t), F.IsIsomorphism ∧
      (∀ a, (F.obj a).as = a.as) ∧ (∀ {a b : U k α h Q c} (f : a ⟶ b), (F.map f).1 = f.1) ∧
      ∀ g : Gen I X (LeftGen I X), ∃ r : kˣ, ∀ {a b : U k α h Q c} (x y : a ⟶ b) hg,
        ∃ hg', F.map₂ (cell x y (FreeAlgebra.ι k ([], g, [])) hg) =
          (r : k) • cell (F.map x) (F.map y) (FreeAlgebra.ι k ([], g, [])) hg' := by
  refine ⟨functor ht₁ ht, isIsomorphism_functor ht₁ ht, fun _ => rfl, fun _ => rfl, fun g =>
    ⟨bubbleScale c 1 g, fun x y hg => ⟨hg, ?_⟩⟩⟩
  refine (substFunctor_map₂_cell _ _ _ x y hg).trans ?_
  have e : subst (scaled (bubbleScale c 1)) (FreeAlgebra.ι k ([], g, [])) =
      (bubbleScale c 1 g : k) • FreeAlgebra.ι k (([] : List (Letter I)), g, []) := by
    simp [scaled]
  simp only [e]
  rfl

end KacMoody
