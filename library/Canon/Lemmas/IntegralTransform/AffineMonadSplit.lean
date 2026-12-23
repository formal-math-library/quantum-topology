import Canon.Lemmas.IntegralTransform.AffineMonad
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The monad of an affine map with split structure sheaf

Let `F ⊣ G` be a monoidal adjunction satisfying the projection formula, such as pullback and
pushforward along an affine map.  If the unit `𝟙 ⟶ G 𝟙` is the first map of a split short
sequence with quotient `L`, then the unit of the monad is pointwise the first map of a split
short sequence whose quotient is tensoring with `L`, naturally.  For the product with a derived
self-intersection of a point of the line `L` is the shifted unit.

## Main results

* `IntegralTransform.AffineMonad.exists_splitting_unit`
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Limits

noncomputable section

namespace IntegralTransform.AffineMonad

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C} [G.LaxMonoidal] (adj : F ⊣ G) [adj.IsMonoidal]

/-- **The monad of an affine map splits with its structure sheaf.** -/
theorem exists_splitting_unit [∀ B, IsIso (comparison adj B)] {L : C} (p : G.obj (𝟙_ D) ⟶ L)
    (w : ε G ≫ p = 0) (S : (ShortComplex.mk _ _ w).Splitting) :
    ∃ (q : F ⋙ G ⟶ tensorLeft L) (w' : ∀ B, adj.unit.app B ≫ q.app B = 0),
      ∀ B, Nonempty (ShortComplex.mk _ _ (w' B)).Splitting := by
  let q : F ⋙ G ⟶ tensorLeft L :=
    { app := fun B => inv (comparison adj B) ≫ p ▷ B
      naturality := fun B B' g => by
        dsimp
        rw [Category.assoc, ← whisker_exchange, IsIso.eq_inv_comp, ← Category.assoc,
          ← comparison_naturality, Category.assoc, IsIso.hom_inv_id_assoc] }
  have hη (B : C) : adj.unit.app B ≫ inv (comparison adj B) = (λ_ B).inv ≫ ε G ▷ B := by
    rw [IsIso.comp_inv_eq, Category.assoc]
    exact (comparison_unit adj B).symm
  have w' (B : C) : adj.unit.app B ≫ q.app B = 0 := by
    simp [q, reassoc_of% hη B, ← comp_whiskerRight, w]
  refine ⟨q, w', fun B => ?_⟩
  let e : G.obj (𝟙_ D) ⊗ B ≅ G.obj (F.obj B) := asIso (comparison adj B)
  refine ⟨(S.map (tensorRight B)).ofIso
    (ShortComplex.isoMk (λ_ B) e (Iso.refl (L ⊗ B)) ?_ ?_)⟩
  · exact (congrArg ((λ_ B).hom ≫ ·) (comparison_unit adj B).symm).trans
      (Iso.hom_inv_id_assoc _ _)
  · exact (IsIso.hom_inv_id_assoc (comparison adj B) (p ▷ B)).trans (Category.comp_id _).symm

end IntegralTransform.AffineMonad
