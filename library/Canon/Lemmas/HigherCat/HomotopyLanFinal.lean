import Canon.Lemmas.HigherCat.HomotopyLan

/-!
# Homotopy left Kan extensions along homotopy final functors

Let `i : A ⥤ C` and `q : C ⥤ D` be functors of small categories.  The homotopy left Kan extension
along `i ⋙ q` of the restriction of a diagram maps to the homotopy left Kan extension of the diagram
along `q`.  This is a weak equivalence at `d` if a category is homotopy final both in the category
of maps from values of `i ⋙ q` to `d` and in that of maps from values of `q` to `d`.

## Main definitions

* `HigherCat.homotopyLan.pre`: the map between the homotopy left Kan extensions.

## Main results

* `HigherCat.homotopyLan.isWeakEquivalence_pre`
-/

universe u

open CategoryTheory SSet.stdSimplex

namespace HigherCat.homotopyLan

variable {A C D : Type u} [SmallCategory A] [SmallCategory C] [SmallCategory D] (i : A ⥤ C)
  (q : C ⥤ D)

/-- The map from the homotopy left Kan extension of the restriction of a diagram along a functor to
that of the diagram. -/
noncomputable def pre (F : C ⥤ SSet.{u}) :
    (homotopyLan (i ⋙ q)).obj (i ⋙ F) ⟶ (homotopyLan q).obj F where
  app d := homotopyColimit.pre (CostructuredArrow.pre i q d) (CostructuredArrow.proj q d ⋙ F)
  naturality _ _ _ := by
    ext k c
    rfl

variable {i q}

/-- The homotopy left Kan extension of the restriction of a diagram along a functor `i` is weakly
equivalent at `d` to that of the diagram, if a category is homotopy final in both categories of maps
to `d`. -/
theorem isWeakEquivalence_pre (F : C ⥤ SSet.{u}) {d : D} {I : Type u} [SmallCategory I]
    (Φ : I ⥤ CostructuredArrow (i ⋙ q) d)
    (h₁ : ∀ X, IsWeakEquivalence (isTerminalObj₀.from (nerve (StructuredArrow X Φ))))
    (h₂ : ∀ X, IsWeakEquivalence (isTerminalObj₀.from
      (nerve (StructuredArrow X (Φ ⋙ CostructuredArrow.pre i q d))))) :
    IsWeakEquivalence ((pre i q F).app d) :=
  (homotopyColimit.isWeakEquivalence_pre_of_contractible Φ
    (CostructuredArrow.proj (i ⋙ q) d ⋙ i ⋙ F) h₁).of_comp_left
      (homotopyColimit.isWeakEquivalence_pre_of_contractible (Φ ⋙ CostructuredArrow.pre i q d)
        (CostructuredArrow.proj q d ⋙ F) h₂)

end HigherCat.homotopyLan
