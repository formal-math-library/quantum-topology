import Canon.Lemmas.InfinityCat.Proofs.FilteredCommasCofinal
import Canon.Lemmas.InfinityCat.Proofs.TerminalColimit
import Canon.Lemmas.SSet.FilteredNerveHomotopy
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Final functors on filtered categories

A final functor on a filtered category has a cofinal nerve, since its commas are filtered.  So the
indices under one index of a filtered category give the same colimits.

## Main results

* `FurtherNotions.LocallyFiniteScheme.isCofinal_nerveMap_of_final`
* `FurtherNotions.LocallyFiniteScheme.isCofinal_nerveMap_tail`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet

noncomputable section

namespace FurtherNotions.LocallyFiniteScheme

/-- **A final functor on a filtered category has a cofinal nerve.** -/
theorem isCofinal_nerveMap_of_final {I J : Type w} [SmallCategory I] [SmallCategory J]
    [IsFiltered I] (F : I ⥤ J) [F.Final] : InfinityCat.IsCofinal (nerveMap F) :=
  InfinityCat.isCofinal_nerveMap_of_isContractible.{w, w} F fun d => by
    have := (Functor.final_iff_isFiltered_structuredArrow F).1 inferInstance d
    refine isContractible_of_finite_eqvGen_homotopy fun A _ s => ?_
    obtain ⟨v, H, h₀, h₁⟩ := exists_homotopy_const_nerve_of_isFiltered A s
    exact ⟨v, .rel _ _ ⟨RelativeMorphism.Homotopy.mk H h₀ h₁
      (by ext k ⟨⟨x, hx⟩, _⟩; exact False.elim hx)⟩⟩

variable {J : Type u} [SmallCategory J]

/-- The indices under one index, as a lifted functor. -/
def tail (j : J) : AsSmall.{u + 1} (Under j) ⥤ AsSmall.{u + 1} J :=
  AsSmall.down ⋙ Under.forget j ⋙ AsSmall.up

/-- The first of the indices under one index. -/
def tailVertex (j : J) : (nerve (AsSmall.{u + 1} (Under j))) _⦋0⦌ :=
  nerveEquiv.symm (AsSmall.up.obj (Under.mk (𝟙 j)))

/-- The first of the indices under an index lies over it. -/
theorem nerveMap_tail_tailVertex (j : J) :
    (nerveMap (tail j)).app _ (tailVertex j) = nerveEquiv.symm (AsSmall.up.obj j) :=
  nerveEquiv.injective rfl

/-- The first of the indices under one index is strongly initial. -/
theorem isStronglyInitial_tailVertex (j : J) : InfinityCat.IsStronglyInitial (tailVertex j) := by
  have : (AsSmall.up.{u, u, u + 1} (C := Under j)).IsEquivalence :=
    inferInstanceAs (AsSmall.equiv.{u, u, u + 1} (C := Under j)).functor.IsEquivalence
  have h : IsInitial (AsSmall.up.{u, u, u + 1}.obj (Under.mk (𝟙 j))) :=
    IsInitial.isInitialObj AsSmall.up.{u, u, u + 1} _ Under.mkIdInitial
  exact fun n σ hσ => InfinityCat.nerve_boundary_extension_of_isInitial h n σ hσ

/-- For a filtered category the indices under one index are cofinal. -/
theorem isCofinal_nerveMap_tail [IsFiltered J] (j : J) :
    InfinityCat.IsCofinal (nerveMap (tail j)) := by
  have : IsFiltered (AsSmall.{u + 1} (Under j)) :=
    IsFiltered.of_equivalence (AsSmall.equiv.{u, u, u + 1} (C := Under j))
  have h₁ : (AsSmall.down.{u, u, u + 1} (C := Under j)).Final :=
    inferInstanceAs (AsSmall.equiv.{u, u, u + 1} (C := Under j)).inverse.Final
  have h₂ : (AsSmall.up.{u, u, u + 1} (C := J)).Final :=
    inferInstanceAs (AsSmall.equiv.{u, u, u + 1} (C := J)).functor.Final
  have : (tail j).Final := by
    unfold tail
    infer_instance
  exact isCofinal_nerveMap_of_final _

/-- For a filtered category each index maps to one under a given index. -/
theorem exists_edge_tail [IsFiltered J] (j : J) (v : (nerve (AsSmall.{u + 1} J)) _⦋0⦌) :
    ∃ w, Nonempty (SSet.Edge v ((nerveMap (tail j)).app _ w)) := by
  obtain ⟨⟨i⟩, rfl⟩ := nerveEquiv.symm.surjective v
  refine ⟨nerveEquiv.symm (AsSmall.up.obj (Under.mk (IsFiltered.rightToMax i j))), ⟨?_⟩⟩
  exact (nerve.edgeMk (AsSmall.up.map (IsFiltered.leftToMax i j))).ofEq rfl
    (nerveEquiv.injective rfl)

end FurtherNotions.LocallyFiniteScheme
