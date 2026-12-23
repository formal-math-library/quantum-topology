import Canon.Lemmas.FurtherTheory.EquivariantSplitting.Object

/-!
# Split equivariant factorizations

A split equivariant factorization has one correction for each copy of the unipotent radical, a form
in the odd generators of this copy alone.  Up to homotopy every factorization is split, since it is
isomorphic to one without corrections.

## Main definitions

* `FurtherNotions.EquivariantSplit.unsplit`: forgetting that a factorization is split.

## Main results

* `FurtherNotions.EquivariantSplit.isEquivalence_split`: the two homotopy categories are equivalent.
-/

noncomputable section

open CategoryTheory MatrixFactorization

namespace FurtherNotions.EquivariantSplit

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} (S : BorelSpace G R₀ n ℓ)
  (F : S.Point → ℂ) (graded : Bool)

/-- The functor that forgets that a factorization is split. -/
def unsplit : EquivariantFactorization S F graded ⥤ MixedFactorization S F graded where
  obj X := { X with diff_of_copy_ne := nofun }
  map f := ⟨f.field, f.homogeneous, f.comm⟩

/-- The functor from the homotopy category of split factorizations to that of all factorizations. -/
def unsplitHomotopy :
    LargeHomotopyCategory S F graded ⥤ LargeHomotopyCategory S F graded (split := false) :=
  CategoryTheory.Quotient.lift _ (unsplit S F graded ⋙ CategoryTheory.Quotient.functor _)
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ h

open FurtherTheory.EquivariantSplitting in
/-- The homotopy category of the split factorizations is equivalent to the homotopy category of all
equivariant factorizations. -/
theorem isEquivalence_split : (unsplitHomotopy S F graded).IsEquivalence where
  faithful := ⟨fun {X Y} f g h => by
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
    obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective g
    exact CategoryTheory.Quotient.sound _ ((CategoryTheory.Quotient.functor_map_eq_iff _
      ((unsplit S F graded).map f) ((unsplit S F graded).map g)).1 h)⟩
  full := ⟨fun {X Y} f => by
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
    exact ⟨(CategoryTheory.Quotient.functor _).map ⟨f.field, f.homogeneous, f.comm⟩, rfl⟩⟩
  essSurj := ⟨fun X => ⟨(CategoryTheory.Quotient.functor _).obj { strictObject X.as with
    diff_of_copy_ne := fun _ _ ⟨_, ha, _⟩ => Forms.single_apply_ne (Finset.ne_empty_of_mem ha) _ },
      ⟨@asIso _ _ _ _ _ (isIso_fromStrict X.as)⟩⟩⟩

end FurtherNotions.EquivariantSplit
