import Canon.HigherCat.CompleteSegalSpace

/-!
# The map from the objects of a simplicial space to its invertible arrows

The map `HigherCat.toInvSpace X` from level `0` of a simplicial space `X` to the space of
invertible arrows is the degeneracy map `X_0 ⟶ X_1` with its target restricted. It is the only
map through which the degeneracy map factors, so completeness of a Segal space can be tested on
any factorisation of the degeneracy map through the space of invertible arrows.

## Main results

* `HigherCat.toInvSpace_ι`: the map followed by the inclusion is the degeneracy map.
* `HigherCat.eq_toInvSpace_of_comp_ι`: uniqueness of the factorisation.
* `HigherCat.isCompleteSegalSpace_iff_exists`: completeness through any factorisation.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable (X : SimplicialObject SSet.{u})

/-- The map from level `0` to the space of invertible arrows, followed by the inclusion of the
space of invertible arrows into level `1`, is the degeneracy map. -/
@[reassoc]
theorem toInvSpace_ι : toInvSpace X ≫ (invSpace X).ι = X.σ 0 :=
  SSet.Subcomplex.lift_ι _ _

/-- On simplices, the map from level `0` to the space of invertible arrows is the degeneracy
map. -/
theorem toInvSpace_app_coe (n : SimplexCategoryᵒᵖ) (s : (X _⦋0⦌).obj n) :
    (((toInvSpace X).app n s : (invSpace X).obj n) : (X _⦋1⦌).obj n) = (X.σ 0).app n s :=
  rfl

variable {X}

/-- A map from level `0` to the space of invertible arrows which, followed by the inclusion
into level `1`, is the degeneracy map, is the map `toInvSpace X`. -/
theorem eq_toInvSpace_of_comp_ι {φ : X _⦋0⦌ ⟶ (invSpace X : SSet.{u})}
    (h : φ ≫ (invSpace X).ι = X.σ 0) : φ = toInvSpace X :=
  (cancel_mono (invSpace X).ι).1 (h.trans (toInvSpace_ι X).symm)

variable (X)

/-- A simplicial space is a complete Segal space exactly when it is a Segal space and the
degeneracy map `X_0 ⟶ X_1` factors through the space of invertible arrows by a weak homotopy
equivalence: such a factorisation is unique, and it always exists. -/
theorem isCompleteSegalSpace_iff_exists :
    IsCompleteSegalSpace X ↔ IsSegalSpace X ∧
      ∃ φ : X _⦋0⦌ ⟶ (invSpace X : SSet.{u}),
        φ ≫ (invSpace X).ι = X.σ 0 ∧ IsWeakEquivalence φ :=
  ⟨fun h => ⟨h.1, toInvSpace X, toInvSpace_ι X, h.2⟩, fun ⟨h, _, hφ, hw⟩ =>
    ⟨h, eq_toInvSpace_of_comp_ι hφ ▸ hw⟩⟩

variable {X}

/-- A Segal space whose degeneracy map `X_0 ⟶ X_1` factors through the space of invertible
arrows by a weak homotopy equivalence is complete. -/
theorem IsCompleteSegalSpace.of_comp_ι (h : IsSegalSpace X)
    {φ : X _⦋0⦌ ⟶ (invSpace X : SSet.{u})} (hφ : φ ≫ (invSpace X).ι = X.σ 0)
    (hw : IsWeakEquivalence φ) : IsCompleteSegalSpace X :=
  (isCompleteSegalSpace_iff_exists X).2 ⟨h, φ, hφ, hw⟩

/-- In a complete Segal space the degeneracy map `X_0 ⟶ X_1` factors through the space of
invertible arrows by a weak homotopy equivalence. -/
theorem IsCompleteSegalSpace.exists_comp_ι (h : IsCompleteSegalSpace X) :
    ∃ φ : X _⦋0⦌ ⟶ (invSpace X : SSet.{u}),
      φ ≫ (invSpace X).ι = X.σ 0 ∧ IsWeakEquivalence φ :=
  ((isCompleteSegalSpace_iff_exists X).1 h).2

end HigherCat
