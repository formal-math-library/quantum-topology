import Canon.Lemmas.FurtherTheory.EquivariantResolution.Comparison
import Canon.Lemmas.FurtherNotions.EquivariantSplit

/-!
# Equivariant matrix factorizations as modules with total differentials

## Main results

* `MatrixFactorization.EquivariantHomotopyCategory.exists_equivalence_resolved`: the homotopy
  category of equivariant matrix factorizations with finite-dimensional representations is that of
  the total differentials on free resolutions.
-/

noncomputable section

open CategoryTheory FurtherTheory.EquivariantResolution FurtherTheory.EquivariantSplitting
open FurtherNotions.EquivariantSplit

namespace MatrixFactorization.EquivariantHomotopyCategory

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

/-- The total differential `D + d_ce + ∂` of an equivariant matrix factorization on the free
resolution `CE ⊗ M`. -/
def resolved {F : S.ring} {graded split : Bool} (X : EquivariantFactorization S F.1 graded split) :
    ResolvedFactorization S F graded :=
  ofFactorization { X with diff_of_copy_ne := nofun }

/-- **Equivariant matrix factorizations up to homotopy.**  The objects are the modules `M`, with a
finite-dimensional representation, with the total differentials `D + d_ce + ∂` on the free
resolutions `CE ⊗ M`, where `∂` is a sum of corrections for the single copies of `𝔫` if `split`.
The morphisms are the homotopy classes of all `U(𝔫^ℓ)`-linear maps of the resolutions that commute
with the total differentials. -/
theorem exists_equivalence_resolved (F : S.ring) (graded split : Bool) :
    ∃ E : EquivariantHomotopyCategory S F.1 graded split ≌ ObjectProperty.FullSubcategory
        fun Y : CategoryTheory.Quotient (@ResolvedFactorization.homotopic _ _ _ _ _ S graded F) =>
          ∃ X : EquivariantFactorization S F.1 graded split,
            Module.Finite ℂ X.carrier ∧ Y.as = resolved X,
      ∀ X, (E.functor.obj X).obj.as = resolved X.obj.as := by
  let D := CategoryTheory.Quotient
    (ResolvedFactorization.homotopic (S := S) (F := F) (graded := graded))
  let P : ObjectProperty (LargeHomotopyCategory S F.1 graded split) := fun X =>
    Module.Finite ℂ X.as.carrier
  let Q : ObjectProperty D := fun Y => ∃ X : EquivariantFactorization S F.1 graded split,
    Module.Finite ℂ X.carrier ∧ Y.as = resolved X
  obtain ⟨T, hT, h⟩ : ∃ T : LargeHomotopyCategory S F.1 graded split ⥤ D, T.IsEquivalence ∧
      ∀ X, (T.obj X).as = resolved X.as := by
    have := isEquivalence_toResolvedHomotopy S F graded
    cases split
    · exact ⟨toResolvedHomotopy S F graded, this, fun _ => rfl⟩
    · have := isEquivalence_split S F.1 graded
      exact ⟨unsplitHomotopy S F.1 graded ⋙ toResolvedHomotopy S F graded, inferInstance,
        fun _ => rfl⟩
  let T' : P.FullSubcategory ⥤ Q.FullSubcategory :=
    Q.lift (P.ι ⋙ T) fun X => ⟨X.obj.as, X.property, h X.obj⟩
  have : T'.IsEquivalence := by
    refine ⟨.of_comp_iso (Q.liftCompιIso _ _), .of_comp_faithful_iso (Q.liftCompιIso _ _),
      ⟨fun ⟨Y, X, hX, hY⟩ => ⟨⟨⟨X⟩, hX⟩, ⟨Q.isoMk ?_⟩⟩⟩⟩
    exact (CategoryTheory.Quotient.functor _).mapIso (eqToIso ((h ⟨X⟩).trans hY.symm))
  exact ⟨T'.asEquivalence, fun X => h X.obj⟩

end MatrixFactorization.EquivariantHomotopyCategory
