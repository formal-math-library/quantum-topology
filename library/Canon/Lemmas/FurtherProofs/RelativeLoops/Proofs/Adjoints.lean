import Canon.Lemmas.CobordismLow.DimensionOne.BarArrows
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.HomAdjoints
import Canon.Lemmas.FurtherProofs.RelativeLoops.Vertices

/-!
# Adjoints for the arrows between two families of objects

Every cell of the arrows between two families of objects is a cell of the arrows between the two
objects over one vertex of the source of the families. Its adjoints there are adjoints.

## Main results

* `FurtherProofs.RelativeLoops.hasAdjoints_arrowsOver`: the arrows between two families of objects
  of a complete fold Segal space with adjoints have adjoints.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace FurtherProofs.RelativeLoops

open HigherCat NUpleSimplicialSpace

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {S : SSet.{u}}

/-- The arrows between two families of objects of a complete fold Segal space with adjoints have
adjoints. -/
theorem hasAdjoints_arrowsOver (hX : IsCompleteNFoldSegal X) (hA : HasAdjoints X)
    (σ τ : S ⟶ X.obj (op (zeroIndex (n + 1)))) : HasAdjoints (arrowsOver σ τ) := by
  intro j hj hjn v
  obtain ⟨s, u, rfl⟩ := exists_fibreHom_app_eq σ τ _ v
  obtain ⟨⟨l, hl⟩, r, hr⟩ :=
    admitsAdjoints_arrows hX hj hjn (hA (j + 1) (by omega) (by omega)) _ _ u
  let F := Bridge.cellsMap j (fibreHom σ τ s rfl rfl)
  exact ⟨⟨_, CobordismLow.DualLink.isAdjointPair_map F hl⟩,
    _, CobordismLow.DualLink.isAdjointPair_map F hr⟩

end FurtherProofs.RelativeLoops
