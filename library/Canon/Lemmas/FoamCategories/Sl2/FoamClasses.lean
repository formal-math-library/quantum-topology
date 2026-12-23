/-
The classes of combinations of sl2 foams.
-/
import Canon.FoamCategories.Sl2.SkewHoweRepresentation
import Canon.Lemmas.FurtherTheory.Sl2Foam.Faithful

/-!
# The classes of combinations of `sl_2` foams

Every 2-morphism between two ladders is the class of a combination of foams.  Two combinations have
the same class exactly when they differ by isotopies and by the local relations of the list.

## Main results

* `FoamCat.Sl2.FoamDiagrams.exists_eq_foam`
* `FoamCat.Sl2.FoamDiagrams.foam_eq_foam_iff`
-/

open CategoryTheory PresentedBicategory

namespace FoamCat.Sl2

variable {m : ℕ} {a b : FoamDiagrams m} {f g : a ⟶ b} {ρ σ : Cell m}

/-- **Every 2-morphism between two ladders is the class of a combination of foams.** -/
theorem FoamDiagrams.exists_eq_foam (η : f ⟶ g) :
    ∃ ρ ∈ foamCells a.as f.1 g.1, η = FoamDiagrams.foam f g ρ := by
  obtain ⟨ρ, hρ, h⟩ := exists_cell η
  exact ⟨ρ, hρ, h.trans (dif_pos hρ).symm⟩

/-- **Two combinations of foams have the same class exactly when they differ by isotopies and local
relations**: their difference is a consequence of isotopies, of the ten local relations of the list
and of the vanishing of the zero object. -/
theorem FoamDiagrams.foam_eq_foam_iff (hρ : ρ ∈ foamCells a.as f.1 g.1)
    (hσ : σ ∈ foamCells a.as f.1 g.1) :
    FoamDiagrams.foam f g ρ = FoamDiagrams.foam f g σ ↔
      ρ - σ ∈ ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod listedRelations a.as f.1 g.1 := by
  rw [FurtherTheory.Sl2Foam.ideal_listedRelations]
  exact (iff_of_eq (congrArg₂ (· = ·) (dif_pos hρ) (dif_pos hσ))).trans cell_eq_cell_iff

end FoamCat.Sl2
