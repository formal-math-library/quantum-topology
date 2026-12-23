/-
The quiver Hecke relations hold between thin ladders of two colours.
-/
import Canon.Lemmas.FoamCategories.Bending.ThinAction
import Canon.Lemmas.FoamCategories.Bending.ThinBraids
import Canon.Lemmas.FoamCategories.Bending.ThinMixed
import Canon.Lemmas.FoamCategories.Bending.ThinSameColour

/-!
# The relations between thin ladders

The quiver Hecke relations for the quiver with one arrow from `0` to `1` hold for the foams of
thin ladders: the matrix has `Q 0 1 = v - u` and `Q 1 0 = u - v`.

* `FoamCat.thinFoam_halfRel`: the relations.
-/

universe u

open PresentedBicategory KacMoody MvPolynomial

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L R : List ℕ}

/-- **The quiver Hecke relations of two colours** hold for the foams of thin ladders. -/
theorem thinFoam_halfRel {Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k}
    (hQ : Q 0 1 = X 1 - X 0) (hQ' : Q 1 0 = X 0 - X 1) :
    ThinRelationsHold k n L R Q := by
  intro a x y ρ hρ _ h
  rcases hρ with ⟨s, t, hst, rfl, rfl, rfl⟩ | ⟨s, rfl, rfl, rfl⟩ | ⟨s, t, hst, rfl, rfl, rfl⟩ |
    ⟨s, t, hst, rfl, rfl, rfl⟩ | ⟨s, rfl, rfl, rfl⟩ | ⟨s, rfl, rfl, rfl⟩ |
    ⟨s, t, u, hstu, rfl, rfl, rfl⟩ | ⟨s, t, hst, rfl, rfl, rfl⟩
  · rcases (show s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [thinFoam_double hQ h, thinFoam_double' hQ' h]
  · exact thinFoam_square s h
  · exact (thinFoam_dotSlide hst h).1
  · exact (thinFoam_dotSlide hst h).2
  · exact thinFoam_slide s h
  · exact thinFoam_slide' s h
  · rcases (show (s = t ∧ t = u) ∨ (s = 0 ∧ t = 0 ∧ u = 1) ∨ (s = 1 ∧ t = 0 ∧ u = 0) ∨
        (s = 1 ∧ t = 1 ∧ u = 0) ∨ (s = 0 ∧ t = 1 ∧ u = 1) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    exacts [thinFoam_braid_same _ h, thinFoam_braid_zero_zero_one h,
      thinFoam_braid_one_zero_zero h, thinFoam_braid_one_one_zero h,
      thinFoam_braid_zero_one_one h]
  · rcases (show s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [thinFoam_braid_zero_one_zero hQ h, thinFoam_braid_one_zero_one hQ' h]

end FoamCat
