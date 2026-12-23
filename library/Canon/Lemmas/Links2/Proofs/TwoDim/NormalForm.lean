import Canon.Lemmas.Links2.Proofs.TwoDim.Hom
import Canon.Other.Proofs.Lemmas.TQFT.Surface.ClosedNormalForm
import Canon.Published2.TwoDimBordism.NormalForm

/-!
# Connected surfaces in normal form

The proofs build the surface of genus `g` with one outgoing circle from a disc and `g` handles, and
close it with another disc. The equivalence of the bordism category of the proofs with the official
one sends these surfaces to the official normal forms without incoming circles.

## Main results

* `Published2.Links.TwoDim.ε_comp_map_handlesHom`: one outgoing circle.
* `Published2.Links.TwoDim.ε_comp_map_closedSurfaceHom`: the closed surfaces.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

noncomputable section

namespace Published2.Links.TwoDim

open Bordism TwoDimBordism

/-- The disc followed by `g` handles of the proofs is the official one. -/
theorem ε_comp_map_handlesHom_eq (g : ℕ) :
    ε (toOfficial 1) ≫ (toOfficial 1).map (Canon.TQFT.handlesHom g) =
      (BordismB.Hom.mk BordismB.disc ≫ BordismB.handlePow g) ≫ circleIso.hom := by
  induction g with
  | zero =>
    rw [BordismB.handlePow_zero, Category.comp_id]
    exact ε_comp_map_discFromHom
  | succ g ih =>
    rw [Canon.TQFT.handlesHom, Functor.map_comp, reassoc_of% ih, Functor.map_comp,
      reassoc_of% circleIso_comp_map_pantsComulHom, circleIso_comp_map_pantsMulHom,
      BordismB.handlePow_succ, BordismB.handle]
    simp only [Category.assoc]

/-- **Surfaces with one boundary circle.** The disc followed by `g` handles of the proofs is sent to
the normal form with one outgoing circle and genus `g`. -/
theorem ε_comp_map_handlesHom (g : ℕ) :
    ε (toOfficial 1) ≫ (toOfficial 1).map (Canon.TQFT.handlesHom g) =
      normalForm 0 g 1 ≫ (ρ_ BordismB.circle).hom ≫ circleIso.hom := by
  have h {A B C D : BordismB.ClosedOrientedManifold 1} (d : A ⟶ B) (p : B ⟶ B) (i : C ≅ B)
      (q : B ⟶ D) : (d ≫ p) ≫ q = (d ≫ p ≫ i.inv) ≫ i.hom ≫ q := by simp
  exact (ε_comp_map_handlesHom_eq g).trans (h _ _ _ _)

/-- **Closed surfaces.** The closed surface of genus `g` of the proofs is sent to the normal form
without boundary circles and with genus `g`. -/
theorem ε_comp_map_closedSurfaceHom (g : ℕ) :
    ε (toOfficial 1) ≫ (toOfficial 1).map (Canon.TQFT.closedSurfaceHom g) =
      normalForm 0 g 0 ≫ ε (toOfficial 1) := by
  have h {A B C D : BordismB.ClosedOrientedManifold 1} (d : A ⟶ B) (p : B ⟶ B) (c : B ⟶ C)
      (q : C ⟶ D) : d ≫ p ≫ c ≫ q = (d ≫ p ≫ c) ≫ q := by simp
  rw [Canon.TQFT.closedSurfaceHom, Functor.map_comp, reassoc_of% ε_comp_map_handlesHom_eq g,
    circleIso_comp_map_discToHom]
  exact h _ _ _ _

end Published2.Links.TwoDim
