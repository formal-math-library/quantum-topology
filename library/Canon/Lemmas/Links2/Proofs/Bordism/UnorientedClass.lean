/-
Classes of unoriented bordisms: the morphisms of the proofs and the official ones.
-/
import Canon.Bordism.Unoriented.Category
import Canon.Lemmas.Links2.Proofs.Bordism.UnorientedComp
import Canon.Other.Proofs.TQFT.UnorientedBordismCategory

/-!
# Classes of unoriented bordisms

The morphism that a bordism represents in the bordism category of the proofs,
`Canon.UnorientedBord.homMk W`, and its official class `Unoriented.BordismB.Hom.mk W` are the same:
the classes of the two sides are in bijection, and the bijection sends the class of a bordism to the
class of the same bordism and keeps composition and identities.

## Main definitions

* `Published2.Links.UnorientedBordism.officialHomEquiv`: the bijection of the classes.

## Main results

* `Published2.Links.UnorientedBordism.officialHomEquiv_homMk`: the class of a bordism of the proofs
  is the official class of the same bordism.
* `Published2.Links.UnorientedBordism.officialHomEquiv_comp`,
  `Published2.Links.UnorientedBordism.officialHomEquiv_id`: composites and identities agree.
-/

open CategoryTheory
open scoped Manifold ContDiff
open Canon (UnorientedBord)
open Canon.UnorientedBord (homMk homMk_surjective)
open Unoriented.BordismB (Hom)
open Unoriented.BordismB.ClosedManifold (ofOther)

noncomputable section

namespace Published2.Links.UnorientedBordism

variable {m : ℕ} {X Y Z : UnorientedBord m}

/-- The morphisms from `X` to `Y` in the bordism category of the proofs are the official classes of
bordisms from `X` to `Y`. -/
def officialHomEquiv : (X ⟶ Y) ≃ Hom (ofOther X.manifold) (ofOther Y.manifold) :=
  Quotient.congr officialEquiv fun _ _ => official_equiv_iff.symm

/-- **Classes of bordisms.**  The morphism which a bordism of the proofs represents is the official
class of the same bordism. -/
theorem officialHomEquiv_homMk (W : Canon.UnorientedBordism X.manifold Y.manifold) :
    officialHomEquiv (homMk W) = Hom.mk (official W) :=
  rfl

/-- The official class of a bordism is the morphism which the same bordism represents in the
proofs. -/
theorem officialHomEquiv_symm_mk
    (W : Unoriented.BordismB (ofOther X.manifold) (ofOther Y.manifold)) :
    officialHomEquiv.symm (Hom.mk W) = homMk (ofOfficial W) :=
  rfl

/-- The bijection of the classes sends composites to composites. -/
theorem officialHomEquiv_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    officialHomEquiv (f ≫ g) = (officialHomEquiv f).comp (officialHomEquiv g) := by
  obtain ⟨W, rfl⟩ := homMk_surjective f
  obtain ⟨W', rfl⟩ := homMk_surjective g
  exact (Hom.comp_eq_of_isComp
    ⟨official W, official W', _, _, _, rfl, rfl, rfl, isGluing_official_comp W W'⟩).symm

/-- The bijection of the classes sends identities to identities. -/
theorem officialHomEquiv_id (X : UnorientedBord m) :
    officialHomEquiv (𝟙 X) = Hom.id (ofOther X.manifold) := by
  have h := officialHomEquiv_comp (officialHomEquiv.symm (Hom.id (ofOther X.manifold))) (𝟙 X)
  rw [Category.comp_id, Equiv.apply_symm_apply, Hom.id_comp] at h
  exact h.symm

end Published2.Links.UnorientedBordism

end
