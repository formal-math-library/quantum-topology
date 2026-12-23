import Canon.Lemmas.Links3.Proofs.CharacterVariety.EquivariantModule

/-!
# Maps of equivariant modules

A map of equivariant modules of the proofs is a linear map that commutes with the points of the
group and with the functions on homomorphisms.  An official one commutes with the coactions and with
the functions.

## Main results

* `Published3.Links.EquivariantModules.exists_hom_iff`: the two conditions on a linear map agree.
-/

namespace Published3.Links.EquivariantModules

open CategoryTheory

universe u

variable {k H Γ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Group Γ]

/-- A linear map is a map of equivariant modules in the sense of the proofs exactly when it is one
officially. -/
theorem exists_hom_iff {V W : Canon.EquivariantModule k H Γ} (f : V.rep.module → W.rep.module) :
    (∃ φ : Canon.EquivariantModule.Hom V W, ⇑φ.hom.hom = f) ↔
      ∃ ψ : (toOfficial V : EquivariantModule (conjugation k H Γ)) ⟶ toOfficial W,
        ⇑ψ.toLinearMap = f := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨(functor k H Γ).map φ, rfl⟩
  · rintro ⟨ψ, rfl⟩
    have : (functor k H Γ).Full := inferInstanceAs (equivalence k H Γ).functor.Full
    obtain ⟨φ, rfl⟩ := (functor k H Γ).map_surjective ψ
    exact ⟨φ, rfl⟩

end Published3.Links.EquivariantModules
