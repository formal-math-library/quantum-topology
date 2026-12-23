/-
The structure sheaf and the quasi-coherent modules on the points of the character stack.
-/
import Canon.Lemmas.Links3.Proofs.CharacterVariety.RepresentationPrestack
import Canon.Published3.CharacterStack.StructureSheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward

/-!
# The structure sheaf of the character stack

The proofs have a structure presheaf and quasi-coherent modules on the trivialised points of the
character stack.  These points are the official quotient prestack of the representation functor, and
the two notions are the official ones for it.

## Main results

* `Published3.Links.StructureSheaf.structurePresheaf_eq`: the structure sheaf.
* `Published3.Links.StructureSheaf.isQuasicoherentOnCharacterStack_iff`, `isQuasicoherent_iff`: the
  quasi-coherent modules, for every module over the one structure sheaf and over the other.
-/

open CategoryTheory Opposite

universe u

namespace Published3.Links.StructureSheaf

open RepresentationPrestack (equivalence)

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (Γ : Type u) [Group Γ]

/-- **The structure presheaf of the proofs** is the official structure sheaf of the quotient
prestack of the representation functor. -/
theorem structurePresheaf_eq : Canon.CharacterStackPoint.structurePresheaf G Γ =
    (equivalence G Γ).functor.op.op ⋙ structureSheaf (representationPrestack G Γ) :=
  rfl

variable {G Γ}

/-- **A module over the structure sheaf** of the quotient prestack is quasi-coherent exactly when it
is so in the proofs. -/
theorem isQuasicoherentOnCharacterStack_iff
    (M : PresheafOfModules.{u} (structureSheaf (representationPrestack G Γ))) :
    Canon.isQuasicoherentOnCharacterStack G Γ
      ((PresheafOfModules.pushforward₀ (equivalence G Γ).functor.op _).obj M) ↔
        IsQuasicoherent M :=
  ⟨fun h _ _ φ => h ((equivalence G Γ).inverse.map φ),
    fun h _ _ f => h ((equivalence G Γ).functor.map f)⟩

/-- **A module over the structure presheaf of the proofs** is quasi-coherent in their sense exactly
when it is so as a module over the structure sheaf of the quotient prestack. -/
theorem isQuasicoherent_iff
    (N : PresheafOfModules.{u} (Canon.CharacterStackPoint.structurePresheaf G Γ)) :
    IsQuasicoherent (𝒳 := representationPrestack G Γ)
        ((PresheafOfModules.pushforward₀ (equivalence G Γ).inverse.op _).obj N) ↔
      Canon.isQuasicoherentOnCharacterStack G Γ N :=
  ⟨fun h _ _ φ => h ((equivalence G Γ).functor.map φ),
    fun h _ _ f => h ((equivalence G Γ).inverse.map f)⟩

end Published3.Links.StructureSheaf
