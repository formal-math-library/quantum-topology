/-
Agreement of the free equivariant modules of finite rank.
-/
import Canon.Lemmas.Links3.Proofs.CharacterVariety.FreeEquivariantModule
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterStack.EquivariantColimits

/-!
# Free equivariant modules of finite rank

Let `G = Spec H` be an affine group scheme over a field and `Γ` a group.  The proofs generate the
category of equivariant modules over the functions on the homomorphisms of `Γ` into `G` by the free
modules on a small set of finite-dimensional representations of `G`.  The official generators are
the free modules on all of them.

## Main results

* `Published3.Links.FreeGenerators.isoClosure_freeGenerators`: up to isomorphism, the generators of
  the proofs are the official ones.
-/

open CategoryTheory FactorizationHomology.Bridge
open Canon (AlgebraicRep)

universe u

namespace Published3.Links.FreeGenerators

open EquivariantModules FreeEquivariantModule

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H] (Γ : Type u) [Group Γ]

/-- **The free equivariant modules of finite rank.**  An equivariant module is isomorphic to one of
the generators of the proofs exactly if it is isomorphic to an official one. -/
theorem isoClosure_freeGenerators : (Canon.EquivariantModule.freeGenerators k H Γ).isoClosure =
    (EquivariantModule.freeGenerators (isAlgebraCoaction_conjugation k H Γ)).isoClosure.inverseImage
      (equivalence k H Γ).functor := by
  let E := equivalence k H Γ
  let F := Canon.EquivariantModule.free k H Γ
  let R := comodRepEquivalence k H
  let ι := freeIso k H Γ
  ext M
  constructor
  · rintro ⟨_, ⟨a⟩, ⟨e⟩⟩
    have hV : Module.Finite k (R.inverse.obj a.rep).carrier :=
      Module.Finite.equiv a.2.2.choose_spec.choose.symm
    exact ⟨_, ⟨(⟨R.inverse.obj a.rep⟩ : FDComod k H)⟩, ⟨E.functor.mapIso (e ≪≫
      F.mapIso (R.counitIso.app a.rep).symm ≪≫ (ι.app (R.inverse.obj a.rep)).symm) ≪≫
        E.counitIso.app _⟩⟩
  · rintro ⟨_, ⟨V⟩, ⟨e⟩⟩
    have hV : Module.Finite k (R.functor.obj V.toComod).module :=
      inferInstanceAs (Module.Finite k V.carrier)
    obtain ⟨_, ⟨a⟩, ⟨e'⟩⟩ := AlgebraicRep.exists_iso_finiteReps
      (AlgebraicRep.isUniversalPoint_id k H) (R.functor.obj V.toComod)
    exact ⟨_, ⟨a⟩, ⟨E.unitIso.app M ≪≫ E.inverse.mapIso e ≪≫ ι.app V.toComod ≪≫
      F.mapIso e'.symm⟩⟩

end Published3.Links.FreeGenerators
