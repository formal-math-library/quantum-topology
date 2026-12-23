/-
The projection from the disks over a surface to the disks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.SurfaceCover
import Canon.Lemmas.Links2.Proofs.Quasicategory.FullSlice

/-!
# The projection from the disks over a surface

In the coherent nerve of surfaces, the proofs take the simplices of the slice over a surface all of
whose vertices are disks, with their projection to the disks.  They are the part of the slice that
lies over the full subcategory of disks, and so equivalent, over the disks, to the official
`Published2.fullSlice` of disks over the surface with its projection.

## Main results

* `Published2.Links.FactorizationHomology.overVertex_fullSlice_eq`: the part of a slice.
* `Published2.Links.FactorizationHomology.exists_isEquivalenceOver_diskProj`: the disks over a
  surface.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat FactorizationHomology
open SSet.coneSlice (toPart forget_mem_fullSubcomplex mem_fullSlice_of_forget_mem)

namespace Published2.Links.FactorizationHomology

variable {C : SSet.{u}} {x : C _⦋0⦌} {P : C _⦋0⦌ → Prop}

/-- In the slice over an object the simplices whose vertices are morphisms from objects with a given
property form the part that lies over the full subcategory of these objects. -/
theorem overVertex_fullSlice_eq :
    overVertex.fullSlice x P = (C.fullSubcomplex_o P).preimage (overVertex.forget x) :=
  le_antisymm (fun _ _ => forget_mem_fullSubcomplex) fun _ _ => mem_fullSlice_of_forget_mem

/-- In an ∞-category `C` the objects with a property `P` over an object `x`, as the proofs write
them down, are equivalent to the official ∞-category of objects of the full subcategory over `x`,
over this subcategory. -/
theorem exists_isEquivalenceOver_toPart [Quasicategory C] :
    ∃ e : (overVertex.fullSlice x P : SSet.{u}) ⟶
        (Published2.fullSlice (C.fullSubcomplex_o P) (yonedaEquiv.symm x) : SSet.{u}),
      IsEquivalenceOver (toPart (overVertex.fullSlice x P) le_rfl)
        ((C.fullSubcomplex_o P).fromPreimage _) e := by
  have := SSet.quasicategory_fullSubcomplex (X := C) P
  have key : ∀ (A : (overVertex x).Subcomplex) (hA : A ≤ overVertex.fullSlice x P),
      A = (C.fullSubcomplex_o P).preimage (overVertex.forget x) →
        ∃ e : (A : SSet.{u}) ⟶
            (Published2.fullSlice (C.fullSubcomplex_o P) (yonedaEquiv.symm x) : SSet.{u}),
          IsEquivalenceOver (toPart A hA) ((C.fullSubcomplex_o P).fromPreimage _) e := by
    rintro A hA rfl
    exact Quasicategory.exists_isEquivalenceOver_fullSlice (C.fullSubcomplex_o P) x
  exact key _ le_rfl overVertex_fullSlice_eq

/-- **The disks over a surface**: for every surface `M`, oriented or framed, the projection
`FactorizationHomology.Surface.diskProj M` of the proofs is equivalent, over the ∞-category of
disks, to the official ∞-category of disks over `M` with its projection. -/
theorem exists_isEquivalenceOver_diskProj {s : Bool} (M : Surface.{u} s) :
    ∃ e : (overVertex.fullSlice (Surface.nerveVertex M) Surface.IsDiskVertex : SSet.{u + 1}) ⟶
        (Published2.fullSlice ((SimplicialNerve (Surface.Cat.{u} s)).fullSubcomplex_o
          Surface.IsDiskVertex) (yonedaEquiv.symm (Surface.nerveVertex M)) : SSet.{u + 1}),
      IsEquivalenceOver (Surface.diskProj M)
        (((SimplicialNerve (Surface.Cat.{u} s)).fullSubcomplex_o
          Surface.IsDiskVertex).fromPreimage _) e :=
  exists_isEquivalenceOver_toPart

end Published2.Links.FactorizationHomology
