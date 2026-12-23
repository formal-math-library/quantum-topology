import Canon.Bridge.Proofs.FactorizationHomology.Families.Singles
import Canon.Published2.OperadicNerve.Inert
import Canon.Published2.SurfaceFamily

/-!
# Families of unions of planes

The proofs on factorization homology take the finite families of oriented surfaces, and among them
the families whose members are unions of planes. With all morphisms between them these are the
official categories of families of surfaces and of disks, for oriented surfaces and planes only.

## Main definitions

* `Published2.Links.FactorizationHomology.diskFamEquivalence`: the families of unions of planes.
* `Published2.Links.FactorizationHomology.diskSurfEquivalence`: the unions of planes.

## Main results

* `Published2.Links.FactorizationHomology.surfFam_eq`: the families of surfaces.
* `Published2.Links.FactorizationHomology.inertHom_eq`: the projection of a family to a member.
-/

open CategoryTheory FactorizationHomology.Bridge InfinityCat

noncomputable section

namespace Published2.Links.FactorizationHomology

universe w

/-- The category of finite families of oriented surfaces of the proofs is the official one. -/
theorem surfFam_eq : Cat.of SurfFam.{w} = Cat.of (SurfaceFamily.{w + 1} false) :=
  rfl

/-- **The families of unions of planes** of the proofs, with all morphisms of families of surfaces
between them, form the official category of families of unions of disks, for oriented surfaces and
planes only. The proofs have two names for the type of these families,
`FactorizationHomology.Bridge.DiskFam` and `FactorizationHomology.Bridge.PlaneFam`. -/
def diskFamEquivalence : InducedCategory SurfFam.{w} (Subtype.val : DiskFam.{w} → SurfFam.{w}) ≌
    DiskFamily.{w + 1} false false where
  functor := { obj := fun X => ⟨X.1, X.2⟩, map := fun f => ⟨f.hom⟩ }
  inverse := { obj := fun X => ⟨X.toFamily, X.property⟩, map := fun f => ⟨f.hom⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- **The unions of planes** of the proofs, with all embeddings of surfaces between them, form the
official category of unions of disks, for oriented surfaces and planes only. -/
def diskSurfEquivalence : InducedCategory (FactorizationHomology.Surface.{w + 1} false)
    (Subtype.val : DiskSurf.{w} → FactorizationHomology.Surface.{w + 1} false) ≌
      DiskSurface.{w + 1} false false where
  functor := { obj := fun X => ⟨X.1, X.2⟩, map := fun f => ⟨f.hom⟩ }
  inverse := { obj := fun X => ⟨X.toSurface, X.property⟩, map := fun f => ⟨f.hom⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- The official inert morphism that picks one member sends this member to the only member of its
target by the identity. -/
theorem inert_single_apply_self (X : SurfFam.{w}) (i : Fin X.1) :
    (OperadicNerve.inert X
      ⟨fun _ : Fin 1 => i, Function.injective_of_subsingleton _⟩).1 i = Sum.inr ⟨0, 𝟙 (X.2 i)⟩ :=
  (dif_pos ⟨0, rfl⟩).trans (congrArg Sum.inr (Sigma.ext (Subsingleton.elim _ _) HEq.rfl))

/-- The official inert morphism that picks one member discards the other members. -/
theorem inert_single_apply_of_ne (X : SurfFam.{w}) {i l : Fin X.1} (h : l ≠ i) :
    (OperadicNerve.inert X
      ⟨fun _ : Fin 1 => i, Function.injective_of_subsingleton _⟩).1 l = Sum.inl PUnit.unit :=
  dif_neg fun ⟨_, h'⟩ => h h'.symm

/-- **The projection of a family of surfaces to one of its members** in the proofs is the official
inert morphism that picks this member. -/
theorem inertHom_eq (X : SurfFam.{w}) (i : Fin X.1) :
    inertHom X i =
      OperadicNerve.inert X ⟨fun _ : Fin 1 => i, Function.injective_of_subsingleton _⟩ := by
  refine Subtype.ext (funext fun l => ?_)
  by_cases hl : l = i
  · subst hl
    rw [slot_spec _ (index_inertHom_self X l), slot_inertHom]
    exact (inert_single_apply_self X l).symm
  · have hi := (congrFun (index_inertHom X i) l).trans (if_neg hl)
    rcases h : (inertHom X i).1 l with c | s
    · exact (inert_single_apply_of_ne X hl).symm
    · exact absurd ((InfinityCat.OperadicNerve.Fam.Hom.index_of_eq_inr _ h).symm.trans hi)
        (Option.some_ne_none _)

end Published2.Links.FactorizationHomology

end
