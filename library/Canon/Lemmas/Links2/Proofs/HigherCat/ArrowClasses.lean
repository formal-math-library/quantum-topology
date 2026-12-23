/-
Classes of arrows of a Segal space and their composition: the two forms agree.
-/
import Canon.CobordismLurie.FirstHoCat
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.Published2.SegalSpace.HomotopyCategory

/-!
# Classes of arrows of a Segal space

The classes of arrows `HigherCat.HoCatSanity.ArrowClass` are the official
`Published2.SegalSpace.ArrowClass` (`arrowClass_eq`).  In an (n+1)-fold Segal space the composite
`classComp` of two classes is the one class that is their composite in the official sense
(`isComposite_iff_classComp`), and it gives the composite morphism of the homotopy category
(`classHom_classComp`).  For the path components of arrows of a Segal space the composite
`segalComp` is the composition of the official category `CobordismLurie.FirstHoCat`
(`segalComp_eq`).  The comparison functors from the homotopy category of the nerve of a category to
the category agree as well (`ofNerve_eq`).
-/

universe v u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie

namespace Published2.Links.HigherCat

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {x y z : X.Obj}

variable (X x y) in
/-- The two sets of classes of arrows from `x` to `y` are the same. -/
theorem arrowClass_eq : HoCatSanity.ArrowClass X x y = SegalSpace.ArrowClass X x y :=
  rfl

/-- **In an (n+1)-fold Segal space the composite of two classes of arrows is the only class that is
their composite in the official sense.** -/
theorem isComposite_iff_classComp (hX : IsNFoldSegal X) (f : SegalSpace.ArrowClass X x y)
    (g : SegalSpace.ArrowClass X y z) (h : SegalSpace.ArrowClass X x z) :
    f.IsComposite g h ↔ HoCatSanity.classComp hX f g = h := by
  refine ⟨?_, ?_⟩
  · rintro ⟨t, rfl, rfl, rfl⟩
    exact HoCatSanity.classComp_eq hX t
  · rintro rfl
    obtain ⟨t, rfl, rfl⟩ :=
      HoCatSanity.hasComposites_of_isSegalSpace X hX.isSegalSpace_zeroSlice x y z f g
    exact ⟨t, rfl, rfl, (HoCatSanity.classComp_eq hX t).symm⟩

/-- In an (n+1)-fold Segal space the classes of arrows from `x` to `y` are the morphisms from `x` to
`y` of the homotopy category. -/
noncomputable def classHom (hX : IsNFoldSegal X) (x y : X.Obj) :
    SegalSpace.ArrowClass X x y ≃ (hoCat.mk x ⟶ hoCat.mk y) :=
  Equiv.ofBijective _ ((HoCatSanity.hoCat.classes_bijective_and_comp hX).1 x y)

/-- **The composite of two classes of arrows gives the composite of their morphisms in the homotopy
category.** -/
theorem classHom_classComp (hX : IsNFoldSegal X) (f : SegalSpace.ArrowClass X x y)
    (g : SegalSpace.ArrowClass X y z) :
    classHom hX x z (HoCatSanity.classComp hX f g) = classHom hX x y f ≫ classHom hX y z g := by
  obtain ⟨a, rfl⟩ := Quot.exists_rep f
  obtain ⟨b, rfl⟩ := Quot.exists_rep g
  obtain ⟨c, hc⟩ := Quot.exists_rep (HoCatSanity.classComp hX (Quot.mk _ a) (Quot.mk _ b))
  rw [← hc]
  exact (((HoCatSanity.hoCat.classes_bijective_and_comp hX).2 a b c).2 hc.symm).symm

/-- **The composite of two path components of arrows of a Segal space is their composite in the
official category of path components.** -/
theorem segalComp_eq (X : NUpleSimplicialSpace.{u} 1) (h : IsSegalSpace X.zeroSlice)
    {a b c : FirstHoCat X h} (f : a ⟶ b) (g : b ⟶ c) :
    HoCatSanity.segalComp X h f g = f ≫ g :=
  (FirstHoCat.comp_eq (HoCatSanity.isComposite_segalComp X h f g)).symm

/-- **The two comparison functors from the homotopy category of the nerve of a category `C` to `C`
are the same.** -/
theorem ofNerve_eq (C : Type u) [Category.{v} C] :
    HoCatSanity.hoCat.ofNerve C = SegalSpace.ofNerve C :=
  rfl

end Published2.Links.HigherCat
