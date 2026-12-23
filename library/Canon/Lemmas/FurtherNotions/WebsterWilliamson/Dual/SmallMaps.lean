import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives

/-!
# The bounded below derived category is locally small

Let an abelian category have enough injective objects and small types of morphisms. Then its bounded
below derived category has small types of morphisms.
-/

open CategoryTheory

universe w' w v u

namespace DerivedCategory.Plus

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w'} C] [EnoughInjectives C]
  [LocallySmall.{w} C]

/-- The morphism types of the bounded below derived category are small. -/
instance : LocallySmall.{w} (DerivedCategory.Plus C) where
  hom_small X Y := by
    obtain ⟨n, hn⟩ := Y.property
    have : Y.IsGE n := (isGE_ι_obj_iff Y n).1 hn
    obtain ⟨I, -, ⟨e⟩⟩ := exists_injective_nonempty_iso Y n
    let I' : HomotopyCategory.Plus C := (HomotopyCategory.Plus.quotient C).obj
      ((InjectiveObject.ι C).mapCochainComplexPlus.obj I)
    let e' : Qh.obj I' ≅ Y := e
    let K := (Qh (C := C)).objPreimage X
    have h := Qh_map_bijective_of_isKInjective K I' (inferInstanceAs (CochainComplex.IsKInjective
      (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj I.obj)))
    refine small_of_surjective.{w} (f := fun f : K.obj.as ⟶ I'.obj.as ↦
      ((Qh (C := C)).objObjPreimageIso X).inv ≫ Qh.map (ObjectProperty.homMk
        ((HomotopyCategory.quotient C (.up ℤ)).map f)) ≫ e'.hom) fun g ↦ ?_
    obtain ⟨g', hg'⟩ := h.2 (((Qh (C := C)).objObjPreimageIso X).hom ≫ g ≫ e'.inv)
    obtain ⟨f, hf⟩ := (HomotopyCategory.quotient C (.up ℤ)).map_surjective g'.hom
    refine ⟨f, ?_⟩
    have : ObjectProperty.homMk ((HomotopyCategory.quotient C (.up ℤ)).map f) = g' :=
      ObjectProperty.hom_ext _ hf
    dsimp only
    rw [this, Iso.inv_comp_eq, ← Iso.eq_comp_inv, hg', Category.assoc]

end DerivedCategory.Plus
