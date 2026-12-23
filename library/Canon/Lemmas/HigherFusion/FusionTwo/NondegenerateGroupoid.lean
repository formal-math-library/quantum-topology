/-
The 2-groupoid of nondegenerate braided fusion categories over super vector spaces.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.NondegenerateSimplex

/-!
# The 2-groupoid of nondegenerate braided fusion categories over super vector spaces

Braided fusion categories with an identification of their Müger centre with `sVect` are the objects
of a bicategory.  Its 1-morphisms are the compatible braided equivalences, and its 2-morphisms are
the monoidal natural isomorphisms that respect the identifications.  All of them are invertible.

## Main definitions

* `HigherFusion.NondegenerateGroupoid k`: the bicategory.
-/

universe u

open CategoryTheory Bicategory MonoidalCategory.BraidedEquivalenceGroupoid

noncomputable section

namespace HigherFusion

open SVectNondegenerate
open SVectNondegenerate.Hom (toEquivalence)

variable {k : Type u} [Field k] {A B C D : SVectNondegenerate k}

/-- A monoidal natural isomorphism between compatible braided equivalences that respects the
identifications of the Müger centres with `sVect`. -/
def CompatibleCell (f g : Hom A B) : Type u :=
  {η : toEquivalence f ⟶ toEquivalence g //
    ∀ e, (natTrans η).app (A.embedding.obj e) ≫ g.iso.hom.app e = f.iso.hom.app e}

/-- The compatible braided equivalences between two such categories are the objects of a
groupoid. -/
instance CompatibleCell.category (A B : SVectNondegenerate k) : Category.{u} (Hom A B) where
  Hom f g := CompatibleCell f g
  id _ := ⟨𝟙 _, fun _ => Category.id_comp _⟩
  comp η θ := ⟨η.1 ≫ θ.1, fun e => (Category.assoc _ _ _).trans
    ((congrArg ((natTrans η.1).app _ ≫ ·) (θ.2 e)).trans (η.2 e))⟩
  id_comp η := Subtype.ext (Category.id_comp η.1)
  comp_id η := Subtype.ext (Category.comp_id η.1)
  assoc η θ ζ := Subtype.ext (Category.assoc η.1 θ.1 ζ.1)

namespace CompatibleCell

/-- An isomorphism of equivalences that respects the identifications. -/
def isoMk {f g : Hom A B} (i : toEquivalence f ≅ toEquivalence g)
    (h : ∀ e, (natTrans i.hom).app (A.embedding.obj e) ≫ g.iso.hom.app e = f.iso.hom.app e) :
    f ≅ g where
  hom := ⟨i.hom, h⟩
  inv := ⟨i.inv, fun e => by
    have h' : (natTrans i.inv).app (A.embedding.obj e) ≫
        (natTrans i.hom).app (A.embedding.obj e) = 𝟙 _ :=
      congrArg (fun η => (natTrans η).app (A.embedding.obj e)) i.inv_hom_id
    exact (congrArg (_ ≫ ·) (h e).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h').trans (Category.id_comp _)))⟩
  hom_inv_id := Subtype.ext i.hom_inv_id
  inv_hom_id := Subtype.ext i.inv_hom_id

/-- A cell between equivalences with the same source, after an equivalence. -/
def whiskerLeft (f : Hom A B) {g h : Hom B C} (η : g ⟶ h) : f.comp g ⟶ f.comp h :=
  ⟨toEquivalence f ◁ η.1, fun e => by
    rw [Hom.comp_iso, Hom.comp_iso, ← η.2 e]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) ((natTrans η.1).naturality (f.iso.hom.app e)).symm).trans
        (Category.assoc _ _ _))⟩

/-- A cell between equivalences, before an equivalence. -/
def whiskerRight {f g : Hom A B} (η : f ⟶ g) (h : Hom B C) : f.comp h ⟶ g.comp h :=
  ⟨η.1 ▷ toEquivalence h, fun e => by
    rw [Hom.comp_iso, Hom.comp_iso, ← η.2 e]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (h.functor.map_comp _ _).symm)⟩

/-- Composition of equivalences is associative up to the associator. -/
def associator (f : Hom A B) (g : Hom B C) (h : Hom C D) :
    (f.comp g).comp h ≅ f.comp (g.comp h) :=
  isoMk (α_ (toEquivalence f) (toEquivalence g) (toEquivalence h)) fun e => by
    rw [Hom.comp_iso, Hom.comp_iso, Hom.comp_iso, Hom.comp_iso]
    exact (Category.id_comp _).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (h.functor.map_comp _ _).symm))

/-- The identity is a left unit up to the left unitor. -/
def leftUnitor (f : Hom A B) : (Hom.id A).comp f ≅ f :=
  isoMk (λ_ (toEquivalence f)) fun e => by
    rw [Hom.comp_iso]
    exact congrArg (· ≫ _) (f.functor.map_id _).symm

/-- The identity is a right unit up to the right unitor. -/
def rightUnitor (f : Hom A B) : f.comp (Hom.id B) ≅ f :=
  isoMk (ρ_ (toEquivalence f)) fun e => by
    rw [Hom.comp_iso]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

end CompatibleCell

variable (k) in
/-- The braided fusion categories with an identification of their Müger centre with `sVect`, as the
objects of a 2-groupoid. -/
def NondegenerateGroupoid : Type (u + 1) := SVectNondegenerate k

instance : Bicategory (NondegenerateGroupoid k) where
  Hom A B := SVectNondegenerate.Hom A B
  id A := SVectNondegenerate.Hom.id A
  comp f g := SVectNondegenerate.Hom.comp f g
  homCategory A B := CompatibleCell.category A B
  whiskerLeft f _ _ η := CompatibleCell.whiskerLeft f η
  whiskerRight η h := CompatibleCell.whiskerRight η h
  associator f g h := CompatibleCell.associator f g h
  leftUnitor f := CompatibleCell.leftUnitor f
  rightUnitor f := CompatibleCell.rightUnitor f
  whiskerLeft_id f _ := Subtype.ext (Bicategory.whiskerLeft_id (toEquivalence f) _)
  whiskerLeft_comp f _ _ _ η θ :=
    Subtype.ext (Bicategory.whiskerLeft_comp (toEquivalence f) η.1 θ.1)
  id_whiskerLeft η := Subtype.ext (Bicategory.id_whiskerLeft η.1)
  comp_whiskerLeft f g _ _ η :=
    Subtype.ext (Bicategory.comp_whiskerLeft (toEquivalence f) (toEquivalence g) η.1)
  id_whiskerRight f h :=
    Subtype.ext (Bicategory.id_whiskerRight (toEquivalence f) (toEquivalence h))
  comp_whiskerRight η θ h :=
    Subtype.ext (Bicategory.comp_whiskerRight η.1 θ.1 (toEquivalence h))
  whiskerRight_id η := Subtype.ext (Bicategory.whiskerRight_id η.1)
  whiskerRight_comp η g h :=
    Subtype.ext (Bicategory.whiskerRight_comp η.1 (toEquivalence g) (toEquivalence h))
  whisker_assoc f _ _ η h :=
    Subtype.ext (Bicategory.whisker_assoc (toEquivalence f) η.1 (toEquivalence h))
  whisker_exchange η θ := Subtype.ext (Bicategory.whisker_exchange η.1 θ.1)
  pentagon f g h i := Subtype.ext (Bicategory.pentagon (toEquivalence f) (toEquivalence g)
    (toEquivalence h) (toEquivalence i))
  triangle f g := Subtype.ext (Bicategory.triangle (toEquivalence f) (toEquivalence g))

end HigherFusion

end
