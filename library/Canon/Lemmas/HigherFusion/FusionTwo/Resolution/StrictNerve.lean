import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.Pull
import Canon.Lemmas.HigherFusion.FusionTwo.Resolution.Identified

/-!
# Strict equivalences have the same classifying space

The resolution of an identified multifusion 2-category is another one, and the compatible monoidal
equivalences are strict equivalences between the resolutions.  So the strict equivalences among them
have the same classifying space.

## Main definitions

* `HigherFusion.IdentifiedMultifusion.toStrict`: the resolution, as a functor to strict
  equivalences.
* `HigherFusion.IdentifiedMultifusion.adjunction`: the compatible monoidal equivalences are the
  strict ones out of the resolution.

## Main results

* `HigherFusion.IdentifiedMultifusion.Hom.existsUnique_value`: the compatible monoidal equivalences
  are the strict ones out of the resolution.
* `HigherFusion.IdentifiedMultifusion.isWeakEquivalence_nerveMap_toIdentified`: the inclusion of the
  strict equivalences is a weak equivalence of classifying spaces.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory TensorCat

namespace HigherFusion.IdentifiedMultifusion

open LinearGrayCat
open FurtherProofs (Cells)
open FurtherNotions.PathGray

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F]
  [Linear k F] [MonoidalCategory F] [BraidedCategory F] {π : E ⥤ F} [π.Braided]

theorem isEquivalence_endSection (D : LinearGrayCat.{w, u} k (Fin 1)) (i : Fin 1) :
    (endSection D i).IsEquivalence :=
  have := isEquivalence_endMap D.counit (fun i j => (D.resolution.prop i j).1) i
  have : (endSection D i ⋙ LinearGrayCat.Functor.endMap D.counit i).IsEquivalence :=
    inferInstanceAs (𝟭 (D.EndUnit i)).IsEquivalence
  Functor.isEquivalence_of_comp_right (endSection D i) (LinearGrayCat.Functor.endMap D.counit i)

/-- The resolution of an identified multifusion 2-category is one. -/
def identificationResolution (X : IdentifiedMultifusion.{w, u} (k := k) π) :
    Identification π X.toCentralCat.resolution :=
  have := isEquivalence_endSection X.toCentralCat.toGrayCat 0
  { isMultifusion := LinearGrayCat.Functor.isMultifusion X.toCentralCat.toGrayCat.counit
      ((LinearGrayCat.resolution _).prop 0 0) X.identification.isMultifusion
    isEquivalence_lift := isEquivalence_lift_of_compat _
      (fun i j => (X.toCentralCat.toGrayCat.resolution.prop i j).1)
      (fun i j a => ⟨of a, rfl⟩) (CentralCat.counit X.toCentralCat).compat
      X.identification.isEquivalence_lift
    centre := X.centre
    centre_linear := by
      obtain ⟨_, _, _, _⟩ := X.identification.centre_linear
      exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
    essImage_centre := essImage_comp_eq_mugerCenter X.identification.essImage_centre _
    square := X.squareIso
    square_isMonoidal :=
      have := X.identification.square_isMonoidal
      have h : NatTrans.IsMonoidal (F₁ := X.toCentralCat.central.fn 0 ⋙ endSection _ 0)
          (F₂ := π ⋙ X.centre) (CategoryTheory.Functor.whiskerRight X.identification.square.hom
            (endSection _ 0) ≫ (CategoryTheory.Functor.associator π X.identification.centre
              (endSection _ 0)).hom) := inferInstance
      have h' : CategoryTheory.Functor.whiskerRight X.identification.square.hom
            (endSection _ 0) ≫ (CategoryTheory.Functor.associator π X.identification.centre
              (endSection _ 0)).hom = X.squareIso.hom := Category.comp_id _
      h' ▸ h }

/-- Compatible monoidal equivalences as strict equivalences of resolutions. -/
def toStrict : IdentifiedMultifusion.{w, u} (k := k) π ⥤ StrictIdentified.{w, u} (k := k) π where
  obj X := ⟨X.toCentralCat.resolution, identificationResolution X⟩
  map f := ⟨f.toHom, f.isEquivalence, f.centreIso, f.isMonoidal, f.square⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The strict equivalence from the resolution. -/
def counitHom (X : StrictIdentified.{w, u} (k := k) π) : toStrict.obj X ⟶ X :=
  ({ toHom := CentralCat.counit X.toCentralCat
     isEquivalence := X.toCentralCat.toGrayCat.resolution.prop 0 0
     centreIso := valueIso X.identification.centre
     isMonoidal := isMonoidal_valueIso _
     square := fun _ => (Category.comp_id _).trans (Category.id_comp _).symm } :
    StrictIdentified.Hom _ _)

/-- The equivalence to the resolution. -/
def unitHom (X : IdentifiedMultifusion.{w, u} (k := k) π) : Hom X (toStrict.obj X) :=
  .extend (Y := toStrict.obj X) (𝟙 X.toCentralCat.resolution)
    (CategoryTheory.Functor.rightUnitor X.centre) (isEquivalence_id X) (isMonoidal_id X)
      (square_id X)

theorem elt_unitHom_compat (X : IdentifiedMultifusion.{w, u} (k := k) π) (i : Fin 1) (e : E) :
    Word.elt (((unitHom X).toHom.compat.iso i).hom.app e) = 1 :=
  (CentralCat.elt_extend (𝟙 X.toCentralCat.resolution) i e).trans (Cells.cell_id _)

theorem elt_unitHom_centreIso (X : IdentifiedMultifusion.{w, u} (k := k) π) (z : F) :
    Word.elt ((unitHom X).centreIso.hom.app z) = 1 :=
  (elt_liftIso _ _ z).trans (Cells.cell_id _)

theorem map_mul_eq {M N : Type*} [Monoid M] [Monoid N] (φ : M →* N) {s : M} {t u : N} (hs : s = 1)
    (ht : t = u) : φ s * t = u := by
  rw [hs, map_one, one_mul, ht]

/-- The strict equivalences of resolutions have the given values. -/
def counit : StrictIdentified.toIdentified ⋙ toStrict ⟶
    𝟭 (StrictIdentified.{w, u} (k := k) π) where
  app := counitHom
  naturality {X Y} f := StrictIdentified.Hom.ext' (CentralCat.extend_comp_counit _) fun z =>
    heq_of_eq <| Cells.cell_injective <| (StrictIdentified.cell_centreIso_comp
      (toStrict.map (StrictIdentified.toIdentified.map f)) (counitHom Y) z).trans <|
      (congrArg (_ * ·) (Cells.cell_id _)).trans <| (mul_one _).trans <|
      (StrictIdentified.elt_toWeak_centreIso f z).trans <| Eq.symm <|
      (StrictIdentified.cell_centreIso_comp (counitHom X) f z).trans <| (congrArg (· * _)
        ((congrArg _ (Cells.cell_id _)).trans (map_one _))).trans (one_mul _)

/-- Weak equivalences are strict equivalences of resolutions. -/
def unit : 𝟭 (IdentifiedMultifusion.{w, u} (k := k) π) ⟶
    toStrict ⋙ StrictIdentified.toIdentified where
  app := unitHom
  naturality {X Y} f := Hom.ext_values
    ((Category.comp_id f.toHom.functor).trans (Category.id_comp f.toHom.functor).symm)
    (fun i e => (elt_compat_comp f (unitHom Y) i e).trans <|
      (congrArg (_ * ·) (elt_unitHom_compat Y i e)).trans <| (mul_one _).trans <| Eq.symm <|
      (elt_compat_comp (unitHom X) (StrictIdentified.toWeak (toStrict.map f)) i e).trans
        (map_mul_eq (Cells.mapFun (LinearGrayCat.Functor.fn f.toHom.functor i i))
          (elt_unitHom_compat X i e)
          (StrictIdentified.elt_toWeak_compat (toStrict.map f) i e)))
    fun z => (elt_centreIso_comp f (unitHom Y) z).trans <|
      (congrArg (_ * ·) (elt_unitHom_centreIso Y z)).trans <| (mul_one _).trans <| Eq.symm <|
      (elt_centreIso_comp (unitHom X) (StrictIdentified.toWeak (toStrict.map f)) z).trans
        (map_mul_eq (Cells.mapFun (LinearGrayCat.Functor.fn f.toHom.functor 0 0))
          (elt_unitHom_centreIso X z)
          (StrictIdentified.elt_toWeak_centreIso (toStrict.map f) z))

theorem toStrict_map_unitHom_comp (X : IdentifiedMultifusion.{w, u} (k := k) π) :
    toStrict.map (unitHom X) ≫ counitHom (toStrict.obj X) = 𝟙 (toStrict.obj X) :=
  StrictIdentified.Hom.ext' (CentralCat.extend_comp_counit _) fun z =>
    heq_of_eq <| Cells.cell_injective <| (StrictIdentified.cell_centreIso_comp
      (toStrict.map (unitHom X)) (counitHom (toStrict.obj X)) z).trans <|
      (congrArg (_ * ·) (Cells.cell_id _)).trans <| (mul_one _).trans <|
      (elt_unitHom_centreIso X z).trans (Cells.cell_id _).symm

theorem unitHom_comp_toWeak (Y : IdentifiedMultifusion.{w, u} (k := k) π) :
    unitHom Y ≫ StrictIdentified.toIdentified.map (counitHom Y) = 𝟙 Y :=
  Hom.ext_values rfl
    (fun i e => (elt_compat_comp (unitHom Y) (StrictIdentified.toWeak (counitHom Y)) i e).trans <|
      (map_mul_eq (Cells.mapFun (LinearGrayCat.Functor.fn (LinearGrayCat.counit _) i i))
          (elt_unitHom_compat Y i e)
          (StrictIdentified.elt_toWeak_compat (counitHom Y) i e)).trans rfl)
    fun z => (elt_centreIso_comp (unitHom Y) (StrictIdentified.toWeak (counitHom Y)) z).trans <|
      (map_mul_eq (Cells.mapFun (LinearGrayCat.Functor.fn (LinearGrayCat.counit _) 0 0))
          (elt_unitHom_centreIso Y z)
          (StrictIdentified.elt_toWeak_centreIso (counitHom Y) z)).trans rfl

/-- Weak equivalences are the strict ones out of the resolution. -/
def adjunction : toStrict.{w, u} (k := k) (π := π) ⊣ StrictIdentified.toIdentified :=
  .mkOfUnitCounit
    { unit := unit
      counit := counit
      left_triangle := NatTrans.ext (funext fun X =>
        (congrArg (_ ≫ ·) (Category.id_comp _)).trans (toStrict_map_unitHom_comp X))
      right_triangle := NatTrans.ext (funext fun Y =>
        (congrArg (_ ≫ ·) (Category.id_comp _)).trans (unitHom_comp_toWeak Y)) }

/-- **The compatible monoidal equivalences are the strict ones out of the resolution**: each strict
compatible equivalence from the resolution of `X` to `Y` is the value of exactly one `Hom X Y`. -/
theorem Hom.existsUnique_value {X : IdentifiedMultifusion.{w, u} (k := k) π}
    {Y : StrictIdentified.{w, u} (k := k) π} (g : toStrict.obj X ⟶ Y) :
    ∃! f : Hom X Y, toStrict.map f ≫ counitHom Y = g :=
  (adjunction.homEquiv X Y).symm.bijective.existsUnique g

variable (k π) in
/-- **The strict equivalences have the same classifying space.** -/
theorem isWeakEquivalence_nerveMap_toIdentified : HigherCat.IsWeakEquivalence
    (nerveMap (StrictIdentified.toIdentified.{w, u} (k := k) (π := π))) :=
  HigherCat.isWeakEquivalence_nerveMap_of_rightAdjoint adjunction

end HigherFusion.IdentifiedMultifusion
