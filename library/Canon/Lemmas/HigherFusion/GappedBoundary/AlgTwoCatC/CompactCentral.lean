/-
The compact objects of braided tensor categories and of central algebras.
-/
import Canon.Lemmas.SharedLemmasB.BimoduleCells.CompactObjects
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.Cells
import Canon.PrTensor.RegularAlgebra

/-!
# Compact objects of braided tensor categories and of central algebras

* `HigherFusion.compactBraided`: the compact objects of a braided tensor category in the presentable
  setting, an object of `Alg₂(Cat_k)`.
* `HigherFusion.compactCentral`: the compact objects of a central algebra, a 1-morphism.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor SharedLemmasB
open HigherFusion.IsInvertibleBraidedCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

attribute [local instance] Cardinal.fact_isRegular_aleph0

namespace HigherFusion

section Centre

variable {A B C : Type*} [Category A] [MonoidalCategory A] [Category B] [MonoidalCategory B]
  [Category C] [MonoidalCategory C] {P : ObjectProperty A} [P.IsMonoidal] {Q : ObjectProperty B}
  [Q.IsMonoidal] {R : ObjectProperty C} [R.IsMonoidal]

/-- An object of the Drinfeld centre with the property `R`, in the centre of the full subcategory
of the objects with this property. -/
def centreRestrict (z : Center C) (hz : R z.1) : Center R.FullSubcategory :=
  ⟨⟨z.1, hz⟩,
    { β := fun c => ObjectProperty.isoMk _ (z.2.β c.obj)
      monoidal := fun c d => by ext; exact z.2.monoidal c.obj d.obj
      naturality := fun f => by ext; exact z.2.naturality f.hom }⟩

/-- A functor of two variables to the Drinfeld centre, between full subcategories. -/
def centreLift (F : A × B ⥤ Center C) (hF : ∀ a b, P a → Q b → R (F.obj (a, b)).1) :
    P.FullSubcategory × Q.FullSubcategory ⥤ Center R.FullSubcategory where
  obj p := centreRestrict (F.obj (p.1.obj, p.2.obj)) (hF _ _ p.1.property p.2.property)
  map f :=
    { f := ObjectProperty.homMk (F.map (Prod.mkHom f.1.hom f.2.hom)).f
      comm := fun c => by ext; exact (F.map (Prod.mkHom f.1.hom f.2.hom)).comm c.obj }
  map_id p := by
    ext
    exact congrArg Center.Hom.f (F.map_id (p.1.obj, p.2.obj))
  map_comp f g := by
    ext
    exact congrArg Center.Hom.f (F.map_comp (Prod.mkHom f.1.hom f.2.hom)
      (Prod.mkHom g.1.hom g.2.hom))

/-- The restriction of a monoidal functor to full subcategories is monoidal. -/
@[instance_reducible]
noncomputable def centreLiftMonoidal (F : A × B ⥤ Center C) [F.Monoidal]
    (hF : ∀ a b, P a → Q b → R (F.obj (a, b)).1) :
    (centreLift (P := P) (Q := Q) (R := R) F hF).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso :=
        { hom :=
            { f := ObjectProperty.homMk (ε F).f
              comm := fun c => by ext; exact (ε F).comm c.obj }
          inv :=
            { f := ObjectProperty.homMk (η F).f
              comm := fun c => by ext; exact (η F).comm c.obj }
          hom_inv_id := by ext; exact congrArg Center.Hom.f (Functor.Monoidal.ε_η F)
          inv_hom_id := by ext; exact congrArg Center.Hom.f (Functor.Monoidal.η_ε F) }
      μIso := fun p q =>
        { hom :=
            { f := ObjectProperty.homMk (μ F (p.1.obj, p.2.obj) (q.1.obj, q.2.obj)).f
              comm := fun c => by
                ext; exact (μ F (p.1.obj, p.2.obj) (q.1.obj, q.2.obj)).comm c.obj }
          inv :=
            { f := ObjectProperty.homMk (δ F (p.1.obj, p.2.obj) (q.1.obj, q.2.obj)).f
              comm := fun c => by
                ext; exact (δ F (p.1.obj, p.2.obj) (q.1.obj, q.2.obj)).comm c.obj }
          hom_inv_id := by ext; exact congrArg Center.Hom.f (Functor.Monoidal.μ_δ F _ _)
          inv_hom_id := by ext; exact congrArg Center.Hom.f (Functor.Monoidal.δ_μ F _ _) }
      μIso_hom_natural_left := fun f q => by
        ext
        exact congrArg Center.Hom.f
          (μ_natural_left F (Prod.mkHom f.1.hom f.2.hom) (q.1.obj, q.2.obj))
      μIso_hom_natural_right := fun p f => by
        ext
        exact congrArg Center.Hom.f
          (μ_natural_right F (p.1.obj, p.2.obj) (Prod.mkHom f.1.hom f.2.hom))
      associativity := fun p q r => by
        ext
        exact congrArg Center.Hom.f (Functor.LaxMonoidal.associativity F (p.1.obj, p.2.obj)
          (q.1.obj, q.2.obj) (r.1.obj, r.2.obj))
      left_unitality := fun p => by
        ext
        exact congrArg Center.Hom.f (Functor.LaxMonoidal.left_unitality F (p.1.obj, p.2.obj))
      right_unitality := fun p => by
        ext
        exact congrArg Center.Hom.f (Functor.LaxMonoidal.right_unitality F (p.1.obj, p.2.obj)) }

end Centre

variable {k : Type u} [Field k]

/-- The compact objects of a braided tensor category in the presentable setting form a braided
tensor category with finite colimits when the unit object and tensor products of compact objects are
compact. -/
@[reducible]
def compactBraided (X : BrTensCat k) (hX : IsObj X) : BrTensorCatC k :=
  haveI : IsLocallyFinitelyPresentable.{u} X.carrier := hX.1
  haveI : (ObjectProperty.isFinitelyPresentable.{u} X.carrier).IsMonoidal :=
    isMonoidal_isFinitelyPresentable hX
  { carrier := Compact X.carrier
    tensor_bilinear := by exact (compactTensor X.toTensCat hX).tensor_bilinear }

/-- The compact objects of a central algebra. -/
@[reducible]
noncomputable def compactCentral {X Y : BrTensCat k} (hX : IsObj X) (hY : IsObj Y)
    (C : CentralAlg X Y) (hC : IsOne C) : CentralAlgC (compactBraided X hX) (compactBraided Y hY) :=
  haveI : IsLocallyFinitelyPresentable.{u} X.carrier := hX.1
  haveI : IsLocallyFinitelyPresentable.{u} Y.carrier := hY.1
  haveI : IsLocallyFinitelyPresentable.{u} C.carrier := hC.1.1
  haveI : (ObjectProperty.isFinitelyPresentable.{u} X.carrier).IsMonoidal :=
    isMonoidal_isFinitelyPresentable hX
  haveI : (ObjectProperty.isFinitelyPresentable.{u} Y.carrier).IsMonoidal :=
    isMonoidal_isFinitelyPresentable hY
  haveI : (ObjectProperty.isFinitelyPresentable.{u} C.carrier).IsMonoidal :=
    isMonoidal_isFinitelyPresentable hC.1
  { toTensorCatC := compactTensor C.toTensCat hC.1
    functor := centreLift (P := .isFinitelyPresentable.{u} X.carrier)
      (Q := .isFinitelyPresentable.{u} Y.carrier) (R := .isFinitelyPresentable.{u} C.carrier)
      C.functor hC.2
    monoidal := centreLiftMonoidal (P := .isFinitelyPresentable.{u} X.carrier)
      (Q := .isFinitelyPresentable.{u} Y.carrier) (R := .isFinitelyPresentable.{u} C.carrier)
      C.functor hC.2
    isProdBraided := fun x x' y y' => by
      ext
      exact congrArg Center.Hom.f (C.isProdBraided x.obj x'.obj y.obj y'.obj)
    isRightExactBilinear :=
      ⟨fun x => isRightExactLinear_of_iso k (C.isCocontinuousBilinear.1 x.obj)
          (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
            (Category.comp_id _).trans (Category.id_comp _).symm),
        fun y => isRightExactLinear_of_iso k (C.isCocontinuousBilinear.2 y.obj)
          (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
            (Category.comp_id _).trans (Category.id_comp _).symm)⟩ }

end HigherFusion
