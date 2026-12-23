import Canon.Lemmas.LanglandsSpectral.HK.Family.OperationFibre
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.ClassicalBaseChange
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteSlice

/-!
# Slices of transports over the points of an algebra

A point `v` over the target of a transport has a slice: the points over the source with a morphism
from `v` to their image.  On de Rham prestacks the slice under `v` is the points of the algebra of
`v`, and the slice of the transport goes to them by the map of algebras of the morphism.  So it is
universally left adjointable as soon as this map to the points of the algebra is.

## Main definitions

* `LanglandsTheory.Hecke.sliceParam`, `LanglandsTheory.Hecke.sliceParams`

## Main results

* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_deRhamMap_sliceMap_of_sliceParams`
-/

universe u v

open CategoryTheory SSet Opposite DerivedGeometry InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Hecke

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B]
  {C : Type (u + 1)} [Category.{u} C] (p : C ⥤ B × CommAlgCat.{u} k)
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {ρ σ : B} (f : ρ ⟶ σ) (v : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber σ)

/-- **The map of algebras of a point of the slice**: from that of `v` to that of the point over the
source. -/
abbrev sliceParam (y : (sliceTotal (V := operationFibre p hlift hfac σ)
    (operationTransport p hlift hfac f) v).obj) : (p.obj v.1).2 ⟶ (p.obj y.1.1).2 :=
  (p.map y.2.1).2 ≫ eqToHom (transportObj_snd p hlift f y.1).symm

/-- The maps of algebras are natural. -/
theorem sliceParam_comp {y y' : (sliceTotal (V := operationFibre p hlift hfac σ)
    (operationTransport p hlift hfac f) v).obj} (φ : y ⟶ y') :
    sliceParam p hlift hfac f v y ≫ (p.map φ.1.1).2 = sliceParam p hlift hfac f v y' := by
  have h : y.2.1 ≫ ((operationTransport p hlift hfac f).map φ.1).1 = y'.2.1 :=
    congrArg Subtype.val φ.2
  refine Eq.trans ?_ (congrArg (fun m => (p.map m).2 ≫ _) h)
  refine Eq.trans ?_ (congrArg (· ≫ _) ((congrArg Prod.snd (p.map_comp _ _)).trans (congrArg (_ ≫ ·)
    (congrArg Prod.snd
      (existsUnique_transportMap p hlift hfac f φ.1).choose_spec.1.1)))).symm
  have key : ∀ {A A₁ A' A₁' : CommAlgCat.{u} k} (g : A ⟶ A₁) (h₀ : A' = A) (h₁ : A = A')
      (h₂ : A₁ = A₁') (h₃ : A₁' = A₁),
      eqToHom h₀ ≫ g = (eqToHom h₀ ≫ g ≫ eqToHom h₂) ≫ eqToHom h₃ := by
    rintro A A₁ _ _ g rfl - rfl h₃
    simp
  exact (Category.assoc _ _ _).trans (Eq.trans
    (congrArg (_ ≫ ·) (key _ _ (transportObj_snd p hlift f y.1) _ _))
    (Category.assoc _ _ _).symm)

/-- **The slice of a transport over the points of the algebra of `v`.** -/
def sliceParams : (sliceTotal (V := operationFibre p hlift hfac σ)
      (operationTransport p hlift hfac f) v).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.ofFunctor (coyoneda.obj (op (p.obj v.1).2))).toBasedCategory :=
  ClassicalPrestack.toFunctor (F := coyoneda.obj (op (p.obj v.1).2))
    (sliceParam p hlift hfac f v) fun φ => sliceParam_comp p hlift hfac f v φ

/-- The value of `sliceParams`. -/
theorem valueAt_sliceParams (y : (sliceTotal (V := operationFibre p hlift hfac σ)
    (operationTransport p hlift hfac f) v).obj) :
    ClassicalPrestack.valueAt (sliceParams p hlift hfac f v) y = sliceParam p hlift hfac f v y :=
  Functor.map_id_apply _ _ _

/-- The slice of the transport goes to the points of the algebra by `sliceParams`. -/
theorem sliceMap_comp_sliceToPoints_eq :
    (sliceMap (V := operationFibre p hlift hfac σ) (operationTransport p hlift hfac f) v).comp
        (sliceToPoints (V := operationFibre p hlift hfac σ) v) =
      sliceParams p hlift hfac f v := by
  refine ClassicalPrestack.ext_of_valueAt fun y => ?_
  refine (ClassicalPrestack.valueAt_comp _ _ y).trans
    (Eq.trans ?_ (valueAt_sliceParams p hlift hfac f v y).symm)
  exact congrArg _ (valueAt_sliceToPoints (V := operationFibre p hlift hfac σ) v _)

/-- **A slice of a transport is universally left adjointable when its map to the points of the
algebra is.** -/
theorem isUniversallyLeftAdjointable_deRhamMap_sliceMap_of_sliceParams [Algebra ℚ k]
    [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]
    (H : Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (sliceParams p hlift hfac f v))) :
    Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (sliceMap (V := operationFibre p hlift hfac σ) (operationTransport p hlift hfac f) v)) := by
  exact H.of_square (Prestack.isPointwiseEquivalence_id _)
    (isPointwiseEquivalence_deRhamMap_sliceToPoints (V := operationFibre p hlift hfac σ) v)
    ((Category.id_comp _).trans ((congrArg ClassicalPrestack.deRhamMap
      (sliceMap_comp_sliceToPoints_eq p hlift hfac f v).symm).trans (deRhamMap_comp' _ _)))

end LanglandsTheory.Hecke

end
