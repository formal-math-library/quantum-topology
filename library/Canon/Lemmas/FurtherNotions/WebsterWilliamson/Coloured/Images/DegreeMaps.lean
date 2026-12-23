import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.GradedClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedLinear

/-!
# Maps from shifted objects as maps of some degree

The maps from the shift of an object to a complex are the maps of the opposite degree from the
object to the complex. The constructions with cohomology classes are linear.

## Main definitions

* `FurtherNotions.WebsterWilliamson.degreeEquiv R h`: the maps from a shifted object as maps of some
  degree.

## Main results

* `FurtherNotions.WebsterWilliamson.degreeEquiv_comp`,
  `FurtherNotions.WebsterWilliamson.degreeEquiv_map_comp`: composites.
* `FurtherNotions.WebsterWilliamson.sumClass_smul`: multiples of classes.
-/

open CategoryTheory DerivedCategory Abelian WebsterWilliamson QuotientStack
open _root_.StatementNotions.EtaleCohomology _root_.StatementNotions.WebsterWilliamson
open scoped DirectSum

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Degree

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] {R : Type*} [CommRing R]
  [Linear R A] {P Q : A} {X Y : Plus A} {s s' j : ℤ}

variable (A) in
/-- The image of a shifted object in the derived category, with the inverse shift. -/
def unshiftIso (h : s + j = 0) :
    Plus.singleFunctor A 0 ⋙ shiftFunctor _ s ⋙ Plus.ι ⋙ shiftFunctor _ j ≅ singleFunctor A 0 :=
  Functor.isoWhiskerLeft (Plus.singleFunctor A 0)
      (Functor.isoWhiskerRight (Plus.ι.commShiftIso s) (shiftFunctor _ j)) ≪≫
    Functor.isoWhiskerLeft (Plus.singleFunctor A 0 ⋙ Plus.ι) (shiftFunctorCompIsoId _ s j h) ≪≫
      Plus.singleFunctorιIso A 0

variable (R) in
/-- The maps from a shifted object, as maps of some degree in the derived category. -/
def degreeEquiv (h : s + j = 0) : (((Plus.singleFunctor A 0).obj P)⟦s⟧ ⟶ X) ≃ₗ[R]
    ShiftedHom ((singleFunctor A 0).obj P) (Plus.ι.obj X) j :=
  (LinearEquiv.ofBijective ((Plus.ι ⋙ shiftFunctor (DerivedCategory A) j).mapLinearMap R)
    ((Functor.FullyFaithful.ofFullyFaithful (Plus.ι ⋙ shiftFunctor _ j)).map_bijective _ _)).trans
    (Linear.homCongr R ((unshiftIso A h).app P) (.refl _))

variable (h : s + j = 0) (x : ((Plus.singleFunctor A 0).obj P)⟦s⟧ ⟶ X)

theorem degreeEquiv_apply :
    degreeEquiv R h x = (unshiftIso A h).inv.app P ≫ (Plus.ι.map x)⟦j⟧' :=
  Category.comp_id _

/-- A map from a shifted object, followed by a map of complexes. -/
theorem degreeEquiv_comp (f : X ⟶ Y) :
    degreeEquiv R h (x ≫ f) = degreeEquiv R h x ≫ (Plus.ι.map f)⟦j⟧' := by
  rw [degreeEquiv_apply, degreeEquiv_apply, Functor.map_comp, Functor.map_comp, Category.assoc]

/-- The shift of a map, followed by a map from a shifted object. -/
theorem degreeEquiv_map_comp (e : Q ⟶ P) :
    degreeEquiv R h (((Plus.singleFunctor A 0).map e)⟦s⟧' ≫ x) =
      (singleFunctor A 0).map e ≫ degreeEquiv R h x := by
  have h₁ := (unshiftIso A h).inv.naturality e
  rw [degreeEquiv_apply, degreeEquiv_apply, Functor.map_comp, Functor.map_comp, reassoc_of% h₁]

omit h x

/-- A multiple of an extension, as a map between shifted objects. -/
theorem extShift_smul [HasExt.{w} A] {n : ℕ} (r : R) (x : Ext P Q n) (h : s + n = s') :
    extShift (r • x) h = r • extShift x h := by
  have h₁ : extPlus (r • x) = r • extPlus x := (bijective_map_shiftedHom Plus.ι).1
    ((map_extPlus _).trans ((Ext.smul_hom x r).trans ((congrArg (r • ·) (map_extPlus x)).symm.trans
      (ShiftedHom.map_smul r (extPlus x) Plus.ι).symm)))
  rw [extShift, h₁, extShift, between, between, Functor.map_smul, Linear.smul_comp]

end Degree

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] {S T : QuotientStack k} {s : ℤ} (r : ℤ_[ℓ])

/-- Inverse images of multiples of classes. -/
theorem classPull_smul {φ : Map S T} (hφ : φ.IsSmooth)
    {M : Plus (Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))}
    {M' : Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))}
    (ν : (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj M ⟶ M') (x : regularShift F ℓ T s ⟶ M) :
    classPull hφ ν (r • x) = r • classPull hφ ν x := by
  rw [classPull_apply, classPull_apply, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]

variable [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] {b c : ℤ}
  {ε : ℕ} (hs : s + ε = 2 * c)

/-- Multiples of the classes of one degree. -/
theorem pieceClass_smul {n : ℕ} (y : Piece F ℓ S c ε n) :
    pieceClass hs n (r • y) = r • pieceClass hs n y :=
  extShift_smul (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) r y (by push_cast; lia)

/-- Multiples of maps to a twist of the constant sheaf. -/
theorem sumClass_smul (x : regularShift F ℓ S s ⟶ constantTwist F ℓ S b) :
    sumClass hs b (r • x) = r • sumClass hs b x := by
  by_cases hb : ∃ n : ℕ, c + n = b
  · obtain ⟨m, rfl⟩ := hb
    obtain ⟨y, rfl⟩ := (pieceClass hs m).surjective x
    rw [← pieceClass_smul, sumClass_pieceClass, sumClass_pieceClass, map_smul]
  · rw [sumClass_eq_zero hs x hb, sumClass_eq_zero hs _ hb, smul_zero]

end FurtherNotions.WebsterWilliamson
