import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.HigherCat.GammaMonoidFunctor
import Canon.Lemmas.FurtherNotions.FunctorCategorySpace

/-!
# Theories with values in a commutative monoid are strict

A commutative monoid is a symmetric monoidal higher category with identity morphisms only.  Every
symmetric monoidal functor to it comes from a map of `Γ`-objects.

## Main results

* `FurtherNotions.FramedPoints.exists_ofNatTrans_eq`: the statement.
* `FurtherNotions.FramedPoints.subsingleton_obj`: if there is one map, there is one functor.
-/

open CategoryTheory CartesianMonoidalCategory Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FurtherNotions.FramedPoints

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {M : Type} [AddCommMonoid M]

/-- The walking object has one cell at every level, so it may be left out of a product. -/
theorem isIso_fst_cell (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    IsIso (fst (Functor.uncurry.obj A) (CategoryTheory.Prod.snd SegalGamma _ ⋙
      (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n))) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun d => (NatTrans.isIso_iff_isIso_app _).2 fun q =>
    (isIso_iff_bijective _).2 ⟨?_, fun x => ⟨(x, ULift.up (Quot.mk _ (toZero d.2.unop))), rfl⟩⟩
  rintro ⟨x, c⟩ ⟨x', c'⟩ h
  exact Prod.ext h (ULift.ext _ _ ((subsingleton_cellSet_zeroIndex n d.2).elim _ _))

/-- A symmetric monoidal functor to a commutative monoid comes from a map of `Γ`-objects. -/
theorem exists_ofNatTrans_eq
    (T : (symmMonoidalFun A ((gammaConst n).obj (AddCommMonCat.of M))).Obj) :
    ∃ f : A ⟶ (gammaConst n).obj (AddCommMonCat.of M), symmMonoidalFun.ofNatTrans f = T := by
  obtain ⟨α, hα⟩ := FunctorCategorySpace.exists_eq_ofNatTrans
    (Q := CategoryTheory.Prod.fst _ _ ⋙ gammaSet.obj (AddCommMonCat.of M)) T
  obtain rfl : T = coherentNat.ofNatTrans α := Subtype.ext hα
  have := isIso_fst_cell A
  obtain ⟨f, hf⟩ := Functor.uncurry.map_surjective
    (X := A) (Y := (gammaConst n).obj (AddCommMonCat.of M)) (inv (fst _ _) ≫ α)
  exact ⟨f, congrArg coherentNat.ofNatTrans
    ((congrArg (fst _ _ ≫ ·) hf).trans (IsIso.hom_inv_id_assoc _ α))⟩

/-- If there is one map of `Γ`-objects to a commutative monoid, there is one symmetric monoidal
functor. -/
theorem subsingleton_obj (h : Subsingleton (A ⟶ (gammaConst n).obj (AddCommMonCat.of M))) :
    Subsingleton (symmMonoidalFun A ((gammaConst n).obj (AddCommMonCat.of M))).Obj :=
  ⟨fun T T' => by
    obtain ⟨f, rfl⟩ := exists_ofNatTrans_eq T
    obtain ⟨f', rfl⟩ := exists_ofNatTrans_eq T'
    rw [Subsingleton.elim f f']⟩

end FurtherNotions.FramedPoints

end
