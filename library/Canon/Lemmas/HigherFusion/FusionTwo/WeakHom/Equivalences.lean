import Canon.Lemmas.Bicategory.IdentityTransformation
import Canon.Lemmas.Bicategory.UnitsAlong
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.Transport

/-!
# Equivalence of weak compatible monoidal equivalences

Weak compatible monoidal equivalences that differ by a compatible monoidal transformation with
equivalences as components are equivalent. This is an equivalence relation.

## Main definitions

* `HigherFusion.IdentifiedMultifusion.WeakHom.centralSquare` and `centreSquare`: the compatibilities
  as squares.
* `HigherFusion.IdentifiedMultifusion.WeakHom.Equivalence.refl` and `comp`: identities and
  composites.
* `HigherFusion.IdentifiedMultifusion.WeakHom.setoid`: the equivalence relation.
-/

universe w v u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory
open SymBicatGeneral (idMTD compMTD)
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.IdentifiedMultifusion.WeakHom

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F]
  [Linear k F] [MonoidalCategory F] [BraidedCategory F] {π : E ⥤ F} [π.Braided]
  {X Y : IdentifiedMultifusion.{w, u} (k := k) π} (H : WeakHom X Y)

/-- The square of the compatibility on central endomorphisms. -/
abbrev centralSquare (e : E) :
    (Y.toCentralCat.central.fn 0).obj e ≫ H.hom.ι.hom ≅
      H.hom.ι.hom ≫ H.hom.map ((X.toCentralCat.central.fn 0).obj e) :=
  H.hom.ι.conjSquare (H.centralIso.app e)

/-- The square of the compatibility on Müger centres. -/
abbrev centreSquare (z : F) :
    Y.identification.centre.obj z ≫ H.hom.ι.hom ≅
      H.hom.ι.hom ≫ H.hom.map (X.identification.centre.obj z) :=
  H.hom.ι.conjSquare (H.centreIso.app z)

namespace Equivalence

variable {H} {K L : WeakHom X Y}

/-- A monoidal transformation with equivalences as components, along which the squares of the
compatibilities correspond, is an equivalence. -/
def ofSquares (θ : MonoidalTransformation H.hom K.hom)
    (hθ : ∀ a, Bicategory.IsEquivalence (θ.app a))
    (h₁ : ∀ e, θ.toMonoidalTransformationData.UnitsAlong (H.centralSquare e) (K.centralSquare e))
    (h₂ : ∀ z, θ.toMonoidalTransformationData.UnitsAlong (H.centreSquare z) (K.centreSquare z)) :
    Equivalence H K where
  trans := θ
  isEquivalence := hθ
  central e := (MonoidalTransformationData.unitsAlong_conjSquare_iff _ _ _).1 (h₁ e)
  centre z := (MonoidalTransformationData.unitsAlong_conjSquare_iff _ _ _).1 (h₂ z)

variable (θ : Equivalence H K)

/-- The squares of the compatibilities on central endomorphisms correspond. -/
theorem central_along (e : E) : θ.trans.toMonoidalTransformationData.UnitsAlong
    (H.centralSquare e) (K.centralSquare e) :=
  (MonoidalTransformationData.unitsAlong_conjSquare_iff _ _ _).2 (θ.central e)

/-- The squares of the compatibilities on Müger centres correspond. -/
theorem centre_along (z : F) : θ.trans.toMonoidalTransformationData.UnitsAlong
    (H.centreSquare z) (K.centreSquare z) :=
  (MonoidalTransformationData.unitsAlong_conjSquare_iff _ _ _).2 (θ.centre z)

variable (H) in
/-- The identity. -/
def refl : Equivalence H H :=
  ofSquares (.ofData (idMTD _) (SymBicatGeneral.isMonoidalTransformation_idMTD _))
    (fun _ => Bicategory.IsEquivalence.id _)
    (fun _ => MonoidalTransformationData.unitsAlong_id _)
    fun _ => MonoidalTransformationData.unitsAlong_id _

/-- The composite of two equivalences. -/
def comp (ψ : Equivalence K L) : Equivalence H L :=
  ofSquares (.ofData (compMTD _ _) (SymBicatGeneral.isMonoidalTransformation_compMTD _ _
      θ.trans.isMonoidalTransformation ψ.trans.isMonoidalTransformation))
    (fun a => (θ.isEquivalence a).comp (ψ.isEquivalence a))
    (fun e => (MonoidalTransformationData.unitsAlong_comp_iff (θ.central_along e)).2
      (ψ.central_along e))
    fun z => (MonoidalTransformationData.unitsAlong_comp_iff (θ.centre_along z)).2
      (ψ.centre_along z)

include θ in
/-- Equivalences have inverses. -/
theorem nonempty_symm : Nonempty (Equivalence K H) := by
  obtain ⟨ψ, e, ht, hu, hψ⟩ := SymBicatGeneral.exists_rightInverse
    θ.trans.toMonoidalTransformationData θ.isEquivalence
  exact ⟨ofSquares (.ofData ψ (SymBicatGeneral.isMonoidalTransformation_of_comp _ θ.isEquivalence ψ
    θ.trans.isMonoidalTransformation (e.isMonoidalTransformation ht hu
      (SymBicatGeneral.isMonoidalTransformation_idMTD _)))) hψ
    (fun z => (θ.central_along z).inv e hu) fun z => (θ.centre_along z).inv e hu⟩

end Equivalence

/-- Equivalence of weak compatible monoidal equivalences is an equivalence relation. -/
instance setoid (X Y : IdentifiedMultifusion.{w, u} (k := k) π) : Setoid (WeakHom X Y) where
  r H K := Nonempty (Equivalence H K)
  iseqv := ⟨fun H => ⟨.refl H⟩, fun ⟨θ⟩ => θ.nonempty_symm, fun ⟨θ⟩ ⟨ψ⟩ => ⟨θ.comp ψ⟩⟩

end HigherFusion.IdentifiedMultifusion.WeakHom
