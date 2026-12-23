import Canon.Lemmas.Bicategory.OverPasting
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.Squares
import Canon.Lemmas.FurtherNotions.CentralEnd.UnitHalfBraiding

/-!
# Tensor products of squares over a monoidal homomorphism

The squares between the ends of a monoidal homomorphism between Gray monoids have tensor products,
associators and unitors that are natural and satisfy the pentagon and the triangle.  The tensor
product respects composition when an inner square has identities as sides.

## Main definitions

* `CategoryTheory.Bicategory.MonoidalBicategory.IsGray`: the structural 2-morphisms are equalities.
* `CategoryTheory.Bicategory.Ends H`: the category of the ends of `H`.
-/

universe w u w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory FurtherProofs.MultifusionClassification
open MonoidalHomomorphismData Pseudofunctor
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']

/-- A monoidal bicategory whose structural 1-morphisms are identities and whose structural
2-morphisms are equalities, but for the interchanges, as in a Gray monoid. -/
class MonoidalBicategory.IsGray (S : MonoidalBicategory M) : Prop where
  /-- The tensor product of two identities is an identity. -/
  exists_tensorIdIso (S) (a b : M) : ∃ e, (S.tensorIdIso a b).hom = eqToHom e
  /-- Interchanges with an identity are equalities. -/
  exists_tensorator (S) {a a' a'' b b' b'' : M} (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b')
    (g' : b' ⟶ b'') (h : arr f' = idArr a' ∨ arr g = idArr b) :
    ∃ e, (tensorator S.tensor f f' g g').hom = eqToHom e
  /-- The associator is natural. -/
  exists_assocNat (S) {a a' b b' c c' : M} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    ∃ e, (S.assocNat f g h).hom = eqToHom e
  /-- The left unitor is natural. -/
  exists_lNat (S) {a a' : M} (f : a ⟶ a') : ∃ e, (S.tensorUnit.lNat f).hom = eqToHom e
  /-- The right unitor is natural. -/
  exists_rNat (S) {a a' : M} (f : a ⟶ a') : ∃ e, (S.tensorUnit.rNat f).hom = eqToHom e
  /-- The counits of the right unitor are equalities. -/
  exists_rCounitIso (S) (a : M) : ∃ e, (S.tensorUnit.rCounitIso a).hom = eqToHom e
  /-- The pentagonators are equalities. -/
  exists_pentagonator (S) (a b c d : M) : ∃ e, (S.pentagonator.app a b c d).hom = eqToHom e
  /-- The middle 2-unitors are equalities. -/
  exists_μFig (S) (a b : M) : ∃ e, (S.twoUnitors.μFig a b).hom = eqToHom e
  /-- The associator is an identity. -/
  arr_assocApp (S) (a b c : M) :
    arr (S.assocApp a b c) = idArr (S.tensorObj (S.tensorObj a b) c)
  /-- The left unitor is an identity. -/
  arr_lApp (S) (a : M) : arr (S.tensorUnit.lApp a) = idArr (S.tensorObj S.tensorUnit.unit a)
  /-- The right unitor is an identity. -/
  arr_rApp (S) (a : M) : arr (S.tensorUnit.rApp a) = idArr (S.tensorObj a S.tensorUnit.unit)
  /-- The inverse right unitor is an identity. -/
  arr_rInvApp (S) (a : M) : arr (S.tensorUnit.rInvApp a) = idArr a

open MonoidalBicategory.IsGray

variable {S : MonoidalBicategory M} {S' : MonoidalBicategory M'} (H : MonoidalHomomorphism S S')

/-- The ends of a monoidal 2-functor. -/
abbrev Ends := H.toMonoidalHomomorphismData.toPseudofunctor.OverEnd

namespace Ends

variable {H}

/-- The tensor product of two ends. -/
@[simps]
def tensorObj (e e' : Ends H) : Ends H where
  src := S'.tensorObj e.src e'.src
  tgt := S.tensorObj e.tgt e'.tgt
  mor := H.toMonoidalHomomorphismData.tensorEnd e.mor e'.mor

/-- The tensor product of two squares. -/
def tensorHom {e₁ e₁' e₂ e₂' : Ends H} (f : e₁ ⟶ e₁') (g : e₂ ⟶ e₂') :
    tensorObj e₁ e₂ ⟶ tensorObj e₁' e₂' where
  fst := S'.tensorHom f.fst g.fst
  snd := S.tensorHom f.snd g.snd
  iso := H.toMonoidalHomomorphismData.tensorSquare f.iso g.iso

/-- The associator of ends. -/
def assocHom (e₁ e₂ e₃ : Ends H) :
    tensorObj (tensorObj e₁ e₂) e₃ ⟶ tensorObj e₁ (tensorObj e₂ e₃) where
  fst := S'.assocApp e₁.src e₂.src e₃.src
  snd := S.assocApp e₁.tgt e₂.tgt e₃.tgt
  iso := H.toMonoidalHomomorphismData.ωSquareAt e₁.mor e₂.mor e₃.mor

variable (H) in
/-- The unit end. -/
@[simps]
def unit : Ends H where
  src := S'.tensorUnit.unit
  tgt := S.tensorUnit.unit
  mor := H.ι.hom

/-- The left unitor of ends. -/
def leftHom (e : Ends H) : tensorObj (unit H) e ⟶ e where
  fst := S'.tensorUnit.lApp e.src
  snd := S.tensorUnit.lApp e.tgt
  iso := γSquareAt (H := H.toMonoidalHomomorphismData) e.mor

/-- The right unitor of ends. -/
def rightHom (e : Ends H) : tensorObj e (unit H) ⟶ e where
  fst := S'.tensorUnit.rApp e.src
  snd := S.tensorUnit.rApp e.tgt
  iso := δEndSquareAt (H := H.toMonoidalHomomorphismData) e.mor

/-- The inverse right unitor of ends. -/
def rightInv (e : Ends H) : e ⟶ tensorObj e (unit H) where
  fst := S'.tensorUnit.rInvApp e.src
  snd := S.tensorUnit.rInvApp e.tgt
  iso := δSquareAt (H := H.toMonoidalHomomorphismData) e.mor

variable [S.IsGray] [S'.IsGray]

/-- The tensor product of identities. -/
theorem tensorHom_id (e e' : Ends H) : tensorHom (𝟙 e) (𝟙 e') = 𝟙 (tensorObj e e') :=
  OverEnd.hom_ext_overCell overCell_tensorIdIso (exists_tensorIdIso S' _ _)
    (exists_tensorIdIso S _ _)

/-- The tensor product of composites, when an inner square has identities as sides. -/
theorem tensorHom_comp {e₁ e₁' e₁'' e₂ e₂' e₂'' : Ends H} (f : e₁ ⟶ e₁') (f' : e₁' ⟶ e₁'')
    (g : e₂ ⟶ e₂') (g' : e₂' ⟶ e₂'')
    (h : (arr f'.fst = idArr e₁'.src ∧ arr f'.snd = idArr e₁'.tgt) ∨
      (arr g.fst = idArr e₂.src ∧ arr g.snd = idArr e₂.tgt)) :
    tensorHom f g ≫ tensorHom f' g' = tensorHom (f ≫ f') (g ≫ g') :=
  OverEnd.hom_ext_overCell (overCell_tensorator f.iso f'.iso g.iso g'.iso)
    (exists_tensorator S' _ _ _ _ (h.imp And.left And.left))
    (exists_tensorator S _ _ _ _ (h.imp And.right And.right))

/-- The associator is natural. -/
theorem assocHom_naturality {e₁ e₁' e₂ e₂' e₃ e₃' : Ends H} (f : e₁ ⟶ e₁') (g : e₂ ⟶ e₂')
    (h : e₃ ⟶ e₃') : tensorHom (tensorHom f g) h ≫ assocHom e₁' e₂' e₃' =
      assocHom e₁ e₂ e₃ ≫ tensorHom f (tensorHom g h) :=
  OverEnd.hom_ext_overCell (overCell_assocNat f.iso g.iso h.iso) (exists_assocNat S' _ _ _)
    (exists_assocNat S _ _ _)

/-- The left unitor is natural. -/
theorem leftHom_naturality {e e' : Ends H} (f : e ⟶ e') :
    tensorHom (𝟙 (unit H)) f ≫ leftHom e' = leftHom e ≫ f :=
  OverEnd.hom_ext_overCell (overCell_lNat f.iso) (exists_lNat S' _) (exists_lNat S _)

/-- The right unitor is natural. -/
theorem rightHom_naturality {e e' : Ends H} (f : e ⟶ e') :
    tensorHom f (𝟙 (unit H)) ≫ rightHom e' = rightHom e ≫ f :=
  OverEnd.hom_ext_overCell (overCell_rNat f.iso) (exists_rNat S' _) (exists_rNat S _)

/-- The inverse right unitor is a right inverse. -/
theorem rightInv_rightHom (e : Ends H) : rightInv e ≫ rightHom e = 𝟙 e :=
  OverEnd.hom_ext_overCell (overCell_rCounit (H := H.toMonoidalHomomorphismData))
    (exists_rCounitIso S' _) (exists_rCounitIso S _)

/-- The pentagon of ends. -/
theorem pentagon (e₁ e₂ e₃ e₄ : Ends H) :
    tensorHom (assocHom e₁ e₂ e₃) (𝟙 e₄) ≫ assocHom e₁ (tensorObj e₂ e₃) e₄ ≫
        tensorHom (𝟙 e₁) (assocHom e₂ e₃ e₄) =
      assocHom (tensorObj e₁ e₂) e₃ e₄ ≫ assocHom e₁ e₂ (tensorObj e₃ e₄) :=
  OverEnd.hom_ext_overCell
    (overCell_pentagonator (H := H.toMonoidalHomomorphismData) H.hta1 e₁.mor e₂.mor e₃.mor e₄.mor)
    (exists_pentagonator S' _ _ _ _) (exists_pentagonator S _ _ _ _)

/-- The triangle of ends. -/
theorem triangle (e₁ e₂ : Ends H) :
    tensorHom (rightInv e₁) (𝟙 e₂) ≫ assocHom e₁ (unit H) e₂ ≫ tensorHom (𝟙 e₁) (leftHom e₂) =
      𝟙 (tensorObj e₁ e₂) :=
  OverEnd.hom_ext_overCell
    (overCell_middle (H := H.toMonoidalHomomorphismData) H.hta2 e₁.mor e₂.mor)
    (exists_μFig S' _ _) (exists_μFig S _ _)

end Ends

end CategoryTheory.Bicategory
