import Canon.Lemmas.Bicategory.CompositeEnds
import Canon.Lemmas.Bicategory.OverCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.PresentationHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.SquareValues

/-!
# Values of the homomorphisms of data

A homomorphism of data is a monoidal homomorphism between the deloopings of a fermion. We compute
the values of its squares at lines.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionDatum.Hom.homData`: the monoidal homomorphism.
-/

universe v u

open CategoryTheory MonoidalCategory Limits

namespace FurtherProofs.EmergentFermions.FermionDatum.Hom

open StepDelooping FermionDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  (P : LineCrossing F) {d d' : FermionDatum} (E : d.Hom d')

/-- The monoidal homomorphism of a homomorphism of data, without its laws. -/
noncomputable def homData : Bicategory.MonoidalHomomorphismData (S := tensorAssociator P d.cochain)
    (S' := tensorAssociator P d'.cochain) (d.monoidal P).tensorUnit (d'.monoidal P).tensorUnit :=
  (E.homomorphism P).toMonoidalHomomorphismData

noncomputable instance {A B : FermionDelooping F d.involution} (f : A ⟶ B) [IsLine f] :
    IsLine ((E.homData P).map f) :=
  ⟨IsLine.charge f, IsLine.iso (f := f)⟩

noncomputable instance (A B : FermionDelooping F d.involution) : IsLine ((E.homData P).χApp A B) :=
  ⟨E.cochain.charge A.elt B.elt, Iso.refl _⟩

@[simp] theorem elt_obj (A : FermionDelooping F d.involution) :
    ((E.homData P).obj A).elt = E.map A.elt := rfl

@[simp] theorem charge_map {A B : FermionDelooping F d.involution} (f : A ⟶ B) [IsLine f] :
    IsLine.charge ((E.homData P).map f) = IsLine.charge f := rfl

@[simp] theorem charge_χApp (A B : FermionDelooping F d.involution) :
    IsLine.charge ((E.homData P).χApp A B) = E.cochain.charge A.elt B.elt := rfl

theorem value_map₂ {A B : FermionDelooping F d.involution} {f g : A ⟶ B} [IsLine f] [IsLine g]
    {η : f ⟶ g} {z : ℂ} (h : Value η z) : Value ((E.homData P).map₂ η) z := h

theorem value_mapId (A : FermionDelooping F d.involution) : Value ((E.homData P).mapId A).hom 1 :=
  Value.id (𝟙 ((E.homData P).obj A))

theorem value_ωSquare (A B C : FermionDelooping F d.involution) :
    Value ((E.homData P).ωSquare A B C).hom ((E.scalar A.elt B.elt C.elt)⁻¹ : ℂˣ) :=
  have h : Value ((E.homData P).ωFig A B C).symm.hom (E.scalar A.elt B.elt C.elt) :=
    value_assocCell P E.compares E.scalar A B C
  .congr ((h.inv (Units.mul_inv _)).comp ((Value.associator ((tensorAssociator P
    d'.cochain).tensorHom ((E.homData P).χApp A B) (𝟙 _)) ((E.homData P).χApp _ C)
      ((E.homData P).map _)).inv (one_mul 1))) (mul_one _)

variable {A B C D : FermionDelooping F d.involution}
  {A' B' C' D' : FermionDelooping F d'.involution} {X : A' ⟶ (E.homData P).obj A}
  {Y : B' ⟶ (E.homData P).obj B} {Z : C' ⟶ (E.homData P).obj C} {W : D' ⟶ (E.homData P).obj D}

/-- Squares over a composite are pasted: the homomorphism is strict. -/
theorem compOver_hom {p : A' ⟶ B'} {p' : B' ⟶ C'} {f : A ⟶ B} {f' : B ⟶ C}
    (n : p ≫ Y ≅ X ≫ (E.homData P).map f) (m : p' ≫ Z ≅ Y ≫ (E.homData P).map f') :
    ((E.homData P).toPseudofunctor.compOver n m).hom = (Bicategory.sqVPaste n m).hom :=
  (congrArg ((Bicategory.sqVPaste n m).hom ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans
    (Category.comp_id _)

variable [IsLine X] [IsLine Y] [IsLine Z] [IsLine W] {z z' : ℂ}

variable (X) in
theorem value_idOver : Value ((E.homData P).toPseudofunctor.idOver X).hom 1 :=
  .congr ((Value.leftUnitor X).comp (((Value.rightUnitor X).inv (one_mul 1)).comp
    (((E.value_mapId P A).inv (one_mul 1)).whiskerLeft X))) (by ring)

theorem value_compOver {p : A' ⟶ B'} {p' : B' ⟶ C'} {f : A ⟶ B} {f' : B ⟶ C}
    {n : p ≫ Y ≅ X ≫ (E.homData P).map f} {m : p' ≫ Z ≅ Y ≫ (E.homData P).map f'} [IsLine p]
    [IsLine p'] [IsLine f] [IsLine f'] (hn : Value n.hom z) (hm : Value m.hom z') :
    Value ((E.homData P).toPseudofunctor.compOver n m).hom (z * z') := by
  rw [compOver_hom]
  exact hn.sqVPaste hm

theorem value_tensorSquare (h₀ : ¬ IsZero (𝟙_ M)) {p : A' ⟶ B'} {p' : C' ⟶ D'} {f : A ⟶ B}
    {g : C ⟶ D} {σ : p ≫ Y ≅ X ≫ (E.homData P).map f} {τ : p' ≫ W ≅ Z ≫ (E.homData P).map g}
    [IsLine p] [IsLine p'] [IsLine f] [IsLine g] (hσ : Value σ.hom z) (hτ : Value τ.hom z') :
    Value ((E.homData P).tensorSquare σ τ).hom (sign (IsLine.charge Y * IsLine.charge p' +
      IsLine.charge f * IsLine.charge Z + ((IsLine.charge f + IsLine.charge g) *
        E.cochain.charge A.elt C.elt + E.cochain.twist A.elt * IsLine.charge g)) * (z * z')) :=
  have h : Value ((E.homData P).χNat f g).hom _ :=
    value_χNat P d.cochain d'.cochain E.cochain h₀ f g
  .congr ((Value.tensorNat P d'.cochain hσ hτ).pasteNat h) (by
    rw [charge_map]
    simp only [sign_add]
    ring)

theorem value_ωSquareAt (h₀ : ¬ IsZero (𝟙_ M)) : Value ((E.homData P).ωSquareAt X Y Z).hom
    (sign ((IsLine.charge X + IsLine.charge Y + IsLine.charge Z) *
        d'.cochain.charge A'.elt B'.elt C'.elt + d'.cochain.twist A'.elt B'.elt * IsLine.charge Z +
          E.cochain.charge A.elt B.elt * IsLine.charge Z) *
      ((E.scalar A.elt B.elt C.elt)⁻¹ : ℂˣ)) := by
  have h₁ : Value ((E.homData P).splitLeft X Y Z).hom
      (sign (E.cochain.charge A.elt B.elt * IsLine.charge Z)) :=
    .congr (((Value.associator _ ((tensorAssociator P d'.cochain).tensorHom ((E.homData P).χApp A B)
      (𝟙 _)) ((E.homData P).χApp _ C)).inv (one_mul 1)).comp
        (((Value.tensorator P d'.cochain _ _ _ _).comp
          (Value.tensorHomIso P d'.cochain (.id _) (.rightUnitor Z))).whiskerRight _)) (by simp)
  have h₂ : Value ((E.homData P).splitRight X Y Z).hom 1 :=
    .congr (((Value.associator _ ((tensorAssociator P d'.cochain).tensorHom (𝟙 _)
      ((E.homData P).χApp B C)) ((E.homData P).χApp A _)).inv (one_mul 1)).comp
        (((Value.tensorator P d'.cochain _ _ _ _).comp
          (Value.tensorHomIso P d'.cochain (.rightUnitor X) (.id _))).whiskerRight _)) (by simp)
  have h₃ : Value (Bicategory.pasteNat ((tensorAssociator P d'.cochain).assocNat X Y Z).symm
      ((E.homData P).ωSquare A B C)).hom _ :=
    ((Value.assocNat P d'.cochain h₀ X Y Z).inv (sign_mul_self _)).pasteNat
      (E.value_ωSquare P A B C)
  exact .congr (((h₂.inv (one_mul 1)).whiskerLeft _).comp (h₃.comp (h₁.whiskerRight _))) (by
    simp only [sign_add]
    ring)

end FurtherProofs.EmergentFermions.FermionDatum.Hom
