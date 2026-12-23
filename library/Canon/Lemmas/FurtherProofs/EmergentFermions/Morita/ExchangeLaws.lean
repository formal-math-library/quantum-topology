/-
The laws of the exchange of a module 2-functor with the endofunctors, as squares.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeCocycle
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.FunctorExchangeCocycle
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PassNatural

/-!
# Laws of the exchange with the endofunctors

A module 2-functor `Y` over the endofunctors of a module 2-category is exchanged with every
endofunctor `G`. The exchange is natural in `G`, and the exchange with a composite splits naturally
and coherently into those with the factors.

* `FurtherProofs.EmergentFermions.exchangeSquare_squareComm`: the exchange with a transformation
  is natural in the object.
* `FurtherProofs.EmergentFermions.exchangeSplit_square`: the splitting is natural.
* `FurtherProofs.EmergentFermions.exchangeSplit_cocycle`: the splitting is coherent.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory (pasteNat)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {E : Type u₁} [Bicategory.{w₁, v₁} E]

/-- A square that reads as an identity square relates its readings. -/
theorem overId_of_readsOver {F : D ⥤ᵖ E} {X : D} {z : E} {e e' e₀ : z ⟶ F.obj X}
    {n : 𝟙 z ≫ e' ≅ e ≫ F.map (𝟙 X)} {L : e ≅ e₀} {R : e' ≅ e₀}
    (h : ReadsOver F n (Iso.refl _) (Iso.refl _) L R (F.idOver e₀)) :
    (overId F n).hom ≫ L.hom = R.hom := by
  rw [readsOver_idOver_iff] at h
  simp [overId, h]

/-- The composition constraint after two splittings. -/
theorem core_twoSplittings {a b c d : E} {e e' : a ⟶ d} {p p' : a ⟶ b} {p₁ : a ⟶ c} {q : c ⟶ b}
    {x : b ⟶ d} {y : c ⟶ d} {r : e ⟶ e'} {s : e' ≅ p ≫ x} {t : p ≅ p'} {u : e ≅ p₁ ≫ y}
    {v : y ≅ q ≫ x} {μ : p' ≅ p₁ ≫ q}
    (h : r ≫ (s ≪≫ whiskerRightIso t x).hom =
      (u ≪≫ whiskerLeftIso p₁ v ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso μ.symm x).hom) :
    r ≫ s.hom ≫ (t.hom ≫ μ.hom) ▷ x = u.hom ≫ p₁ ◁ v.hom ≫ (α_ _ _ _).inv := by
  simpa using h =≫ μ.hom ▷ x

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (Y : ModuleTwoFunctor (evalModule k A) (evalModule k A)) {G G' H H' : LinearModuleEnd k A}

/-- The exchange with a transformation is natural in the object. -/
theorem exchangeSquare_squareComm (θ : G ⟶ G') {m m' : M} (x : m ⟶ m') :
    SquareComm (pasteNat (θ.hom.trans.naturality (Y.map x)) (exchangeNat Y G' x))
      (pasteNat (exchangeNat Y G x) (Y.toPseudofunctor.mapSquare (θ.hom.trans.naturality x)))
      (exchangeSquare Y θ m).hom (exchangeSquare Y θ m').hom :=
  SquareComm.inv (exchangeSquare Y θ m).symm (exchangeSquare Y θ m').symm
    ((core_overSquare_iff (F := Y.toPseudofunctor)).1 (exchangeSquare_naturality Y θ x))

/-- The exchange with a transformation is natural in the side. -/
theorem readsOver_exchangeAt_iso (θ : G ⟶ G') {z a : M} {e e₂ : z ⟶ Y.obj a} (i : e ≅ e₂) :
    ReadsOver Y.toPseudofunctor (exchangeAt Y θ e) (Iso.refl _) (Iso.refl _)
      (whiskerRightIso (G.1.map₂Iso i) _) (whiskerRightIso (G'.1.map₂Iso i) _)
      (exchangeAt Y θ e₂) :=
  (readsOver_iff_squareComm (F := Y.toPseudofunctor)
    (L := whiskerRightIso (G.1.map₂Iso i) _) (R := whiskerRightIso (G'.1.map₂Iso i) _)).2
    ((SquareComm.of_legsComm (θ.hom.trans.naturality_naturality i.hom)).whiskerRight
      (exchangeSquare Y θ a))

/-- The exchange with a composite of two endofunctors splits naturally. -/
theorem exchangeSplit_square (f : G ⟶ G') (g : H ⟶ H') (m : M) :
    SquareComm (exchangeSquare Y ((OppEnd.monoidal k A).tensorHom f g) m)
      (Y.toPseudofunctor.compOver (exchangeImage Y G (exchangeSquare Y g m))
        (exchangeAt Y f (Y.χApp H' m)))
      (exchangeSplit Y G H m).hom (exchangeSplit Y G' H' m).hom :=
  (readsOver_iff_squareComm (F := Y.toPseudofunctor)).1
    (((readsOver_exchangeSquare_tensor Y f g m).trans (F := Y.toPseudofunctor)
      (readsOver_actSquare Y f (exchangeSquare Y g m))).congr (F := Y.toPseudofunctor)
        (Category.comp_id _) (Category.comp_id _) rfl rfl)

/-- The exchange with a composite of three endofunctors splits coherently. -/
theorem exchangeSplit_cocycle (G H K : LinearModuleEnd k A) (m : M) :
    (overId (x := K.1.obj (H.1.obj (G.1.obj m))) Y.toPseudofunctor
        (exchangeSquare Y ((LinearModuleEnd.monoidal k A).assocApp G H K) m)).hom ≫
      (exchangeSplit Y K ((OppEnd.monoidal k A).tensorObj H G) m).hom ≫
        (K.1.map₂ (exchangeSplit Y H G m).hom ≫ (K.1.mapComp _ _).hom) ▷
          Y.χApp K (H.1.obj (G.1.obj m)) =
      (exchangeSplit Y ((OppEnd.monoidal k A).tensorObj K H) G m).hom ≫
        _ ◁ (exchangeSplit Y K H (G.1.obj m)).hom ≫ (α_ _ _ _).inv :=
  core_twoSplittings (E := M) (overId_of_readsOver (F := Y.toPseudofunctor)
    (readsOver_exchangeSquare_assocInv Y K H G m))

end FurtherProofs.EmergentFermions

end
