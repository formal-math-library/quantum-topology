/-
Three half-braided endofunctors pass each other, at an object.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.TriplePass
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeFunctor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TensorBraidingReading

/-!
# Three half-braided endofunctors in the opposite order

Let `X`, `Y` and `Z` be half-braided endofunctors of a module 2-category and `m` an object. There
are two ways from `X (Y (Z m))` to `Z (Y (X m))`: first `Y` passes `X` and then `Z` passes the
composite of the two, or first `Z` passes `Y` and then the composite of `Y` and `Z` passes `X`. They
agree by the half-braiding of `Z`.

* `FurtherProofs.EmergentFermions.tripleBraid`: the comparison.
* `FurtherProofs.EmergentFermions.reads_triplePass`: it is the comparison of the two orders for
  half-braided objects, at an object.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- The comparison of the two orders, read along trivial associators. -/
theorem core_readsTriplePass {o₀ o₁ o₂ o₃ o₄ : Q} {T t : o₀ ⟶ o₁} {E' e' : o₁ ⟶ o₂} {A₂ : o₂ ⟶ o₂}
    {E : o₀ ⟶ o₃} {T₃ r : o₃ ⟶ o₂} {Bi A₀ : o₀ ⟶ o₀} {C₁ Ci : o₃ ⟶ o₃} {U p : o₀ ⟶ o₄}
    {A₁ : o₄ ⟶ o₄} {T₂ q : o₄ ⟶ o₃} (eT : T ≅ t) (eE' : E' ≅ e') (a₂ : A₂ ≅ 𝟙 o₂) (bi : Bi ≅ 𝟙 o₀)
    (a₀ : A₀ ≅ 𝟙 o₀) (eE : E ≅ p ≫ q) (c₁ : C₁ ≅ 𝟙 o₃) (ci : Ci ≅ 𝟙 o₃) (eU : U ≅ p)
    (a₁ : A₁ ≅ 𝟙 o₄) (e₂ : T₂ ≅ q) (e₃ : T₃ ≅ r) (N : T ≫ E' ≅ E ≫ T₃) (ε : Bi ≫ A₀ ≅ 𝟙 o₀)
    (u₁ : 𝟙 o₃ ≅ C₁ ≫ Ci) (R : A₀ ≫ E ≫ C₁ ≅ U ≫ A₁ ≫ T₂) (κ : t ≫ e' ≅ (p ≫ q) ≫ r)
    (hN : Reads N.hom (readComp eT eE') (readComp eE e₃) κ.hom)
    (hε : Reads ε.hom (readComp bi a₀) (Iso.refl _) (λ_ (𝟙 o₀)).hom)
    (hu : Reads u₁.hom (Iso.refl _) (readComp c₁ ci) (λ_ (𝟙 o₃)).symm.hom)
    (hR : Reads R.hom (readComp a₀ (readComp eE c₁)) (readComp eU (readComp a₁ e₂))
      (λ_ _ ≪≫ ρ_ _ ≪≫ whiskerLeftIso p (λ_ q).symm).hom) :
    Reads (show T ≫ E' ≫ A₂ ≅ Bi ≫ U ≫ A₁ ≫ T₂ ≫ Ci ≫ T₃ ≫ A₂ from
      Iso.refl _ ≪⊗≫ whiskerRightIso N A₂ ≪⊗≫ whiskerRightIso ε.symm (E ≫ T₃ ≫ A₂) ≪⊗≫
        whiskerLeftIso (Bi ≫ A₀ ≫ E) (whiskerRightIso u₁ (T₃ ≫ A₂)) ≪⊗≫
        whiskerLeftIso Bi (whiskerRightIso R (Ci ≫ T₃ ≫ A₂)) ≪⊗≫ Iso.refl _).hom
      (readComp eT (readComp eE' a₂))
      (readComp bi (readComp eU (readComp a₁ (readComp e₂ (readComp ci (readComp e₃ a₂))))))
      (𝟙 _ ⊗≫ κ.hom ⊗≫ 𝟙 _) := by
  simp only [bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.id_comp, Category.comp_id,
    Category.assoc]
  apply Reads.of_eq
  case e => rfl
  case h =>
    repeat' first
      | with_reducible exact hR
      | with_reducible exact hu
      | with_reducible exact hN
      | with_reducible exact Reads.inv hε
      | with_reducible exact Reads.associator
      | with_reducible exact Reads.associator_inv
      | with_reducible exact Reads.leftUnitor
      | with_reducible exact Reads.leftUnitor_inv
      | with_reducible exact Reads.id
      | with_reducible apply Reads.comp
      | with_reducible apply Reads.whiskerLeft
      | with_reducible apply Reads.whiskerRight
  case e' =>
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
    bicategory

/-- The composite of the last factors is not read. -/
theorem core_readsTripleEnd {o₀ o₁ o₂ o₃ o₄ : Q} {ω₀ : o₀ ⟶ o₂} {t : o₀ ⟶ o₁} {e' : o₁ ⟶ o₂}
    {Bi : o₀ ⟶ o₀} {U p : o₀ ⟶ o₄} {q : o₄ ⟶ o₃} {r : o₃ ⟶ o₂} {H : o₄ ⟶ o₂}
    {s : ω₀ ≅ t ≫ e' ≫ 𝟙 o₂} {bi : Bi ≅ 𝟙 o₀} {eU : U ≅ p} {ω : ω₀ ⟶ Bi ≫ U ≫ H}
    {l : H ≅ 𝟙 o₄ ≫ q ≫ 𝟙 o₃ ≫ r ≫ 𝟙 o₂} {N : t ≫ e' ≅ (p ≫ q) ≫ r}
    (h : Reads ω s (readComp bi (readComp eU l)) (𝟙 _ ⊗≫ N.hom ⊗≫ 𝟙 _)) {l' : H ≅ q ≫ r}
    (hl : l' = l ≪≫ readDrop q r) {κ : t ≫ e' ≅ p ≫ H}
    (hκ : κ = N ≪≫ α_ p q r ≪≫ whiskerLeftIso p l'.symm) :
    Reads ω s (readComp bi (readComp eU (Iso.refl H)))
      (t ◁ (ρ_ e').hom ≫ κ.hom ≫ (λ_ (p ≫ H)).inv) := by
  subst hl hκ
  have hd : (readComp bi (readComp eU (Iso.refl H))).hom =
      (readComp bi (readComp eU l)).hom ≫ 𝟙 o₀ ◁ (p ◁ l.inv) := by
    simp [readComp]
  unfold Reads at h ⊢
  rw [hd, ← Category.assoc, h, Category.assoc]
  congr 1
  simp only [readDrop, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  bicategory

/-- A cell reads as its square with one end replaced. -/
theorem core_readsSquareEnd {p q p' q' : Q} {F f : p ⟶ q} {G g : p' ⟶ q'} {l : q ⟶ q'}
    {l₀ l₀' : p ⟶ p'} (rf : F ≅ f) (rg : G ≅ g) (γ : F ≫ l ≅ l₀ ≫ G) (s : l₀ ≅ l₀') :
    Reads γ.hom (readComp rf (Iso.refl l)) (readComp s rg)
      ((whiskerRightIso rf.symm l ≪≫ γ ≪≫ whiskerLeftIso l₀ rg) ≪≫ whiskerRightIso s g).hom := by
  simp [Reads, readComp, whisker_exchange]

end Plain

open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (X Y Z : HalfBraided (LinearModuleEnd.monoidal k A)) (m : M)

/-- Three half-braided endofunctors in the opposite order, at an object. -/
def tripleBraid :
    sharpApp Y X.obj (Z.obj.1.obj m) ≫
        sharpApp Z ((LinearModuleEnd.monoidal k A).tensorObj X.obj Y.obj) m ≅
      X.obj.1.map (sharpApp Z Y.obj m) ≫
        (tensorFamily Y.braiding.app Z.braiding.app X.obj).hom.trans.app m :=
  exchangeSquare (sharpFunctor Z) (Y.braiding.app X.obj) m ≪≫
    whiskerRightIso (exchangeSplit (sharpFunctor Z) X.obj Y.obj m) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (readTensorBraiding Y Z X.obj m).symm

/-- The comparison consists of the square and the splitting of a half-braiding. -/
theorem tripleBraid_eq : tripleBraid X Y Z m =
    sharpSquare Z (Y.braiding.app X.obj) m ≪≫ whiskerRightIso (sharpSplit Z Y.obj X.obj m) _ ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ (readTensorBraiding Y Z X.obj m).symm := by
  rw [tripleBraid, exchangeSquare_sharpFunctor, exchangeSplit_sharpFunctor]
  rfl

/-- **The comparison of the two orders at an object.** -/
theorem reads_triplePass :
    Reads (cellApp k A (triplePass Z.braiding.squares Z.braiding.monoidality Y.braiding.app
        X.obj).hom m)
      (readComp (OppEnd.readRight k A (Y.braiding.app X.obj) Z.obj m)
        (readComp (Iso.refl (sharpApp Z ((LinearModuleEnd.monoidal k A).tensorObj X.obj Y.obj) m))
          (Iso.refl (𝟙 _))))
      (readComp (readInvAssoc k A Z.obj Y.obj X.obj m)
        (readComp (OppEnd.readLeft k A X.obj (Z.braiding.app Y.obj) m) (Iso.refl _)))
      (sharpApp Y X.obj (Z.obj.1.obj m) ◁ (ρ_ _).hom ≫ (tripleBraid X Y Z m).hom ≫
        (λ_ _).inv) := by
  have hN : Reads (cellApp k A (Z.braiding.squares (Y.braiding.app X.obj)).hom m)
      (readComp (OppEnd.readRight k A (Y.braiding.app X.obj) Z.obj m) (Iso.refl _))
      (readComp (sharpSplit Z Y.obj X.obj m) (OppEnd.readLeft k A Z.obj (Y.braiding.app X.obj) m))
      (sharpSquare Z (Y.braiding.app X.obj) m ≪≫
        whiskerRightIso (sharpSplit Z Y.obj X.obj m) _).hom :=
    core_readsSquareEnd (Q := M) _ _ (cellIso k A (Z.braiding.squares (Y.braiding.app X.obj)) m) _
  have h := core_readsTriplePass (Q := M) (OppEnd.readRight k A (Y.braiding.app X.obj) Z.obj m)
    (Iso.refl _) (Iso.refl _) (readInvAssoc k A Z.obj Y.obj X.obj m) (Iso.refl _)
    (sharpSplit Z Y.obj X.obj m) (Iso.refl _) (readInvAssoc k A Y.obj X.obj Z.obj m)
    (OppEnd.readLeft k A X.obj (Z.braiding.app Y.obj) m) (Iso.refl _)
    (OppEnd.readRight k A (Z.braiding.app X.obj) Y.obj m)
    (OppEnd.readLeft k A Z.obj (Y.braiding.app X.obj) m)
    (cellIso k A (Z.braiding.squares (Y.braiding.app X.obj)) m)
    (cellIso k A ((LinearModuleEnd.monoidal k A).assocCounitIso Z.obj Y.obj X.obj) m)
    (cellIso k A ((LinearModuleEnd.monoidal k A).assocUnitIso Y.obj X.obj Z.obj) m)
    (cellIso k A (Z.braiding.monoidality Y.obj X.obj) m)
    (sharpSquare Z (Y.braiding.app X.obj) m ≪≫ whiskerRightIso (sharpSplit Z Y.obj X.obj m) _)
    hN (reads_endAssocCounit k A Z.obj Y.obj X.obj m) (reads_endAssocUnit k A Y.obj X.obj Z.obj m)
    (reads_sharpSplit Z Y.obj X.obj m)
  exact core_readsTripleEnd (Q := M) h (readTensorBraiding_eq Y Z X.obj m)
    ((tripleBraid_eq X Y Z m).trans (Iso.trans_assoc _ _ _).symm)

end FurtherProofs.EmergentFermions

end
