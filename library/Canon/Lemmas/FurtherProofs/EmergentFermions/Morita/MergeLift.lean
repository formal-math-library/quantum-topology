/-
The comparison of a composite of half-braided endofunctors with their tensor product passes the
module 2-functors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.Merging
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SharpBraiding
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TensorBraidingExchange
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TensorFamilySquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TurnedSquares

/-!
# The cells over the comparison with the tensor product

Two half-braided endofunctors `X` and `Y` pass the module 2-functors `T` over the endofunctors, and
so does their tensor product. The exchange of `T` with the composite `X Y` splits into those with
`X` and `Y`. So the comparison of the composite with the tensor product commutes with the passings.

* `FurtherProofs.EmergentFermions.actionSquare_passFamily`: passing `T` with `X` and `Y` one
  after the other, as squares.
* `FurtherProofs.EmergentFermions.mergeLift`: the cells over the comparison.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory (pasteNat)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] {E : Type u₂} [Bicategory.{w₂, v₂} E] {F : D ⥤ᵖ E}

/-- A square whose ends are replaced reads along what remains of a reading. -/
theorem readsOver_conjSquare {z w : E} {X Y : D} {e e₁ e₂ : z ⟶ F.obj X} {e' e₁' e₂' : w ⟶ F.obj Y}
    {u u₀ : z ⟶ w} {p p₀ : X ⟶ Y} {n : u ≫ e' ≅ e ≫ F.map p} {N : u₀ ≫ e₂' ≅ e₂ ≫ F.map p₀}
    {eu : u ≅ u₀} {ep : p ≅ p₀} {L : e ≅ e₁} {L' : e₁ ≅ e₂} {R : e' ≅ e₁'} {R' : e₁' ≅ e₂'}
    (h : ReadsOver F n eu ep (L ≪≫ L') (R ≪≫ R') N) :
    ReadsOver F (Bicategory.conjSquare n L R) eu ep L' R' N := by
  simp only [ReadsOver, Reads, readComp, Bicategory.conjSquare, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Bicategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc] at h ⊢
  rw [h, whisker_exchange_assoc, Bicategory.whiskerLeft_inv_hom_assoc]

/-- A comparison next to an identity square. -/
theorem core_underUnit_idNat {a : D} {b c : E} {q r : F.obj a ⟶ b} (e : q ≅ r) (f : b ⟶ c) :
    pasteNat (underUnit F e) (idNat f).symm = underUnit F (whiskerRightIso e f) := by
  ext
  simp [underUnit, pasteNat, idNat]

/-- The image of the square of an isomorphism, next to a square over an identity. -/
theorem core_pasteNat_squareOfIso {z : E} {a b : D} {q r : a ⟶ b} {u : a ⟶ a} {w w' : z ⟶ z}
    {x : z ⟶ F.obj a} {κ : w ≫ x ≅ x ≫ F.map u} {i : u ≅ 𝟙 a} {j : w ≅ w'} {j' : w' ≅ 𝟙 z}
    (hκ : F.OverCell κ (F.idOver x) (j.hom ≫ j'.hom) i.hom) (e : q ≅ r) :
    LegsComm (pasteNat κ (F.mapSquare (squareOfIso i e)))
      (squareOfIso j' (whiskerLeftIso x (F.map₂Iso e))) j.hom (F.mapId b).hom := by
  have h : κ.hom ≫ x ◁ (F.map₂Iso i ≪≫ F.mapId a).hom =
      (j.hom ≫ j'.hom) ▷ x ≫ (λ_ x).hom ≫ (ρ_ x).inv :=
    Pseudofunctor.overCell_idOver_iff.1 hκ
  unfold LegsComm
  rw [core_mapSquare_squareOfIso]
  generalize F.map₂Iso i ≪≫ F.mapId a = J at h ⊢
  simp only [pasteNat, squareOfIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (κ.hom ≫ x ◁ J.hom) ▷ F.map q ⊗≫ x ◁ (F.map₂Iso e).hom ⊗≫
          (x ≫ F.map r) ◁ ((F.mapId b).inv ≫ (F.mapId b).hom) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [h, Iso.inv_hom_id]
      bicategory

/-- 2-morphisms between the legs of the first of two squares. -/
theorem underComp_legsComm_left {X Y Z : D} {x y z : E} {h : F.obj X ⟶ x} {h' : F.obj Y ⟶ y}
    {h'' : F.obj Z ⟶ z} {u u₀ : X ⟶ Y} {v : Y ⟶ Z} {u' u₀' : x ⟶ y} {v' : y ⟶ z}
    {N : F.map u ≫ h' ≅ h ≫ u'} {N₀ : F.map u₀ ≫ h' ≅ h ≫ u₀'} {t : u ⟶ u₀} {t' : u' ⟶ u₀'}
    (hN : LegsComm N N₀ (F.map₂ t) t') (K : F.map v ≫ h'' ≅ h' ≫ v') :
    LegsComm (underComp F N K) (underComp F N₀ K) (F.map₂ (t ▷ v)) (t' ▷ v') :=
  (underComp_legsComm hN ((LegsComm.refl K).of_eq (F.map₂_id v).symm rfl)).of_eq
    (congrArg F.map₂ (by simp)) (by simp)

/-- A square that corresponds to another one in three steps. -/
theorem core_legsThrough {a b : D} {o p : E} {x : F.obj a ⟶ o} {y : F.obj b ⟶ p}
    {f f₀ f₁ f₂ f₃ f₄ : a ⟶ b} {u u₀ u₁ u₂ u₃ u₄ : o ⟶ p} {n : F.map f ≫ y ≅ x ≫ u}
    {n₁ : F.map f₁ ≫ y ≅ x ≫ u₁} {n₂ : F.map f₂ ≫ y ≅ x ≫ u₂} {n₃ : F.map f₃ ≫ y ≅ x ≫ u₃}
    {q : f ≅ f₀} {q' : u ≅ u₀} {r : f₀ ≅ f₁} {r' : u₀ ≅ u₁} {s : f₁ ≅ f₂} {s' : u₁ ≅ u₂}
    {t : f₃ ≅ f₄} {t' : u₃ ≅ u₄} {l : f₄ ≅ f₂} {l' : u₄ ≅ u₂}
    (h₁ : LegsComm n n₁ (F.map₂ q.hom ≫ F.map₂ r.hom) (q'.hom ≫ r'.hom))
    (h₂ : LegsComm n₁ n₂ (F.map₂ s.hom) s'.hom)
    (h₃ : LegsComm n₃ n₂ (F.map₂ t.hom ≫ F.map₂ l.hom) (t'.hom ≫ l'.hom)) :
    LegsComm n n₃ (F.map₂ (q ≪≫ r ≪≫ s ≪≫ (t ≪≫ l).symm).hom)
      (q' ≪≫ r' ≪≫ s' ≪≫ (t' ≪≫ l').symm).hom :=
  (h₁.comp (h₂.comp (LegsComm.inv (F.map₂Iso (t ≪≫ l)) (t' ≪≫ l')
    (h₃.of_eq (F.map₂_comp _ _).symm rfl)))).of_eq
      (by simp only [Iso.trans_hom, Iso.symm_hom, F.map₂_comp, Category.assoc]; rfl) (by simp)

/-- A 2-morphism in three steps is natural if each of them is. -/
theorem core_squareThrough {a a' b b' : E} {u : a ⟶ a'} {v : b ⟶ b'} {f f₀ f₁ f₂ f₃ f₄ : a ⟶ b}
    {g g₀ g₁ g₂ g₃ g₄ : a' ⟶ b'} {n : u ≫ g ≅ f ≫ v} {n₁ : u ≫ g₁ ≅ f₁ ≫ v}
    {n₂ : u ≫ g₂ ≅ f₂ ≫ v} {n₃ : u ≫ g₃ ≅ f₃ ≫ v} {q : f ≅ f₀} {q' : g ≅ g₀} {r : f₀ ≅ f₁}
    {r' : g₀ ≅ g₁} {s : f₁ ≅ f₂} {s' : g₁ ≅ g₂} {t : f₃ ≅ f₄} {t' : g₃ ≅ g₄} {l : f₄ ≅ f₂}
    {l' : g₄ ≅ g₂} (h₁ : SquareComm n n₁ (q.hom ≫ r.hom) (q'.hom ≫ r'.hom))
    (h₂ : SquareComm n₁ n₂ s.hom s'.hom) (h₃ : SquareComm n₃ n₂ (t.hom ≫ l.hom) (t'.hom ≫ l'.hom)) :
    SquareComm n n₃ (q ≪≫ r ≪≫ s ≪≫ (t ≪≫ l).symm).hom (q' ≪≫ r' ≪≫ s' ≪≫ (t' ≪≫ l').symm).hom := by
  have h := h₁.comp (h₂.comp (SquareComm.inv (t ≪≫ l) (t' ≪≫ l') h₃))
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc] using h

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (L : CentreLaws (LinearModuleEnd.monoidal k A)) (X Y : HalfBraided (LinearModuleEnd.monoidal k A))

/-- The half-braiding of a tensor product, exchanged, is pasted from those of the factors. -/
theorem readsOver_passedSquare_tensor (T : ModuleTwoFunctor (evalModule k A) (evalModule k A))
    (G : LinearModuleEnd k A) (m : M) :
    ReadsOver T.toPseudofunctor (passedSquare (L.tensor.obj (Y, X)) T G m)
      (readTensorBraiding Y X G (T.obj m)) (readTensorBraiding Y X G m)
      (whiskerRightIso (G.1.map₂Iso (exchangeSplit T X.obj Y.obj m)) _)
      (whiskerLeftIso (X.obj.1.map (Y.obj.1.map (T.χApp G m)))
          (exchangeSplit T X.obj Y.obj (G.1.obj m)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (X.obj.1.mapComp _ _).symm _)
      (T.toPseudofunctor.compOver (exchangedRight T (X.braiding.app G) Y.obj m)
        (exchangeImage T X.obj (passedSquare Y T G m))) :=
  readsOver_conjSquare (D := M) (E := M) (F := T.toPseudofunctor)
    (readsOver_exchangeSquare_tensorFamily T Y X G m)

variable (T : LinearModuleEnd k (evalModule k A)) (G : LinearModuleEnd k A) (m : M)

/-- The square of the comparison. -/
theorem actionSquare_sharpMerge : actionSquare (sharpMerge L X Y).hom G m =
    underUnit (P := M) (D := M) G.1.toPseudofunctor (readTensorBraiding X Y G m) :=
  comparisonSquare_merge L X Y G m

/-- The square of the comparison before an identity. -/
theorem legsComm_sharpMerge_right :
    LegsComm (actionSquare ((OppEnd.monoidal k (evalModule k A)).tensorHom
        (sharpMerge L Y X) (𝟙 T)).hom G m)
      (underUnit (P := M) (D := M) G.1.toPseudofunctor (whiskerRightIso
        (readTensorBraiding Y X G (T.1.obj m)) (X.obj.1.map (Y.obj.1.map (T.1.χApp G m)))))
      (G.1.map₂ (OppEnd.readRight k (evalModule k A) (sharpMerge L Y X) T m).hom)
      (OppEnd.readRight k (evalModule k A) (sharpMerge L Y X) T (G.1.obj m)).hom := by
  have h := actionSquare_tensorRight (sharpMerge L Y X) T G m
  rw [actionSquare_sharpMerge] at h
  exact (core_underUnit_idNat (D := M) (E := M) _ _) ▸ h

/-- The square of the comparison after an identity. -/
theorem legsComm_sharpMerge_left :
    LegsComm (actionSquare ((OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 T)
        (sharpMerge L Y X)).hom G m)
      (underUnit (P := M) (D := M) G.1.toPseudofunctor (whiskerLeftIso
        (T.1.χApp G (X.obj.1.obj (Y.obj.1.obj m))) (T.1.map₂Iso (readTensorBraiding Y X G m))))
      (G.1.map₂ (OppEnd.readLeft k (evalModule k A) T (sharpMerge L Y X) m ≪≫ T.1.mapId _).hom)
      (OppEnd.readLeft k (evalModule k A) T (sharpMerge L Y X) (G.1.obj m) ≪≫ T.1.mapId _).hom := by
  have h := actionSquare_tensorLeft T (sharpMerge L Y X) G m
  rw [actionSquare_sharpMerge] at h
  exact (h.comp (core_pasteNat_squareOfIso (D := M) (E := M) (F := T.1.toPseudofunctor)
    (j := G.1.map₂Iso (T.1.mapId _)) (j' := G.1.mapId _) (i := G.1.mapId _)
    (exchangeNat_id T.1 G _) (readTensorBraiding Y X G m))).of_eq (G.1.map₂_comp _ _).symm rfl

/-- Passing with both half-braided endofunctors, as squares. -/
def passedBoth :=
  pasteTurned (D := M) (E := M) (T := T.1.toPseudofunctor) (G := G.1.toPseudofunctor)
    (X := X.obj.1.toPseudofunctor) (passedSquare Y T.1 G m) (passedSquare X T.1 G (Y.obj.1.obj m))
    ((X.braiding.app G).hom.trans.naturality (T.1.χApp Y.obj m))
    (exchangeNat T.1 X.obj (sharpApp Y G m))

/-- The square of passing with both half-braided endofunctors is pasted. -/
theorem actionSquare_passFamily :
    LegsComm (actionSquare (tensorFamily (fun T ↦ passMap X T) (fun T ↦ passMap Y T) T).hom G m)
      (passedBoth X Y T G m)
      (G.1.map₂ (OppEnd.readTensorFamily k (evalModule k A) (fun T ↦ passMap X T)
        (fun T ↦ passMap Y T) T m).hom)
      (OppEnd.readTensorFamily k (evalModule k A) (fun T ↦ passMap X T)
        (fun T ↦ passMap Y T) T (G.1.obj m)).hom := by
  have h := actionSquare_tensorFamily (a := sharpObj X) (b := sharpObj Y) G m
    (fun T ↦ passMap X T) (fun T ↦ passMap Y T) T
  rw [actionSquare_passMap, actionSquare_passMap] at h
  exact (congrArg (fun ν ↦ LegsComm _ (pasteTurned (D := M) (E := M) (T := T.1.toPseudofunctor)
    (G := G.1.toPseudofunctor) (X := X.obj.1.toPseudofunctor) (passedSquare Y T.1 G m)
    (passedSquare X T.1 G (Y.obj.1.obj m)) ν (exchangeNat T.1 X.obj (sharpApp Y G m))) _ _)
      (exchangeNat_sharpFunctor X G (T.1.χApp Y.obj m))).mp h

/-- The squares of the two passings correspond along the exchange with a composite. -/
theorem legsComm_passedBoth :
    LegsComm (Bicategory.conjSquare (invertSquare (E := M)
        (passedSquare (L.tensor.obj (Y, X)) T.1 G m)) (whiskerRightIso
          (readTensorBraiding Y X G (T.1.obj m)) (X.obj.1.map (Y.obj.1.map (T.1.χApp G m))))
            (Iso.refl _))
      (Bicategory.conjSquare (passedBoth X Y T G m) (Iso.refl _) (whiskerLeftIso
        (T.1.χApp G (X.obj.1.obj (Y.obj.1.obj m))) (T.1.map₂Iso (readTensorBraiding Y X G m))).symm)
      (G.1.map₂ (exchangeSplit T.1 X.obj Y.obj m).hom)
      (exchangeSplit T.1 X.obj Y.obj (G.1.obj m)).hom :=
  legsComm_pasteTurned (D := M) (E := M) (T := T.1.toPseudofunctor) (G := G.1.toPseudofunctor)
    (X := X.obj.1.toPseudofunctor) (exchangeSplit T.1 X.obj Y.obj m)
    (exchangeSplit T.1 X.obj Y.obj (G.1.obj m)) (readTensorBraiding Y X G (T.1.obj m))
    (readTensorBraiding Y X G m) (readsOver_passedSquare_tensor L X Y T.1 G m)

/-- The cell over the comparison, at an object: the exchange with a composite. -/
def mergeLiftApp :
    ((OppEnd.monoidal k (evalModule k A)).tensorHom (sharpMerge L Y X) (𝟙 T) ≫
        passMap (L.tensor.obj (Y, X)) T).hom.trans.app m ≅
      (tensorFamily (sharpBraiding X).app (sharpBraiding Y).app T ≫
        (OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 T) (sharpMerge L Y X)).hom.trans.app m :=
  whiskerRightIso (OppEnd.readRight k (evalModule k A) (sharpMerge L Y X) T m) _ ≪≫ λ_ _ ≪≫
    exchangeSplit T.1 X.obj Y.obj m ≪≫
    (readComp (OppEnd.readTensorFamily k (evalModule k A) (sharpBraiding X).app
        (sharpBraiding Y).app T m)
      (OppEnd.readLeft k (evalModule k A) T (sharpMerge L Y X) m ≪≫ T.1.mapId _) ≪≫ ρ_ _).symm

/-- The cell over the comparison is natural in the object. -/
theorem squareComm_mergeLiftApp {m m' : M} (x : m ⟶ m') :
    SquareComm (((OppEnd.monoidal k (evalModule k A)).tensorHom (sharpMerge L Y X) (𝟙 T) ≫
        passMap (L.tensor.obj (Y, X)) T).hom.trans.naturality x)
      ((tensorFamily (sharpBraiding X).app (sharpBraiding Y).app T ≫
        (OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 T)
          (sharpMerge L Y X)).hom.trans.naturality x)
      (mergeLiftApp L X Y T m).hom (mergeLiftApp L X Y T m').hom := by
  have h₁ := ((squareComm_readRight k (evalModule k A) (sharpMerge L Y X) T x).whiskerRight
    (exchangeNat T.1 (L.tensor.obj (Y, X)).obj x)).comp (SquareComm.leftUnitor_hom (C := M) _)
  have h₃ := (core_squareComp (Q := M)
      (d := OppEnd.readLeft k (evalModule k A) T (sharpMerge L Y X) m ≪≫ T.1.mapId _)
      (d' := OppEnd.readLeft k (evalModule k A) T (sharpMerge L Y X) m' ≪≫ T.1.mapId _)
      (squareComm_readTensorFamily k (evalModule k A) (sharpBraiding X).app (sharpBraiding Y).app T
        x)
      ((squareComm_readLeft k (evalModule k A) T (sharpMerge L Y X) x).comp
        (SquareComm.mapId_hom (C := M) (D := M) T.1.toPseudofunctor _))).comp
    (SquareComm.rightUnitor_hom (C := M) _)
  exact core_squareThrough (E := M) h₁ (exchangeSplit_naturality T.1 X.obj Y.obj x) h₃

/-- The cell over the comparison is compatible with the action of the endofunctors. -/
theorem legsComm_mergeLiftApp :
    LegsComm (actionSquare ((OppEnd.monoidal k (evalModule k A)).tensorHom (sharpMerge L Y X)
        (𝟙 T) ≫ passMap (L.tensor.obj (Y, X)) T).hom G m)
      (actionSquare (tensorFamily (sharpBraiding X).app (sharpBraiding Y).app T ≫
        (OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 T) (sharpMerge L Y X)).hom G m)
      (G.1.map₂ (mergeLiftApp L X Y T m).hom) (mergeLiftApp L X Y T (G.1.obj m)).hom := by
  let S := OppEnd.monoidal k (evalModule k A)
  have e₁ := (actionSquare_eq_underComp (S.tensorHom (sharpMerge L Y X) (𝟙 T)).hom
    (passMap (L.tensor.obj (Y, X)) T).hom G m).trans (congrArg (underComp (P := M) (D := M)
      G.1.toPseudofunctor _) (actionSquare_passMap (L.tensor.obj (Y, X)) T G m))
  have e₂ := actionSquare_eq_underComp (tensorFamily (sharpBraiding X).app (sharpBraiding Y).app
    T).hom (S.tensorHom (𝟙 T) (sharpMerge L Y X)).hom G m
  have h₁ := (underComp_legsComm_left (D := M) (E := M) (F := G.1.toPseudofunctor)
    (legsComm_sharpMerge_right L X Y T G m) (invertSquare (E := M)
      (passedSquare (L.tensor.obj (Y, X)) T.1 G m))).comp
    (underComp_underUnit_left (P := M) (D := M) (G := G.1.toPseudofunctor) _ _)
  have h₃ := (underComp_legsComm (P := M) (D := M) (G := G.1.toPseudofunctor)
    (actionSquare_passFamily X Y T G m) (legsComm_sharpMerge_left L X Y T G m)).comp
    (underComp_underUnit_right (P := M) (D := M) (G := G.1.toPseudofunctor) _ _)
  exact (congrArg₂ (fun n n' ↦ LegsComm n n' _ _) e₁ e₂).mpr
    (core_legsThrough (D := M) (E := M) (F := G.1.toPseudofunctor) h₁
      (legsComm_passedBoth L X Y T G m) h₃)

/-- **The cells over the comparison** of a composite with a tensor product. -/
def mergeLift : CellOver (OppEnd.monoidal k (evalModule k A)).toTensorAssociator
    (tensorFamily (sharpBraiding X).app (sharpBraiding Y).app)
    (sharpBraiding (L.tensor.obj (Y, X))).app (sharpMerge L Y X) := fun T =>
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk
    (Pseudofunctor.StrongTrans.isoMk (fun m ↦ mergeLiftApp L X Y T m)
      fun x ↦ squareComm_mergeLiftApp L X Y T x)
    ((isModuleModification_iff _).2 fun G m ↦ legsComm_mergeLiftApp L X Y T G m))

end FurtherProofs.EmergentFermions

end
