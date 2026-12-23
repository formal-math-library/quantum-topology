/-
The exchange of a module 2-functor with a composite of three endofunctors.
-/
import Canon.HigherFusion.FusionTwo.EndMonoidal
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeComposite
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ReadsOverComposite

/-!
# Exchange with a composite of three endofunctors

A module 2-functor `Y` over the endofunctors of a module 2-category is exchanged with a composite
`G ∘ H ∘ K` in two ways, one for each bracketing. Both are the same: the square of the rebracketing
reads as an identity square.

* `FurtherProofs.EmergentFermions.exchangeSplitLeft`,
  `FurtherProofs.EmergentFermions.exchangeSplitRight`: the two exchanges.
* `FurtherProofs.EmergentFermions.readsOver_exchangeSquare_assoc`,
  `FurtherProofs.EmergentFermions.readsOver_exchangeSquare_assocInv`: they agree.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Pseudofunctor (OverCell overCell_idOver_iff)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {E : Type u₁} [Bicategory.{w₁, v₁} E] {F : D ⥤ᵖ E}

/-- The associativity cell at a 1-morphism reads as an identity square, over plain cells. -/
theorem core_assocAt {G : E ⥤ᵖ E} {o p q : E} {b : D} {h : o ⟶ p} {cH : p ⟶ q}
    {cG : G.obj q ⟶ F.obj b} {c : G.obj p ⟶ F.obj b}
    (ω : c ≫ F.map (𝟙 b) ≅ 𝟙 _ ≫ (G.map cH ≫ 𝟙 _) ≫ cG)
    {N : (G.map h ≫ 𝟙 _) ≫ 𝟙 _ ≅ 𝟙 _ ≫ G.map (h ≫ 𝟙 _) ≫ 𝟙 _}
    (hN : N.hom = (ρ_ _).hom ≫ G.map₂ (ρ_ h).inv ▷ 𝟙 _ ≫ (λ_ _).inv)
    {μ : G.map ((h ≫ 𝟙 _) ≫ cH) ≫ 𝟙 _ ≅ (G.map (h ≫ 𝟙 _) ≫ 𝟙 _) ≫ G.map cH ≫ 𝟙 _}
    (hμ : μ.hom = (ρ_ _).hom ≫ (G.mapComp _ _).hom ≫ (ρ_ _).inv ▷ _ ≫ _ ◁ (ρ_ _).inv) :
    ReadsOver F (Bicategory.conjSquare (CategoryTheory.Bicategory.pasteNat N.symm ω.symm)
        (Iso.refl _) (whiskerRightIso μ cG ≪≫ α_ _ _ _).symm) (Iso.refl _) (Iso.refl _)
      (whiskerRightIso (ρ_ _) _ ≪≫ whiskerLeftIso _ (dropSides ω ≪≫ whiskerRightIso (ρ_ _) _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (G.mapComp h cH).symm cG)
      (whiskerRightIso (ρ_ _ ≪≫ G.map₂Iso (whiskerRightIso (ρ_ h) cH)) cG)
      (F.idOver (G.map (h ≫ cH) ≫ cG)) := by
  rw [readsOver_idOver_iff]
  have hN' : N.inv = (λ_ _).hom ≫ G.map₂ (ρ_ h).hom ▷ 𝟙 _ ≫ (ρ_ _).inv := by
    rw [← cancel_epi N.hom, Iso.hom_inv_id, hN]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← comp_whiskerRight_assoc, ← G.map₂_comp]
    simp
  have hG : G.map₂ ((ρ_ h).hom ▷ cH) ≫ (G.mapComp h cH).hom =
      (G.mapComp (h ≫ 𝟙 p) cH).hom ≫ G.map₂ (ρ_ h).hom ▷ G.map cH := by
    rw [Pseudofunctor.map₂_whisker_right, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  simp only [Bicategory.conjSquare, CategoryTheory.Bicategory.pasteNat, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, hN', hμ, dropSides,
    PrelaxFunctor.map₂Iso_hom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (G.map₂ ((ρ_ h).hom ▷ cH) ≫ (G.mapComp h cH).hom) ▷ cG ⊗≫ G.map h ◁ ω.inv ⊗≫
          G.map h ◁ c ◁ ((F.mapId b).hom ≫ (F.mapId b).inv) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [hG, Iso.hom_inv_id]; bicategory

/-- The rebracketing of an action at a 1-morphism, over plain cells. -/
theorem core_assocIdNat {G : E ⥤ᵖ E} {o p : E} (h : o ⟶ p)
    {i : 𝟙 (G.obj p) ≅ G.map (𝟙 p) ≫ 𝟙 _} (hi : i.inv = (ρ_ _).hom ≫ (G.mapId p).hom) {j : h ⟶ h}
    (hj : j = 𝟙 h) :
    (G.map₂ j ▷ 𝟙 (G.obj p) ≫ G.map h ◁ i.hom) ▷ 𝟙 _ ≫ (ρ_ _).hom ≫ ((α_ _ _ _).inv ≫
        (G.mapComp h (𝟙 p)).inv ▷ 𝟙 _) ≫ (λ_ _).inv =
      (ρ_ _).hom ≫ G.map₂ (ρ_ h).inv ▷ 𝟙 _ ≫ (λ_ _).inv := by
  subst hj
  have hi' : i.hom = (G.mapId p).inv ≫ (ρ_ _).inv := by
    rw [← cancel_mono i.inv, Iso.hom_inv_id, hi]
    simp
  have hρ : G.map₂ (ρ_ h).inv =
      (ρ_ _).inv ≫ G.map h ◁ (G.mapId p).inv ≫ (G.mapComp h (𝟙 p)).inv := by
    rw [← cancel_mono (G.map₂ (ρ_ h).hom), ← G.map₂_comp, Iso.inv_hom_id, G.map₂_id,
      Pseudofunctor.map₂_right_unitor]
    simp
  rw [hi', hρ, G.map₂_id]
  bicategory

/-- The pentagon of identities read without padding. -/
theorem core_pentagonTriv {o : E} {U V : o ⟶ o} (eu : U ≅ 𝟙 o) {eT ev : V ≅ 𝟙 o}
    (h : eT.hom = ev.hom) :
    (trivComp eu (trivComp (Iso.refl (𝟙 o)) eT) ≪≫
          (trivComp (Iso.refl (𝟙 o)) (Iso.refl (𝟙 o))).symm).hom ≫
        (readComp (Iso.refl (𝟙 o)) (Iso.refl (𝟙 o))).hom =
      (readComp eu (readComp (Iso.refl (𝟙 o)) ev)).hom ≫ (λ_ (𝟙 o ≫ 𝟙 o)).hom := by
  obtain rfl := Iso.ext h
  simp only [readComp, trivComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.refl_hom,
    Iso.refl_inv, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv]
  bicategory

/-- A square with a padded side lies over the square with the side unpadded. -/
theorem core_passNat {a b a' b' : E} {x : a ⟶ b} {x' : a' ⟶ b'} {u u₁ v : a ⟶ a'} {p q : b ⟶ b'}
    (i : u₁ ≅ u) (n : u₁ ≫ x' ≅ x ≫ p) (d : u₁ ≅ v) (t : p ≅ q) {s : u ⟶ v}
    (h : i.hom ≫ s = d.hom) :
    LegsComm (whiskerRightIso i.symm x' ≪≫ n) (whiskerRightIso d.symm x' ≪≫ n ≪≫ whiskerLeftIso x t)
      s t.hom := by
  have h' : s = i.inv ≫ d.hom := by rw [← h, Iso.inv_hom_id_assoc]
  simp [LegsComm, h']

/-- Reading along identities changes nothing. -/
theorem core_comp_refl {x y w : E} {f : x ⟶ w} {g : x ⟶ y} {h : y ⟶ w} (s : f ⟶ g ≫ h) :
    s ≫ (readComp (Iso.refl g) (Iso.refl h)).hom = s := by
  simp [readComp]

/-- An identity between two cells is left out. -/
theorem core_comp_id_id {x y : E} {f g h : x ⟶ y} (s : f ⟶ g) (t : g ⟶ h) :
    (s ≫ t ≫ 𝟙 h) ≫ 𝟙 h = (s ≫ t) ≫ 𝟙 h := by
  simp

end Plain

open HigherFusion.LinearModuleEnd (cellApp cellIso)
open HigherFusion.Reduction (actLeft)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}

/-- The rebracketing of the evaluation action at a 1-morphism. -/
theorem evalModule_assocIdNat (G H : LinearModuleEnd k A) {m m' : M} (x : m ⟶ m') :
    ((evalModule k A).assocIdNat G H x).hom =
      (ρ_ _).hom ≫ G.1.map₂ (ρ_ (H.1.map x)).inv ▷ 𝟙 _ ≫ (λ_ _).inv :=
  core_assocIdNat (G := G.1.toPseudofunctor) (H.1.map x)
    (i := (cellIso k A ((OppEnd.monoidal k A).tensorIdIso G H) m').symm)
    (OppEnd.cellApp_tensorIdIso k A G H m') (H.1.map₂_id x)

variable (Y : ModuleTwoFunctor (evalModule k A) (evalModule k A))

/-- The associativity cell of a module 2-functor at a 1-morphism reads as an identity square. -/
theorem readsOver_assocAt (G H : LinearModuleEnd k A) {z a : M} (e : z ⟶ Y.obj a) :
    ReadsOver Y.toPseudofunctor (assocAt Y G H e) (Iso.refl _) (Iso.refl _)
      (whiskerRightIso (ρ_ (G.1.map (H.1.map e))) _ ≪≫ whiskerLeftIso _ (exchangeSplit Y G H a) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (G.1.mapComp (H.1.map e) (Y.χApp H a)).symm _)
      (whiskerRightIso (ρ_ _ ≪≫ G.1.map₂Iso (whiskerRightIso (ρ_ (H.1.map e)) (Y.χApp H a))) _)
      (Y.toPseudofunctor.idOver (G.1.map (H.1.map e ≫ Y.χApp H a) ≫ Y.χApp G (H.1.obj a))) :=
  core_assocAt (F := Y.toPseudofunctor) (G := G.1.toPseudofunctor) (h := H.1.map e)
    (cH := Y.χApp H a) (cG := Y.χApp G (H.1.obj a)) (Y.ω G H a)
    (N := (evalModule k A).assocIdNat G H e) (evalModule_assocIdNat G H e)
    (μ := (actLeft (evalModule k A) G).mapComp (H.1.map e ≫ 𝟙 _) (Y.χApp H a))
    (evalModule_mapComp G _ _)

/-- The exchange with a composite bracketed to the left. -/
def exchangeSplitLeft (G H K : LinearModuleEnd k A) (m : M) :
    Y.χApp ((OppEnd.monoidal k A).tensorObj ((OppEnd.monoidal k A).tensorObj G H) K) m ≅
      G.1.map (H.1.map (Y.χApp K m) ≫ Y.χApp H (K.1.obj m)) ≫ Y.χApp G (H.1.obj (K.1.obj m)) :=
  exchangeSplit Y ((OppEnd.monoidal k A).tensorObj G H) K m ≪≫
    whiskerLeftIso (G.1.map (H.1.map (Y.χApp K m))) (exchangeSplit Y G H (K.1.obj m)) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (G.1.mapComp _ _).symm _

/-- The exchange with a composite bracketed to the right. -/
def exchangeSplitRight (G H K : LinearModuleEnd k A) (m : M) :
    Y.χApp ((OppEnd.monoidal k A).tensorObj G ((OppEnd.monoidal k A).tensorObj H K)) m ≅
      G.1.map (H.1.map (Y.χApp K m) ≫ Y.χApp H (K.1.obj m)) ≫ Y.χApp G (H.1.obj (K.1.obj m)) :=
  exchangeSplit Y G ((OppEnd.monoidal k A).tensorObj H K) m ≪≫
    whiskerRightIso (G.1.map₂Iso (exchangeSplit Y H K m)) _

/-- The square of the rebracketing, with padding, reads as an identity square. -/
theorem readsOver_passNat_assoc (G H K : LinearModuleEnd k A) (m : M) :
    ReadsOver Y.toPseudofunctor (passNat Y ((OppEnd.monoidal k A).assocApp G H K) m)
      (evalTriv k A ((OppEnd.monoidal k A).tensorObj ((OppEnd.monoidal k A).tensorObj G H) K)
        (Y.obj m))
      (evalTriv k A ((OppEnd.monoidal k A).tensorObj ((OppEnd.monoidal k A).tensorObj G H) K) m)
      (exchangeSplitLeft Y G H K m) (exchangeSplitRight Y G H K m)
      (Y.toPseudofunctor.idOver
        (G.1.map (H.1.map (Y.χApp K m) ≫ Y.χApp H (K.1.obj m)) ≫
          Y.χApp G (H.1.obj (K.1.obj m)))) := by
  let T := OppEnd.monoidal k A
  let R₂ := whiskerRightIso (ρ_ (G.1.map (Y.χApp (T.tensorObj H K) m)))
      (Y.χApp G (H.1.obj (K.1.obj m))) ≪≫
    whiskerRightIso (G.1.map₂Iso (exchangeSplit Y H K m)) _
  let R₃ := whiskerRightIso (ρ_ _ ≪≫
    G.1.map₂Iso (whiskerRightIso (ρ_ (H.1.map (Y.χApp K m))) (Y.χApp H (K.1.obj m))))
      (Y.χApp G (H.1.obj (K.1.obj m)))
  let R₄ := whiskerRightIso (ρ_ (G.1.map (H.1.map (Y.χApp K m))))
      (Y.χApp (T.tensorObj G H) (K.1.obj m)) ≪≫
    whiskerLeftIso _ (exchangeSplit Y G H (K.1.obj m)) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (G.1.mapComp (H.1.map (Y.χApp K m)) (Y.χApp H (K.1.obj m))).symm _
  have hm := (readsOver_dropSides (F := Y.toPseudofunctor) (Y.ω G (T.tensorObj H K) m)).endIso
    (F := Y.toPseudofunctor) R₂
  have hm' := (readsOver_actSquare_id Y G (Y.ω H K m).symm).trans (F := Y.toPseudofunctor)
    (readsOver_mapSquare_id (F := Y.toPseudofunctor) (G := G.1.toPseudofunctor)
      (H := G.1.toPseudofunctor) ((readsOver_dropSides (F := Y.toPseudofunctor)
        (Y.ω H K m)).endIso (F := Y.toPseudofunctor) (whiskerRightIso (ρ_ _) _))
      (exchangeNat Y G (𝟙 _)) (overCell_idOver_iff.1 (exchangeNat_id Y G _)))
  have hl := (readsOver_dropSides (F := Y.toPseudofunctor) (Y.ω (T.tensorObj G H) K m)).endIso
    (F := Y.toPseudofunctor) R₄
  have hT : ∀ x : M, (evalTriv k A G x).hom = (ρ_ (G.1.map (𝟙 x)) ≪≫ G.1.mapId x).hom := fun x ↦ by
    rw [← evalTriv_hom]
    simp
  exact (readsOver_of_pentagon (F := Y.toPseudofunctor)
    (eu := evalTriv k A (T.tensorObj (T.tensorObj G H) K) (Y.obj m))
    (ep := evalTriv k A (T.tensorObj (T.tensorObj G H) K) m)
    (hm.congr (F := Y.toPseudofunctor) (R' := R₂) rfl rfl rfl (Category.id_comp _))
    (hm'.congr (F := Y.toPseudofunctor) (L' := R₂) (R' := R₃) rfl rfl rfl
      ((congrArg (fun x ↦ _ ≫ G.1.map₂ x ▷ _) (Category.id_comp _)).trans
        (comp_whiskerRight _ _ _).symm))
    (hl.congr (F := Y.toPseudofunctor) (R' := R₄) rfl rfl rfl (Category.id_comp _))
    (readsOver_assocAt Y G H (Y.χApp K m)) (overCell_pentagonator Y G H m K)
    (core_pentagonTriv (E := M) _ (hT _)) (core_pentagonTriv (E := M) _ (hT _))).congr
      (F := Y.toPseudofunctor) rfl rfl (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm

variable {G G' : LinearModuleEnd k A}

/-- The exchange square with padding lies over the exchange square. -/
theorem overCell_passNat (θ : G ⟶ G') (m : M) :
    Y.toPseudofunctor.OverCell (passNat Y θ m) (exchangeSquare Y θ m)
      (dropUnit (F := G.1.toPseudofunctor) (Iso.refl (𝟙 (Y.obj m)))
        (θ.hom.trans.app (Y.obj m))).hom
      (dropUnit (F := G.1.toPseudofunctor) (Iso.refl (𝟙 m)) (θ.hom.trans.app m)).hom :=
  core_passNat (E := M) ((evalModule k A).actHomIso (Iso.refl θ) (Y.mapId m)) (Y.χNat θ (𝟙 m))
    (dropUnit (F := G.1.toPseudofunctor) (Y.mapId m) (θ.hom.trans.app (Y.obj m)))
    (Y.map₂Iso (dropUnit (F := G.1.toPseudofunctor) (Iso.refl (𝟙 m)) (θ.hom.trans.app m)))
    (core_dropUnit_trans (F := G.1.toPseudofunctor) (Y.mapId m) (Iso.refl _) (Y.mapId m)
      (Category.comp_id _) _)

/-- **The exchanges with the two bracketings of a composite agree.** -/
theorem readsOver_exchangeSquare_assoc (G H K : LinearModuleEnd k A) (m : M) :
    ReadsOver Y.toPseudofunctor (exchangeSquare Y ((OppEnd.monoidal k A).assocApp G H K) m)
      (Iso.refl _) (Iso.refl _) (exchangeSplitLeft Y G H K m) (exchangeSplitRight Y G H K m)
      (Y.toPseudofunctor.idOver
        (G.1.map (H.1.map (Y.χApp K m) ≫ Y.χApp H (K.1.obj m)) ≫
          Y.χApp G (H.1.obj (K.1.obj m)))) :=
  (readsOver_passNat_assoc Y G H K m).congr_sides (F := Y.toPseudofunctor)
    (overCell_passNat Y ((OppEnd.monoidal k A).assocApp G H K) m) (s := Iso.refl _)
      (s' := Iso.refl _) (OverCell.refl _) (core_comp_id_id (E := M) _ _)
      (core_comp_id_id (E := M) _ _)

/-- The squares of a transformation and of an inverse one compose to an identity square. -/
theorem overCell_exchangeSquare_inverse {θ : G ⟶ G'} {θ' : G' ⟶ G} (δ : 𝟙 G ⟶ θ ≫ θ') (m : M) :
    Y.toPseudofunctor.OverCell (Y.toPseudofunctor.idOver (Y.χApp G m))
      (Y.toPseudofunctor.compOver (exchangeSquare Y θ m) (exchangeSquare Y θ' m))
      (cellApp k A δ (Y.obj m)) (cellApp k A δ m) := by
  have h := exchangeSquare_map₂ Y δ m
  rwa [exchangeSquare_id, exchangeSquare_comp] at h

/-- The exchanges with the two bracketings agree, along the inverse rebracketing. -/
theorem readsOver_exchangeSquare_assocInv (G H K : LinearModuleEnd k A) (m : M) :
    ReadsOver Y.toPseudofunctor (exchangeSquare Y ((LinearModuleEnd.monoidal k A).assocApp K H G) m)
      (Iso.refl _) (Iso.refl _) (exchangeSplitRight Y G H K m) (exchangeSplitLeft Y G H K m)
      (Y.toPseudofunctor.idOver
        (G.1.map (H.1.map (Y.χApp K m) ≫ Y.χApp H (K.1.obj m)) ≫
          Y.χApp G (H.1.obj (K.1.obj m)))) :=
  readsOver_of_inverse (F := Y.toPseudofunctor) (readsOver_exchangeSquare_assoc Y G H K m)
    (overCell_exchangeSquare_inverse Y (OppEnd.assocCancel k A K H G).hom m)
      (core_comp_refl (E := M) _) (core_comp_refl (E := M) _)

end FurtherProofs.EmergentFermions

end
