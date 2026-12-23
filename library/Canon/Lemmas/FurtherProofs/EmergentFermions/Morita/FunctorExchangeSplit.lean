/-
The exchange of a module 2-functor with a composite of two endofunctors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.ReadSquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.FunctorExchange

/-!
# Exchange with a composite of endofunctors

A module 2-functor `Y` over the endofunctors of a module 2-category is exchanged with a composite
`G ∘ H` by exchanging it first with `H` and then with `G`. The isomorphism that says so is natural
in both factors.

* `FurtherProofs.EmergentFermions.exchangeSplit`: the isomorphism at an object.
* `FurtherProofs.EmergentFermions.readsOver_exchangeSquare_left`,
  `FurtherProofs.EmergentFermions.readsOver_exchangeSquare_right`: naturality in the factors.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Pseudofunctor (OverCell overCell_compOver_iff overCell_idOver_iff
  overCell_naturality_comp overCell_naturality_id)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {E : Type u₁} [Bicategory.{w₁, v₁} E] {F : D ⥤ᵖ E}
  {z z' : E} {a a' : D} {x e e₂ : z ⟶ F.obj a} {x' e' e₂' : z' ⟶ F.obj a'}

/-- Identities on both sides of a cell are dropped. -/
abbrev dropSides (ω : x ≫ F.map (𝟙 a) ≅ 𝟙 z ≫ e) : x ≅ e :=
  (whiskerLeftIso x (F.mapId a) ≪≫ ρ_ x).symm ≪≫ ω ≪≫ λ_ e

/-- Along a natural cell, a square reads as the square on the other side of the cell. -/
theorem readsOver_of_natural {u u₀ : z ⟶ z'} {p p₀ : a ⟶ a'} (ω : x ≫ F.map (𝟙 a) ≅ 𝟙 z ≫ e)
    (ω' : x' ≫ F.map (𝟙 a') ≅ 𝟙 z' ≫ e') (κ : u ≅ u₀) (κ' : p ≅ p₀) {A : u ≫ 𝟙 z' ≅ 𝟙 z ≫ u₀}
    {B : p ≫ 𝟙 a' ≅ 𝟙 a ≫ p₀} (hA : A.hom = (ρ_ u).hom ≫ κ.hom ≫ (λ_ u₀).inv)
    (hB : B.hom = (ρ_ p).hom ≫ κ'.hom ≫ (λ_ p₀).inv) (n : u ≫ x' ≅ x ≫ F.map p)
    (N : u₀ ≫ e' ≅ e ≫ F.map p₀)
    (h : u ◁ ω'.hom ≫ (CategoryTheory.Bicategory.pasteNat A N).hom =
      (CategoryTheory.Bicategory.pasteNat n (F.mapSquare B)).hom ≫ ω.hom ▷ F.map p₀) :
    ReadsOver F n κ κ' (dropSides ω) (dropSides ω') N := by
  have hB' : (F.mapSquare B).hom = F.map p ◁ (F.mapId a').hom ≫ (ρ_ _).hom ≫ F.map₂ κ'.hom ≫
      (λ_ _).inv ≫ (F.mapId a).inv ▷ F.map p₀ := by
    simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, hB,
      PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_right_unitor, Pseudofunctor.mapComp_id_left_hom,
      Category.assoc, Iso.inv_hom_id_assoc]
    rw [← F.map₂_comp_assoc (λ_ p₀).inv, Iso.inv_hom_id, F.map₂_id, Category.id_comp]
  simp only [CategoryTheory.Bicategory.pasteNat, Iso.trans_hom, hA, hB', whiskerRightIso_hom,
    whiskerLeftIso_hom, Iso.symm_hom] at h
  simp only [ReadsOver, Reads, readComp, dropSides, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Iso.trans_inv, whiskerLeftIso_inv,
    PrelaxFunctor.map₂Iso_hom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ u ◁ x' ◁ (F.mapId a').inv ⊗≫ u ◁ ω'.hom ⊗≫
          (κ.hom ▷ (𝟙 z' ≫ e') ≫ u₀ ◁ (λ_ e').hom) ≫ N.hom := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ u ◁ x' ◁ (F.mapId a').inv ⊗≫ (u ◁ ω'.hom ≫ (α_ _ _ _).inv ≫
          ((ρ_ u).hom ≫ κ.hom ≫ (λ_ u₀).inv) ▷ e' ≫ (α_ _ _ _).hom ≫ 𝟙 z ◁ N.hom ≫
            (α_ _ _ _).inv) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((u ≫ x') ◁ (F.mapId a').inv ≫ n.hom ▷ F.map (𝟙 a')) ⊗≫
          x ◁ F.map p ◁ (F.mapId a').hom ⊗≫ x ◁ F.map₂ κ'.hom ⊗≫ x ◁ (F.mapId a).inv ▷ F.map p₀ ⊗≫
            ω.hom ▷ F.map p₀ ⊗≫ 𝟙 _ := by rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ n.hom ⊗≫ x ◁ F.map p ◁ ((F.mapId a').inv ≫ (F.mapId a').hom) ⊗≫
          x ◁ F.map₂ κ'.hom ⊗≫ x ◁ (F.mapId a).inv ▷ F.map p₀ ⊗≫ ω.hom ▷ F.map p₀ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ n.hom ⊗≫ (x ◁ F.map₂ κ'.hom ≫ ((ρ_ x).inv ≫ x ◁ (F.mapId a).inv ≫ ω.hom ≫
          (λ_ e).hom) ▷ F.map p₀) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- A reading is carried along cells that change the legs of both squares. -/
theorem ReadsOver.congr_sides {u u₀ u₁ v : z ⟶ z'} {p p₀ p₁ q : a ⟶ a'} {n : u ≫ e' ≅ e ≫ F.map p}
    {N : u₀ ≫ e₂' ≅ e₂ ≫ F.map p₀} {n₁ : u₁ ≫ e' ≅ e ≫ F.map p₁} {N₁ : v ≫ e₂' ≅ e₂ ≫ F.map q}
    {eu : u ≅ u₀} {ep : p ≅ p₀} {L : e ≅ e₂} {R : e' ≅ e₂'} (h : ReadsOver F n eu ep L R N)
    {r : u ≅ u₁} {r' : p ≅ p₁} (hn : F.OverCell n n₁ r.hom r'.hom) {s : u₀ ≅ v} {s' : p₀ ≅ q}
    (hN : F.OverCell N N₁ s.hom s'.hom) {t : u₁ ≅ v} {t' : p₁ ≅ q}
    (ht : eu.hom ≫ s.hom = r.hom ≫ t.hom) (ht' : ep.hom ≫ s'.hom = r'.hom ≫ t'.hom) :
    ReadsOver F n₁ t t' L R N₁ := by
  unfold ReadsOver Reads OverCell LegsComm at *
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom] at *
  rw [← cancel_epi (r.hom ▷ e'), reassoc_of% hn]
  calc
    _ = (n.hom ≫ L.hom ▷ F.map p ≫ e₂ ◁ F.map₂ ep.hom) ≫ e₂ ◁ F.map₂ s'.hom := by
      rw [whisker_exchange_assoc, Category.assoc, Category.assoc, ← Bicategory.whiskerLeft_comp,
        ← Bicategory.whiskerLeft_comp, ← F.map₂_comp, ← F.map₂_comp, ht']
    _ = _ := by
      rw [h, Category.assoc, Category.assoc, ← hN, whisker_exchange_assoc,
        ← comp_whiskerRight_assoc, ht, comp_whiskerRight_assoc, Category.assoc]

/-- The isomorphisms along which a square is read may be rewritten. -/
theorem ReadsOver.congr {u u₀ : z ⟶ z'} {p p₀ : a ⟶ a'} {n : u ≫ e' ≅ e ≫ F.map p}
    {N : u₀ ≫ e₂' ≅ e₂ ≫ F.map p₀} {eu eu' : u ≅ u₀} {ep ep' : p ≅ p₀} {L L' : e ≅ e₂}
    {R R' : e' ≅ e₂'} (h : ReadsOver F n eu ep L R N) (hu : eu.hom = eu'.hom)
    (hp : ep.hom = ep'.hom) (hL : L.hom = L'.hom) (hR : R.hom = R'.hom) :
    ReadsOver F n eu' ep' L' R' N := by
  obtain rfl := Iso.ext hu
  obtain rfl := Iso.ext hp
  obtain rfl := Iso.ext hL
  obtain rfl := Iso.ext hR
  exact h

/-- A square reads as one with the same ends exactly if it lies over it. -/
theorem readsOver_refl_iff {u u₀ : z ⟶ z'} {p p₀ : a ⟶ a'} {n : u ≫ e' ≅ e ≫ F.map p}
    {N : u₀ ≫ e' ≅ e ≫ F.map p₀} {eu : u ≅ u₀} {ep : p ≅ p₀} :
    ReadsOver F n eu ep (Iso.refl _) (Iso.refl _) N ↔ F.OverCell n N eu.hom ep.hom := by
  simp [ReadsOver, Reads, readComp, OverCell, LegsComm, eq_comm]

/-- An identity square after the unit square of a 1-morphism is an identity square. -/
theorem core_unitSquare_idOver {o : E} (k : z ⟶ o) (c : o ⟶ F.obj a) :
    CategoryTheory.Bicategory.pasteNat (ρ_ k ≪≫ (λ_ k).symm).symm (F.idOver c) =
      F.idOver (k ≫ c) := by
  ext
  simp only [CategoryTheory.Bicategory.pasteNat, Pseudofunctor.idOver, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

/-- Dropping a unit in front of a composite of two images. -/
theorem core_dropUnit_assoc {H G : D ⥤ᵖ D} {a b c : D} {y : a ⟶ a} (i : y ≅ 𝟙 a)
    (g : H.obj a ⟶ b) (f : G.obj b ⟶ c) :
    ((α_ (G.map (H.map y)) (G.map g) f).inv ≫ (G.mapComp (H.map y) g).inv ▷ f) ≫
        (G.map₂ (dropUnit (F := H) i g).hom ▷ f ≫ G.map g ◁ 𝟙 f) =
      (dropUnit (F := H.comp G) i (G.map g ≫ f)).hom ≫ 𝟙 _ := by
  simp only [Iso.trans_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_left_unitor, comp_whiskerRight,
    Category.assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc]
  have e : ((H.comp G).mapId a).hom = G.map₂ (H.mapId a).hom ≫ (G.mapId (H.obj a)).hom := rfl
  have e' : (H.comp G).map₂ i.hom = G.map₂ (H.map₂ i.hom) := rfl
  rw [e, e']
  bicategory

/-- The action of a transformation on a square, written out. -/
theorem core_actNat {G G' : D ⥤ᵖ E} (f : G ⟶ G') {a b a' b' : D} {v : a ⟶ b} {y' : b ⟶ b'}
    {y : a ⟶ a'} {v' : a' ⟶ b'} (τ : v ≫ y' ≅ y ≫ v')
    {N : (G.map v ≫ f.app b) ≫ G'.map y' ≫ 𝟙 _ ≅ (G.map y ≫ 𝟙 _) ≫ G.map v' ≫ f.app b'}
    (h : ((G.mapComp v y').hom ▷ (f.app b' ≫ 𝟙 _) ≫ (α_ _ _ _).hom ≫ G.map v ◁
        ((α_ _ _ _).inv ≫ (f.naturality y').hom ▷ 𝟙 _ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) ≫
          N.hom =
      (G.map₂ τ.hom ▷ (f.app b' ≫ 𝟙 _) ≫ G.map (y ≫ v') ◁ ((ρ_ (f.app b')).hom ≫ (λ_ _).inv)) ≫
        (G.mapComp y v').hom ▷ (𝟙 _ ≫ f.app b') ≫ (α_ _ _ _).hom ≫ G.map y ◁
        ((α_ _ _ _).inv ≫ ((ρ_ (G.map v')).hom ≫ (λ_ _).inv) ▷ f.app b' ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv) :
    N.hom = 𝟙 _ ⊗≫ G.map v ◁ (f.naturality y').inv ⊗≫ (G.mapSquare τ).hom ▷ f.app b' ⊗≫ 𝟙 _ := by
  rw [← cancel_epi ((G.mapComp v y').hom ▷ (f.app b' ≫ 𝟙 _) ≫ (α_ _ _ _).hom ≫ G.map v ◁
        ((α_ _ _ _).inv ≫ (f.naturality y').hom ▷ 𝟙 _ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv), h]
  simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (G.mapComp v y').hom ▷ f.app b' ⊗≫ G.map v ◁ ((f.naturality y').hom ≫
          (f.naturality y').inv) ⊗≫ (G.mapComp v y').inv ▷ f.app b' ⊗≫ G.map₂ τ.hom ▷ f.app b' ⊗≫
            (G.mapComp y v').hom ▷ f.app b' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((G.mapComp v y').hom ≫ (G.mapComp v y').inv) ▷ f.app b' ⊗≫
          G.map₂ τ.hom ▷ f.app b' ⊗≫ (G.mapComp y v').hom ▷ f.app b' ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- Three pasted squares, one of which is exchanged with the last leg. -/
theorem core_actSquare {z z' w₀ w w' o : E} {X Y Z : D} {g : z ⟶ z'} {f' : z' ⟶ w'} {k' : w' ⟶ w}
    {gy : z' ⟶ w₀} {fY : w₀ ⟶ w} {k : z ⟶ o} {v : o ⟶ w₀} {c' : w ⟶ F.obj Z} {c₁ : w₀ ⟶ F.obj Y}
    {c : o ⟶ F.obj X} {p : X ⟶ Y} {q : Y ⟶ Z} (ν : gy ≫ fY ≅ f' ≫ k') (σ : g ≫ gy ≅ k ≫ v)
    (n : v ≫ c₁ ≅ c ≫ F.map p) (m : fY ≫ c' ≅ c₁ ≫ F.map q)
    {N : (g ≫ f') ≫ k' ≫ 𝟙 _ ≅ (k ≫ 𝟙 _) ≫ v ≫ fY}
    (h : N.hom = 𝟙 _ ⊗≫ g ◁ ν.inv ⊗≫ σ.hom ▷ fY ⊗≫ 𝟙 _) :
    ReadsOver F (CategoryTheory.Bicategory.pasteNat N (F.compOver n m)) (Iso.refl _) (Iso.refl _)
      (whiskerRightIso (ρ_ k) c) (whiskerRightIso (ρ_ k') c')
      (F.compOver (CategoryTheory.Bicategory.pasteNat σ n)
        (CategoryTheory.Bicategory.pasteNat ν.symm m)) := by
  simp only [ReadsOver, Reads, readComp, CategoryTheory.Bicategory.pasteNat, Pseudofunctor.compOver,
    sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, h, Iso.refl_hom,
    PrelaxFunctor.map₂Iso_hom, F.map₂_id]
  calc
    _ = 𝟙 _ ⊗≫ g ◁ ν.inv ▷ c' ⊗≫ (σ.hom ▷ (fY ≫ c') ≫ (k ≫ v) ◁ m.hom) ⊗≫ k ◁ n.hom ▷ F.map q ⊗≫
          k ◁ c ◁ (F.mapComp p q).inv ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

end Plain

open HigherFusion.LinearModuleEnd (cellApp)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (Y : ModuleTwoFunctor (evalModule k A) (evalModule k A)) {G G' H H' : LinearModuleEnd k A}
  {z z' : M} {a a' : M} {e : z ⟶ Y.obj a} {e' : z' ⟶ Y.obj a'}

/-- The exchange with a composite of two endofunctors, as the action on the exchange with the
second. -/
def exchangeEnd (G H : LinearModuleEnd k A) (m : M) :
    Y.χApp ((OppEnd.monoidal k A).tensorObj G H) m ≅ actEnd Y G (Y.χApp H m) :=
  dropSides (F := Y.toPseudofunctor) (Y.ω G H m)

/-- The exchange with a tensor product of transformations reads as the action of the first on the
exchange with the second. -/
theorem readsOver_χNat_tensor (f : G ⟶ G') (g : H ⟶ H') {m m' : M} (x : m ⟶ m') :
    ReadsOver Y.toPseudofunctor (Y.χNat ((OppEnd.monoidal k A).tensorHom f g) x)
      (evalAssocIso k A f g (Y.map x)) (evalAssocIso k A f g x) (exchangeEnd Y G H m)
      (exchangeEnd Y G' H' m') (actSquare Y f (Y.χNat g x)) :=
  readsOver_of_natural (F := Y.toPseudofunctor) (Y.ω G H m) (Y.ω G' H' m')
    (evalAssocIso k A f g (Y.map x)) (evalAssocIso k A f g x)
    (A := (evalModule k A).assocNat f g (Y.map x)) (B := (evalModule k A).assocNat f g x) rfl rfl
    (Y.χNat ((OppEnd.monoidal k A).tensorHom f g) x) (actSquare Y f (Y.χNat g x))
    (Y.ω_naturality f g x)

/-- The exchange square of a tensor product of transformations. -/
theorem readsOver_exchangeSquare_tensor (f : G ⟶ G') (g : H ⟶ H') (m : M) :
    ReadsOver Y.toPseudofunctor (exchangeSquare Y ((OppEnd.monoidal k A).tensorHom f g) m)
      (Iso.refl _) (Iso.refl _) (exchangeEnd Y G H m) (exchangeEnd Y G' H' m)
      (actSquare Y f (exchangeSquare Y g m)) :=
  (readsOver_χNat_tensor Y f g (𝟙 m)).congr_sides (F := Y.toPseudofunctor)
    (overCell_exchangeSquare Y ((OppEnd.monoidal k A).tensorHom f g) m)
    (overCell_actHomIso Y (Iso.refl f) (overCell_exchangeSquare Y g m))
    (core_dropUnit_assoc (G := G.1.toPseudofunctor) (H := H.1.toPseudofunctor) (Y.mapId m)
      (g.hom.trans.app (Y.obj m)) (f.hom.trans.app _))
    (core_dropUnit_assoc (G := G.1.toPseudofunctor) (H := H.1.toPseudofunctor) (Iso.refl (𝟙 m))
      (g.hom.trans.app m) (f.hom.trans.app _))

/-- The image of a square under an endofunctor, pasted with the exchange. -/
def exchangeImage (G : LinearModuleEnd k A) {u : z ⟶ z'} {p : a ⟶ a'} (n : u ≫ e' ≅ e ≫ Y.map p) :
    G.1.map u ≫ G.1.map e' ≫ Y.χApp G a' ≅ (G.1.map e ≫ Y.χApp G a) ≫ Y.map (G.1.map p) :=
  CategoryTheory.Bicategory.pasteNat (G.1.toPseudofunctor.mapSquare n) (exchangeNat Y G p)

/-- The exchange square of a transformation at an end. -/
def exchangeAt (f : G ⟶ G') (e : z ⟶ Y.obj a) :
    f.hom.trans.app z ≫ G'.1.map e ≫ Y.χApp G' a ≅
      (G.1.map e ≫ Y.χApp G a) ≫ Y.map (f.hom.trans.app a) :=
  CategoryTheory.Bicategory.pasteNat (f.hom.trans.naturality e).symm (exchangeSquare Y f a)

/-- The action of a transformation on a square is the image of the square followed by the exchange
square of the transformation. -/
theorem readsOver_actSquare (f : G ⟶ G') {u : z ⟶ z'} {p : a ⟶ a'} (n : u ≫ e' ≅ e ≫ Y.map p) :
    ReadsOver Y.toPseudofunctor (actSquare Y f n) (Iso.refl _) (Iso.refl _)
      (whiskerRightIso (ρ_ (G.1.map e)) _) (whiskerRightIso (ρ_ (G'.1.map e')) _)
      (Y.toPseudofunctor.compOver (exchangeImage Y G n) (exchangeAt Y f e')) := by
  unfold actSquare
  rw [χNat_eq_compOver]
  have h := core_actNat (D := M) f.hom.trans n (N := (evalModule k A).actNat (idNat f) n)
    (evalComp_actNat k A (idNat f) n)
  exact core_actSquare (F := Y.toPseudofunctor) (f.hom.trans.naturality e')
    (G.1.toPseudofunctor.mapSquare n) (exchangeNat Y G p) (exchangeSquare Y f a')
    (N := (evalModule k A).actNat (idNat f) n) h

/-- The exchange square of an identity is an identity square. -/
theorem exchangeAt_id (G : LinearModuleEnd k A) (e : z ⟶ Y.obj a) :
    exchangeAt Y (𝟙 G) e = Y.toPseudofunctor.idOver (G.1.map e ≫ Y.χApp G a) := by
  unfold exchangeAt
  rw [exchangeSquare_id]
  exact core_unitSquare_idOver (F := Y.toPseudofunctor) (G.1.map e) (Y.χApp G a)

/-- The image of an identity square lies over an identity square. -/
theorem overCell_exchangeImage_id (G : LinearModuleEnd k A) (e : z ⟶ Y.obj a) :
    Y.toPseudofunctor.OverCell (exchangeImage Y G (Y.toPseudofunctor.idOver e))
      (Y.toPseudofunctor.idOver (G.1.map e ≫ Y.χApp G a)) (G.1.mapId z).hom (G.1.mapId a).hom :=
  (readsOver_refl_iff (F := Y.toPseudofunctor) (eu := G.1.mapId z) (ep := G.1.mapId a)).1
    ((readsOver_mapSquare_id (F := Y.toPseudofunctor) (G := G.1.toPseudofunctor)
      (H := G.1.toPseudofunctor) (n := Y.toPseudofunctor.idOver e) (L := Iso.refl _)
      (R := Iso.refl _) (readsOver_idOver (F := Y.toPseudofunctor) (Iso.refl e))
      (exchangeNat Y G (𝟙 a)) (overCell_idOver_iff.1 (exchangeNat_id Y G a))).congr
        (F := Y.toPseudofunctor) rfl rfl
          ((congrArg (· ▷ Y.χApp G a) (G.1.map₂_id e)).trans (id_whiskerRight _ _))
          ((congrArg (· ▷ Y.χApp G a) (G.1.map₂_id e)).trans (id_whiskerRight _ _)))

/-- The action of an endofunctor on a square is the image of the square. -/
theorem readsOver_actSquare_id (G : LinearModuleEnd k A) {u : z ⟶ z'} {p : a ⟶ a'}
    (n : u ≫ e' ≅ e ≫ Y.map p) :
    ReadsOver Y.toPseudofunctor (actSquare Y (𝟙 G) n) (ρ_ (G.1.map u)) (ρ_ (G.1.map p))
      (whiskerRightIso (ρ_ (G.1.map e)) _) (whiskerRightIso (ρ_ (G.1.map e')) _)
      (exchangeImage Y G n) := by
  have h := readsOver_actSquare Y (𝟙 G) n
  rw [exchangeAt_id] at h
  exact (h.trans (F := Y.toPseudofunctor) ((readsOver_refl_iff (F := Y.toPseudofunctor)
    (eu := ρ_ _) (ep := ρ_ _)).2 (OverCell.rightUnitor_hom (F := Y.toPseudofunctor)
      (exchangeImage Y G n)))).congr (F := Y.toPseudofunctor) (Category.id_comp _)
        (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)

/-- The exchange with a composite of two endofunctors, at an object. -/
def exchangeSplit (G H : LinearModuleEnd k A) (m : M) :
    Y.χApp ((OppEnd.monoidal k A).tensorObj G H) m ≅
      G.1.map (Y.χApp H m) ≫ Y.χApp G (H.1.obj m) :=
  exchangeEnd Y G H m ≪≫ whiskerRightIso (ρ_ (G.1.map (Y.χApp H m))) _

/-- The exchange with a composite is natural in the second factor. -/
theorem readsOver_exchangeSquare_left (G : LinearModuleEnd k A) (g : H ⟶ H') (m : M) :
    ReadsOver Y.toPseudofunctor (exchangeSquare Y ((OppEnd.monoidal k A).tensorHom (𝟙 G) g) m)
      (OppEnd.readLeft k A G g (Y.obj m)) (OppEnd.readLeft k A G g m) (exchangeSplit Y G H m)
      (exchangeSplit Y G H' m) (exchangeImage Y G (exchangeSquare Y g m)) :=
  ((readsOver_exchangeSquare_tensor Y (𝟙 G) g m).trans (F := Y.toPseudofunctor)
    (readsOver_actSquare_id Y G (exchangeSquare Y g m))).congr (F := Y.toPseudofunctor)
      (Category.id_comp _) (Category.id_comp _) rfl rfl

/-- The exchange with a composite is natural in the first factor. -/
theorem readsOver_exchangeSquare_right (f : G ⟶ G') (H : LinearModuleEnd k A) (m : M) :
    ReadsOver Y.toPseudofunctor (exchangeSquare Y ((OppEnd.monoidal k A).tensorHom f (𝟙 H)) m)
      (OppEnd.readRight k A f H (Y.obj m)) (OppEnd.readRight k A f H m) (exchangeSplit Y G H m)
      (exchangeSplit Y G' H m) (exchangeAt Y f (Y.χApp H m)) := by
  have h₁ := readsOver_exchangeSquare_tensor Y f (𝟙 H) m
  rw [exchangeSquare_id] at h₁
  have h₂ := readsOver_actSquare Y f (Y.toPseudofunctor.idOver (Y.χApp H m))
  have h₃ := (((overCell_exchangeImage_id Y G (Y.χApp H m)).whiskerRight (F := Y.toPseudofunctor)
    (exchangeAt Y f (Y.χApp H m))).comp (OverCell.leftUnitor_hom (F := Y.toPseudofunctor)
      (exchangeAt Y f (Y.χApp H m))))
  exact ((h₁.trans (F := Y.toPseudofunctor) h₂).trans (F := Y.toPseudofunctor)
    ((readsOver_refl_iff (F := Y.toPseudofunctor) (eu := whiskerRightIso (G.1.mapId _) _ ≪≫ λ_ _)
      (ep := whiskerRightIso (G.1.mapId _) _ ≪≫ λ_ _)).2 h₃)).congr (F := Y.toPseudofunctor)
      ((congrArg (· ≫ _) (Category.id_comp _)).trans (Category.id_comp _))
      ((congrArg (· ≫ _) (Category.id_comp _)).trans (Category.id_comp _)) (Category.comp_id _)
      (Category.comp_id _)

end FurtherProofs.EmergentFermions
