/-
Squares over homomorphisms, read along isomorphisms of their sides.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.IdentityCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.BraidingMonoidal

/-!
# Reading squares over endofunctors

A cell of the centre of the bicategory of module endofunctors is, at an endofunctor and an object, a
square over the endofunctor.  Such squares are compared along isomorphisms of their four sides: the
square of an associator reads as an identity square, and the square of a cell tensored with an
identity as the square of the cell.

* `FurtherProofs.EmergentFermions.ReadsOver`: the relation.
* `FurtherProofs.EmergentFermions.ReadsOver.compOver`,
  `FurtherProofs.EmergentFermions.overCell_of_readsOver`: composites and 2-morphisms.
* `FurtherProofs.EmergentFermions.readsOver_associatorCell`,
  `FurtherProofs.EmergentFermions.readsOver_tensorCell_idCell`,
  `FurtherProofs.EmergentFermions.readsOver_idCell_tensorCell`: the cells of the centre.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] {D : Type u₂} [Bicategory.{w₂, v₂} D] {F : P ⥤ᵖ D}
  {z w x : D} {X Y Z : P} {e E : z ⟶ F.obj X} {e' E' : w ⟶ F.obj Y} {e'' E'' : x ⟶ F.obj Z}

/-- A square over a homomorphism reads as another one along isomorphisms of its sides. -/
abbrev ReadsOver (F : P ⥤ᵖ D) {z w : D} {X Y : P} {e E : z ⟶ F.obj X} {e' E' : w ⟶ F.obj Y}
    {u u₀ : z ⟶ w} {p p₀ : X ⟶ Y} (n : u ≫ e' ≅ e ≫ F.map p) (eu : u ≅ u₀) (ep : p ≅ p₀)
    (L : e ≅ E) (R : e' ≅ E') (N : u₀ ≫ E' ≅ E ≫ F.map p₀) : Prop :=
  Reads n.hom (readComp eu R) (readComp L (F.map₂Iso ep)) N.hom

/-- Composite squares read as composite squares. -/
theorem ReadsOver.compOver {u u₀ : z ⟶ w} {p p₀ : X ⟶ Y} {v v₀ : w ⟶ x} {q q₀ : Y ⟶ Z}
    {n : u ≫ e' ≅ e ≫ F.map p} {eu : u ≅ u₀} {ep : p ≅ p₀} {L : e ≅ E} {R : e' ≅ E'}
    {N : u₀ ≫ E' ≅ E ≫ F.map p₀} {m : v ≫ e'' ≅ e' ≫ F.map q} {ev : v ≅ v₀} {eq : q ≅ q₀}
    {S : e'' ≅ E''} {K : v₀ ≫ E'' ≅ E' ≫ F.map q₀} (h : ReadsOver F n eu ep L R N)
    (h' : ReadsOver F m ev eq R S K) :
    ReadsOver F (F.compOver n m) (readComp eu ev) (readComp ep eq) L S (F.compOver N K) := by
  have hm := Reads.inv (η := F.mapComp p q) (η' := F.mapComp p₀ q₀) (core_reads_mapComp F ep eq)
  exact (Reads.associator.comp (h'.whiskerLeft.comp (Reads.associator_inv.comp
    (h.whiskerRight.comp Reads.associator)))).comp hm.whiskerLeft

/-- Squares lie over one another if the squares that they read as do. -/
theorem overCell_of_readsOver {u u₀ v v₀ : z ⟶ w} {p p₀ q q₀ : X ⟶ Y}
    {n : u ≫ e' ≅ e ≫ F.map p} {eu : u ≅ u₀} {ep : p ≅ p₀} {L : e ≅ E} {R : e' ≅ E'}
    {N : u₀ ≫ E' ≅ E ≫ F.map p₀} {m : v ≫ e' ≅ e ≫ F.map q} {ev : v ≅ v₀} {eq : q ≅ q₀}
    {K : v₀ ≫ E' ≅ E ≫ F.map q₀} (h : ReadsOver F n eu ep L R N) (h' : ReadsOver F m ev eq L R K)
    {t : u ⟶ v} {t₀ : u₀ ⟶ v₀} {s : p ⟶ q} {s₀ : p₀ ⟶ q₀} (ht : Reads t eu ev t₀)
    (hs : Reads s ep eq s₀) (H : F.OverCell N K t₀ s₀) : F.OverCell n m t s := by
  have hF : Reads (F.map₂ s) (F.map₂Iso ep) (F.map₂Iso eq) (F.map₂ s₀) := by
    have := congrArg F.map₂ hs
    simpa [Reads] using this
  exact Reads.eq (ht.whiskerRight.comp h') (h.comp hF.whiskerLeft) H

/-- Squares that lie over one another, with ends replaced. -/
theorem readsOver_of_overCell {u u₀ : z ⟶ w} {p p₀ : X ⟶ Y} (L : e ≅ E) (R : e' ≅ E') {eu : u ≅ u₀}
    {ep : p ≅ p₀} {S : u ≫ E' ≅ E ≫ F.map p} {N : u₀ ≫ E' ≅ E ≫ F.map p₀}
    (h : F.OverCell S N eu.hom ep.hom) :
    ReadsOver F (whiskerLeftIso u R ≪≫ S ≪≫ whiskerRightIso L.symm _) eu ep L R N := by
  unfold Pseudofunctor.OverCell LegsComm at h
  simp only [ReadsOver, Reads, readComp, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc, inv_hom_whiskerRight_assoc, PrelaxFunctor.map₂Iso_hom]
  rw [← h, whisker_exchange_assoc]

/-- A further reading of a square. -/
theorem ReadsOver.trans {u u₀ u₁ : z ⟶ w} {p p₀ p₁ : X ⟶ Y} {E₁ : z ⟶ F.obj X} {E₁' : w ⟶ F.obj Y}
    {n : u ≫ e' ≅ e ≫ F.map p} {eu : u ≅ u₀} {ep : p ≅ p₀} {L : e ≅ E} {R : e' ≅ E'}
    {N : u₀ ≫ E' ≅ E ≫ F.map p₀} {fu : u₀ ≅ u₁} {fp : p₀ ≅ p₁} {L' : E ≅ E₁} {R' : E' ≅ E₁'}
    {K : u₁ ≫ E₁' ≅ E₁ ≫ F.map p₁} (h : ReadsOver F n eu ep L R N)
    (h' : ReadsOver F N fu fp L' R' K) :
    ReadsOver F n (eu ≪≫ fu) (ep ≪≫ fp) (L ≪≫ L') (R ≪≫ R') K := by
  have hF : F.map₂Iso (ep ≪≫ fp) = F.map₂Iso ep ≪≫ F.map₂Iso fp := Iso.ext (F.map₂_comp _ _)
  unfold ReadsOver
  rw [hF, readComp_trans, readComp_trans]
  exact Reads.trans h h'

/-- An isomorphism of the end of an identity square. -/
theorem readsOver_idOver (i : e ≅ E) :
    ReadsOver F (F.idOver e) (Iso.refl _) (Iso.refl _) i i (F.idOver E) := by
  have hF : F.map₂Iso (Iso.refl (𝟙 X)) = Iso.refl _ := Iso.ext (F.map₂_id _)
  unfold ReadsOver
  rw [hF]
  simp only [Reads, readComp, Pseudofunctor.idOver, Iso.trans_hom, Iso.refl_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, id_whiskerRight, Bicategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id, Iso.symm_hom, Category.assoc, whisker_exchange]
  simp

end Plain

section Identities

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] {D : Type u₂} [Bicategory.{w₂, v₂} D] {F : P ⥤ᵖ D}
  {z : D} {X : P}

/-- The end of an identity square read further. -/
theorem ReadsOver.endIso {e e' E E' : z ⟶ F.obj X} {u : z ⟶ z} {p : X ⟶ X}
    {n : u ≫ e' ≅ e ≫ F.map p} {eu : u ≅ 𝟙 z} {ep : p ≅ 𝟙 X} {L : e ≅ E} {R : e' ≅ E}
    (h : ReadsOver F n eu ep L R (F.idOver E)) (i : E ≅ E') :
    ReadsOver F n eu ep (L ≪≫ i) (R ≪≫ i) (F.idOver E') := by
  simpa only [Iso.trans_refl] using h.trans (readsOver_idOver i)

variable (F) {e e' E : z ⟶ F.obj X}

/-- A square that reads as an identity square. -/
theorem readsOver_idOver_iff {n : 𝟙 z ≫ e' ≅ e ≫ F.map (𝟙 X)} {L : e ≅ E} {R : e' ≅ E} :
    ReadsOver F n (Iso.refl _) (Iso.refl _) L R (F.idOver E) ↔
      n.hom = (λ_ e').hom ≫ R.hom ≫ L.inv ≫ (ρ_ e).inv ≫ e ◁ (F.mapId X).inv := by
  have hF : F.map₂Iso (Iso.refl (𝟙 X)) = Iso.refl _ := Iso.ext (F.map₂_id _)
  have hL : (readComp L (Iso.refl (F.map (𝟙 X)))).hom = (whiskerRightIso L (F.map (𝟙 X))).hom := by
    simp [readComp]
  unfold ReadsOver
  rw [hF, Reads, hL, ← Iso.eq_comp_inv (whiskerRightIso L (F.map (𝟙 X)))]
  refine Eq.congr_right ?_
  simp only [readComp, Pseudofunctor.idOver, Iso.trans_hom, Iso.refl_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, id_whiskerRight, whiskerRightIso_inv,
    Category.id_comp, Iso.symm_hom, Category.assoc, whisker_exchange]
  simp

/-- An identity square after a 1-morphism. -/
theorem readsOver_pasteNat_idNat {z' : D} (t : z' ⟶ z) {n : 𝟙 z ≫ e' ≅ e ≫ F.map (𝟙 X)}
    {L : e ≅ E} {R : e' ≅ E} (h : ReadsOver F n (Iso.refl _) (Iso.refl _) L R (F.idOver E)) :
    ReadsOver F (CategoryTheory.Bicategory.pasteNat (idNat t).symm n) (Iso.refl _) (Iso.refl _)
      (whiskerLeftIso t L) (whiskerLeftIso t R) (F.idOver (t ≫ E)) := by
  rw [readsOver_idOver_iff] at h ⊢
  simp only [CategoryTheory.Bicategory.pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, h, idNat]
  bicategory

/-- The image of an identity square before a 1-morphism. -/
theorem readsOver_mapSquare_id {y : P} {G : D ⥤ᵖ D} {H : P ⥤ᵖ P} {e e' E : z ⟶ F.obj y}
    {n : 𝟙 z ≫ e' ≅ e ≫ F.map (𝟙 y)} {L : e ≅ E} {R : e' ≅ E}
    (h : ReadsOver F n (Iso.refl _) (Iso.refl _) L R (F.idOver E))
    {σ : G.obj (F.obj y) ⟶ F.obj (H.obj y)}
    (nσ : G.map (F.map (𝟙 y)) ≫ σ ≅ σ ≫ F.map (H.map (𝟙 y)))
    (hσ : nσ.hom ≫ σ ◁ (F.map₂ (H.mapId y).hom ≫ (F.mapId (H.obj y)).hom) =
      (G.map₂ (F.mapId y).hom ≫ (G.mapId (F.obj y)).hom) ▷ σ ≫ (λ_ σ).hom ≫ (ρ_ σ).inv) :
    ReadsOver F (CategoryTheory.Bicategory.pasteNat (G.mapSquare n) nσ) (G.mapId z) (H.mapId y)
      (whiskerRightIso (G.map₂Iso L) σ) (whiskerRightIso (G.map₂Iso R) σ)
      (F.idOver (G.map E ≫ σ)) := by
  rw [readsOver_idOver_iff] at h
  have hn : nσ.hom = (G.map₂ (F.mapId y).hom ≫ (G.mapId (F.obj y)).hom) ▷ σ ≫ (λ_ σ).hom ≫
      (ρ_ σ).inv ≫ σ ◁ ((F.mapId (H.obj y)).inv ≫ F.map₂ (H.mapId y).inv) := by
    rw [← reassoc_of% hσ]
    simp [← Bicategory.whiskerLeft_comp]
  have hρ : G.map₂ (ρ_ e).inv ≫ G.map₂ (e ◁ (F.mapId y).inv) ≫ (G.mapComp e (F.map (𝟙 y))).hom =
      (ρ_ _).inv ≫ G.map e ◁ ((G.mapId _).inv ≫ G.map₂ (F.mapId y).inv) := by
    rw [Pseudofunctor.map₂_whisker_left, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Pseudofunctor.mapComp_id_right_hom, Category.assoc, Category.assoc,
      ← G.map₂_comp_assoc, Iso.inv_hom_id, G.map₂_id, Category.id_comp, Bicategory.whiskerLeft_comp]
  have hm : (G.mapSquare n).hom = (G.mapId z).hom ▷ G.map e' ≫ (λ_ _).hom ≫ G.map₂ R.hom ≫
      G.map₂ L.inv ≫ (ρ_ _).inv ≫ G.map e ◁ ((G.mapId _).inv ≫ G.map₂ (F.mapId y).inv) := by
    simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, h,
      PrelaxFunctor.map₂_comp, Category.assoc, hρ, Pseudofunctor.map₂_left_unitor,
      Iso.inv_hom_id_assoc]
  have hc : ((G.mapId (F.obj y)).inv ≫ G.map₂ (F.mapId y).inv) ≫
      G.map₂ (F.mapId y).hom ≫ (G.mapId (F.obj y)).hom = 𝟙 _ := by
    rw [Category.assoc, ← G.map₂_comp_assoc, Iso.inv_hom_id, G.map₂_id, Category.id_comp,
      Iso.inv_hom_id]
  have hH : (F.mapId (H.obj y)).inv ≫ F.map₂ (H.mapId y).inv ≫ F.map₂ (H.mapId y).hom =
      (F.mapId (H.obj y)).inv := by
    rw [← F.map₂_comp, Iso.inv_hom_id, F.map₂_id, Category.comp_id]
  simp only [ReadsOver, Reads, readComp, Pseudofunctor.idOver, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    CategoryTheory.Bicategory.pasteNat, hm, hn]
  calc
    _ = 𝟙 _ ⊗≫ (G.mapId z).hom ▷ G.map e' ▷ σ ⊗≫ G.map₂ R.hom ▷ σ ⊗≫ G.map₂ L.inv ▷ σ ⊗≫
          G.map e ◁ (((G.mapId (F.obj y)).inv ≫ G.map₂ (F.mapId y).inv) ≫
            G.map₂ (F.mapId y).hom ≫ (G.mapId (F.obj y)).hom) ▷ σ ⊗≫
          (G.map e ◁ σ ◁ ((F.mapId (H.obj y)).inv ≫ F.map₂ (H.mapId y).inv) ⊗≫
            G.map₂ L.hom ▷ (σ ≫ F.map (H.map (𝟙 y)))) ⊗≫
          G.map E ◁ σ ◁ F.map₂ (H.mapId y).hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (G.mapId z).hom ▷ G.map e' ▷ σ ⊗≫ G.map₂ R.hom ▷ σ ⊗≫ G.map₂ L.inv ▷ σ ⊗≫
          (G.map e ◁ (ρ_ σ).inv ≫
            G.map e ◁ σ ◁ ((F.mapId (H.obj y)).inv ≫ F.map₂ (H.mapId y).inv) ≫
            G.map₂ L.hom ▷ (σ ≫ F.map (H.map (𝟙 y)))) ⊗≫
          G.map E ◁ σ ◁ F.map₂ (H.mapId y).hom ⊗≫ 𝟙 _ := by
      rw [hc]
      bicategory
    _ = 𝟙 _ ⊗≫ (G.mapId z).hom ▷ G.map e' ▷ σ ⊗≫ G.map₂ R.hom ▷ σ ⊗≫
          (G.map₂ L.inv ≫ G.map₂ L.hom) ▷ σ ⊗≫
          G.map E ◁ σ ◁ ((F.mapId (H.obj y)).inv ≫ F.map₂ (H.mapId y).inv ≫
            F.map₂ (H.mapId y).hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange_assoc]
      bicategory
    _ = _ := by
      rw [hH, ← G.map₂_comp, Iso.inv_hom_id, G.map₂_id]
      bicategory

end Identities

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {a a' b b' c : LinearModuleEnd k A} {h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator a}
  {h' : BraidFamily (OppEnd.monoidal k A).toTensorAssociator a'}
  {g : BraidFamily (OppEnd.monoidal k A).toTensorAssociator b}
  {g' : BraidFamily (OppEnd.monoidal k A).toTensorAssociator b'}

/-- The cell over an associator reads as an identity square. -/
theorem readsOver_associatorCell (h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator a)
    (g : BraidFamily (OppEnd.monoidal k A).toTensorAssociator b)
    (l : BraidFamily (OppEnd.monoidal k A).toTensorAssociator c) (X : LinearModuleEnd k A) (m : M) :
    ReadsOver (P := M) (D := M) X.1.toPseudofunctor
      (cellSquare k A (associatorCell (OppEnd.monoidal k A).pentagonator h g l) X m)
      (readAssoc k A a b c (X.1.obj m)) (readAssoc k A a b c m) (readFamilyLeft k A h g l X m)
      (readFamilyRight k A h g l X m) (X.1.toPseudofunctor.idOver _) := by
  rw [cellSquare_associatorCell]
  exact readsOver_of_overCell (P := M) (D := M) (eu := Iso.refl _) (ep := Iso.refl _) _ _
    (Pseudofunctor.OverCell.refl _)

/-- The cell over `f ⊗ 𝟙` reads as the cell over `f`. -/
theorem readsOver_tensorCell_idCell {f : a ⟶ a'}
    (γ : CellOver (OppEnd.monoidal k A).toTensorAssociator h h' f)
    (l : BraidFamily (OppEnd.monoidal k A).toTensorAssociator c) (X : LinearModuleEnd k A) (m : M) :
    ReadsOver (P := M) (D := M) X.1.toPseudofunctor
      (cellSquare k A (HigherFusion.tensorCell γ (idCell l)) X m)
      (readRight k A f c (X.1.obj m)) (readRight k A f c m) (readTensorFamily k A h l X m)
      (readTensorFamily k A h' l X m)
      (CategoryTheory.Bicategory.pasteNat (f.hom.trans.naturality ((l X).hom.trans.app m)).symm
        (cellSquare k A γ X (c.1.obj m))) := by
  rw [cellSquare_tensorCell]
  exact readsOver_of_overCell (P := M) (D := M) _ _
    (core_squareIdInner (F := X.1.toPseudofunctor) (G := a.1.toPseudofunctor)
      (G' := a'.1.toPseudofunctor) (f.hom.trans.naturality ((l X).hom.trans.app m))
      (cellSquare_idCell k A l X m) ((h X).hom.trans.naturality (𝟙 (c.1.obj m)))
      ((h X).hom.trans.naturality_id (c.1.obj m)) (cellSquare k A γ X (c.1.obj m)))

/-- The cell over `𝟙 ⊗ f` reads as the image of the cell over `f`. -/
theorem readsOver_idCell_tensorCell (h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator a)
    {f : b ⟶ b'} (γ : CellOver (OppEnd.monoidal k A).toTensorAssociator g g' f)
    (X : LinearModuleEnd k A) (m : M) :
    ReadsOver (P := M) (D := M) X.1.toPseudofunctor
      (cellSquare k A (HigherFusion.tensorCell (idCell h) γ) X m)
      (readLeft k A a f (X.1.obj m)) (readLeft k A a f m) (readTensorFamily k A h g X m)
      (readTensorFamily k A h g' X m)
      (CategoryTheory.Bicategory.pasteNat (a.1.toPseudofunctor.mapSquare (cellSquare k A γ X m))
        ((h X).hom.trans.naturality (f.hom.trans.app m))) := by
  rw [cellSquare_tensorCell]
  exact readsOver_of_overCell (P := M) (D := M) _ _
    (core_squareIdOuter (F := X.1.toPseudofunctor) (G := a.1.toPseudofunctor)
      ((h X).hom.trans.naturality (f.hom.trans.app m)) (cellSquare k A γ X m)
      (cellSquare_idCell k A h X (b'.1.obj m)))

end FurtherProofs.EmergentFermions

end
