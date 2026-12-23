/-
The pentagonator of module endofunctors lies in the centre.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.ReadSquares

/-!
# Pentagonators of half-braided module endofunctors

At an endofunctor and an object the five bracketings of a fourfold composite half-braiding read as
one 1-morphism, and the cells over associators as identity squares.  Hence the pentagonator is a
2-morphism of the centre.

* `FurtherProofs.EmergentFermions.pentagonator_cellCompatible`: families of 1-morphisms.
* `FurtherProofs.EmergentFermions.pentagonator_cellCompatible_oppEnd`: half-braidings.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Vertices

variable {Q : Type u₁} [Bicategory.{w₁, v₁} Q] (A B C : Q ⥤ᵖ Q) {y₀ y₁ y₂ y₃ y₄ : Q}
  (p : y₀ ⟶ y₁) (q : C.obj y₁ ⟶ y₂) (r : B.obj y₂ ⟶ y₃) (s : A.obj y₃ ⟶ y₄)
  {K₁ K₂ K₅ : A.obj (B.obj (C.obj y₀)) ⟶ y₄} {G₁ G₂ : A.obj (B.obj (C.obj y₁)) ⟶ y₄}
  {G₃ : A.obj (B.obj y₂) ⟶ y₄} {G₄ : B.obj (C.obj y₁) ⟶ y₃} {G₇ : C.obj y₀ ⟶ y₂}

/-- A composite of two factors, read to the left. -/
abbrev readLeftComp {z : Q} {K : A.obj y₀ ⟶ z} {f : y₀ ⟶ y₁} {G : A.obj y₁ ⟶ z} {g : y₁ ⟶ y₂}
    {k : A.obj y₂ ⟶ z} (t : K ≅ A.map f ≫ G) (t' : G ≅ A.map g ≫ k) : K ≅ A.map (f ≫ g) ≫ k :=
  t ≪≫ whiskerLeftIso _ t' ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (A.mapComp f g).symm k

/-- A composite of two factors, read to the right. -/
abbrev readRightComp {z : Q} {K : A.obj y₀ ⟶ z} {G f : y₀ ⟶ y₁} {k : A.obj y₁ ⟶ z}
    (t : K ≅ A.map G ≫ k) (t' : G ≅ f) : K ≅ A.map f ≫ k :=
  t ≪≫ whiskerRightIso (A.map₂Iso t') k

/-- Three factors regrouped. -/
abbrev pentagonRegroup : A.map (B.map (C.map p)) ≫ A.map (B.map q ≫ r) ≫ s ≅
    A.map (B.map (C.map p ≫ q) ≫ r) ≫ s :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso ((A.mapComp _ _).symm ≪≫
    A.map₂Iso ((α_ _ _ _).symm ≪≫ whiskerRightIso (B.mapComp (C.map p) q).symm r)) s

/-- Readings to the right compose. -/
theorem core_readRightComp_trans {z : Q} {K : A.obj y₀ ⟶ z} {G f f' : y₀ ⟶ y₁} {k : A.obj y₁ ⟶ z}
    (t : K ≅ A.map G ≫ k) (t' : G ≅ f) (t'' : f ≅ f') :
    readRightComp A (readRightComp A t t') t'' = readRightComp A t (t' ≪≫ t'') := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc,
    PrelaxFunctor.map₂_comp, comp_whiskerRight]

/-- The two readings of `(h (g l)) m`. -/
theorem core_pentagonVertex₂ (t₄ : K₂ ≅ A.map (B.map (C.map p)) ≫ G₂) (t₅ : G₂ ≅ A.map G₄ ≫ s)
    (t₆ : G₄ ≅ B.map q ≫ r) :
    (t₄ ≪≫ whiskerLeftIso _ (readRightComp A t₅ t₆)) ≪≫ pentagonRegroup A B C p q r s =
      readRightComp A (readLeftComp A t₄ t₅) (whiskerLeftIso _ t₆ ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (B.mapComp (C.map p) q).symm r) := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Category.assoc, PrelaxFunctor.map₂_comp, comp_whiskerRight,
    Pseudofunctor.map₂_whisker_left, Bicategory.whiskerLeft_comp]
  simp

/-- The two readings of `(h g) (l m)`. -/
theorem core_pentagonVertex₃ (t₁₂ : K₅ ≅ A.map (B.map G₇) ≫ G₃) (t₃ : G₃ ≅ A.map r ≫ s)
    (t₁₁ : G₇ ≅ C.map p ≫ q) :
    readRightComp (B.comp A) t₁₂ t₁₁ ≪≫ whiskerLeftIso _ t₃ ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (A.mapComp _ _).symm s =
      readRightComp A (readLeftComp A t₁₂ t₃) (whiskerRightIso (B.map₂Iso t₁₁) r) := by
  ext
  change (t₁₂.hom ≫ A.map₂ (B.map₂ t₁₁.hom) ▷ G₃) ≫ A.map (B.map (C.map p ≫ q)) ◁ t₃.hom ≫
      (α_ _ _ _).inv ≫ (A.mapComp _ _).inv ▷ s =
    (t₁₂.hom ≫ A.map (B.map G₇) ◁ t₃.hom ≫ (α_ _ _ _).inv ≫ (A.mapComp _ _).inv ▷ s) ≫
      A.map₂ (B.map₂ t₁₁.hom ▷ r) ▷ s
  simp only [Category.assoc, Pseudofunctor.map₂_whisker_right, comp_whiskerRight,
    inv_hom_whiskerRight_assoc, ← whisker_exchange_assoc]
  simp

/-- The two readings of `((h g) l) m`. -/
theorem core_pentagonVertex₁ (t₁ : K₁ ≅ A.map (B.map (C.map p)) ≫ G₁)
    (t₂ : G₁ ≅ A.map (B.map q) ≫ G₃) (t₃ : G₃ ≅ A.map r ≫ s) :
    (t₁ ≪≫ whiskerLeftIso _ (readLeftComp A t₂ t₃)) ≪≫ pentagonRegroup A B C p q r s =
      readLeftComp (B.comp A) (f := C.map p) (g := q) t₁ t₂ ≪≫
        whiskerLeftIso _ t₃ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (A.mapComp _ _).symm s := by
  ext
  change (t₁.hom ≫ _ ◁ (t₂.hom ≫ _ ◁ t₃.hom ≫ (α_ _ _ _).inv ≫ (A.mapComp _ _).inv ▷ s)) ≫
      (α_ _ _ _).inv ≫ ((A.mapComp _ _).inv ≫
        A.map₂ ((α_ _ _ _).inv ≫ (B.mapComp (C.map p) q).inv ▷ r)) ▷ s =
    (t₁.hom ≫ _ ◁ t₂.hom ≫ (α_ _ _ _).inv ≫ ((A.mapComp _ _).inv ≫
        A.map₂ (B.mapComp (C.map p) q).inv) ▷ G₃) ≫
      A.map (B.map (C.map p ≫ q)) ◁ t₃.hom ≫ (α_ _ _ _).inv ≫ (A.mapComp _ _).inv ▷ s
  have e₁ : A.map (B.map (C.map p)) ◁ (A.mapComp (B.map q) r).inv ≫
      (A.mapComp (B.map (C.map p)) (B.map q ≫ r)).inv ≫ A.map₂ (α_ _ _ _).inv =
      (α_ _ _ _).inv ≫ (A.mapComp _ _).inv ▷ A.map r ≫ (A.mapComp _ _).inv := by
    rw [A.mapComp_assoc_left_inv, Iso.inv_hom_id_assoc]
  have e₂ : (A.mapComp (B.map (C.map p) ≫ B.map q) r).inv ≫
      A.map₂ ((B.mapComp (C.map p) q).inv ▷ r) =
      A.map₂ (B.mapComp (C.map p) q).inv ▷ A.map r ≫ (A.mapComp _ _).inv := by
    simp
  calc
    _ = 𝟙 _ ⊗≫ t₁.hom ⊗≫ A.map (B.map (C.map p)) ◁ t₂.hom ⊗≫
          (A.map (B.map (C.map p)) ≫ A.map (B.map q)) ◁ t₃.hom ⊗≫
          (A.map (B.map (C.map p)) ◁ (A.mapComp (B.map q) r).inv ≫
            (A.mapComp (B.map (C.map p)) (B.map q ≫ r)).inv ≫ A.map₂ (α_ _ _ _).inv) ▷ s ⊗≫
          A.map₂ ((B.mapComp (C.map p) q).inv ▷ r) ▷ s ⊗≫ 𝟙 _ := by
      rw [PrelaxFunctor.map₂_comp]
      bicategory
    _ = 𝟙 _ ⊗≫ t₁.hom ⊗≫ A.map (B.map (C.map p)) ◁ t₂.hom ⊗≫
          ((A.map (B.map (C.map p)) ≫ A.map (B.map q)) ◁ t₃.hom ≫
            (A.mapComp _ _).inv ▷ (A.map r ≫ s)) ⊗≫
          ((A.mapComp (B.map (C.map p) ≫ B.map q) r).inv ≫
            A.map₂ ((B.mapComp (C.map p) q).inv ▷ r)) ▷ s ⊗≫ 𝟙 _ := by
      rw [e₁]
      bicategory
    _ = 𝟙 _ ⊗≫ t₁.hom ⊗≫ A.map (B.map (C.map p)) ◁ t₂.hom ⊗≫
          (A.mapComp (B.map (C.map p)) (B.map q)).inv ▷ G₃ ⊗≫
          (A.map (B.map (C.map p) ≫ B.map q) ◁ t₃.hom ≫
            A.map₂ (B.mapComp (C.map p) q).inv ▷ (A.map r ≫ s)) ⊗≫
          (A.mapComp (B.map (C.map p ≫ q)) r).inv ▷ s ⊗≫ 𝟙 _ := by
      rw [e₂, whisker_exchange]
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

end Vertices

section Squares

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] {D : Type u₂} [Bicategory.{w₂, v₂} D] {F : P ⥤ᵖ D}
  {z : D} {X : P}

/-- The coherence between three identities and two is a unitor. -/
theorem cohThreeTwo_eq {B : Type u₁} [Bicategory.{w₁, v₁} B] (o : B) :
    cohThreeTwo o = (λ_ (𝟙 o ≫ 𝟙 o)).hom := by
  simp only [cohThreeTwo]
  bicategory

/-- Three identity squares lie over two. -/
theorem core_pentagonOver {k₁ k₂ k₃ k₄ k₅ E : z ⟶ F.obj X} {a₁ a₂ a₃ a₄ a₅ : z ⟶ z}
    {p₁ p₂ p₃ p₄ p₅ : X ⟶ X} {n₁ : a₁ ≫ k₂ ≅ k₁ ≫ F.map p₁} {n₂ : a₂ ≫ k₃ ≅ k₂ ≫ F.map p₂}
    {n₃ : a₃ ≫ k₄ ≅ k₃ ≫ F.map p₃} {n₄ : a₄ ≫ k₅ ≅ k₁ ≫ F.map p₄} {n₅ : a₅ ≫ k₄ ≅ k₅ ≫ F.map p₅}
    {α₁ : a₁ ≅ 𝟙 z} {α₂ : a₂ ≅ 𝟙 z} {α₃ : a₃ ≅ 𝟙 z} {α₄ : a₄ ≅ 𝟙 z} {α₅ : a₅ ≅ 𝟙 z}
    {π₁ : p₁ ≅ 𝟙 X} {π₂ : p₂ ≅ 𝟙 X} {π₃ : p₃ ≅ 𝟙 X} {π₄ : p₄ ≅ 𝟙 X} {π₅ : p₅ ≅ 𝟙 X}
    {L₁ L₄ : k₁ ≅ E} {L₂ R₁ : k₂ ≅ E} {L₃ R₂ : k₃ ≅ E} {R₃ R₅ : k₄ ≅ E} {L₅ R₄ : k₅ ≅ E}
    (h₁ : ReadsOver F n₁ α₁ π₁ L₁ R₁ (F.idOver E)) (h₂ : ReadsOver F n₂ α₂ π₂ L₂ R₂ (F.idOver E))
    (h₃ : ReadsOver F n₃ α₃ π₃ L₃ R₃ (F.idOver E)) (h₄ : ReadsOver F n₄ α₄ π₄ L₄ R₄ (F.idOver E))
    (h₅ : ReadsOver F n₅ α₅ π₅ L₅ R₅ (F.idOver E)) (e₁ : L₁ = L₄) (e₂ : R₁ = L₂) (e₃ : R₂ = L₃)
    (e₄ : R₅ = R₃) (e₅ : R₄ = L₅) {t : a₁ ≫ a₂ ≫ a₃ ⟶ a₄ ≫ a₅} {s : p₁ ≫ p₂ ≫ p₃ ⟶ p₄ ≫ p₅}
    (ht : Reads t (readComp α₁ (readComp α₂ α₃)) (readComp α₄ α₅) (cohThreeTwo z))
    (hs : Reads s (readComp π₁ (readComp π₂ π₃)) (readComp π₄ π₅) (cohThreeTwo X)) :
    F.OverCell (F.compOver n₁ (F.compOver n₂ n₃)) (F.compOver n₄ n₅) t s := by
  subst e₁ e₂ e₃ e₄ e₅
  rw [cohThreeTwo_eq] at ht hs
  exact overCell_of_readsOver (h₁.compOver (h₂.compOver h₃)) (h₄.compOver h₅) ht hs
    (Pseudofunctor.OverCell.leftUnitor_hom _)

end Squares

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {a b c d : LinearModuleEnd k A}

/-- **The pentagonator lies in the centre**, for families of 1-morphisms. -/
theorem pentagonator_cellCompatible (h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator a)
    (g : BraidFamily (OppEnd.monoidal k A).toTensorAssociator b)
    (l : BraidFamily (OppEnd.monoidal k A).toTensorAssociator c)
    (m : BraidFamily (OppEnd.monoidal k A).toTensorAssociator d) :
    CellCompatible
      (HigherFusion.compCell (HigherFusion.tensorCell
          (associatorCell (OppEnd.monoidal k A).pentagonator h g l) (idCell m))
        (HigherFusion.compCell
          (associatorCell (OppEnd.monoidal k A).pentagonator h (tensorFamily g l) m)
          (HigherFusion.tensorCell (idCell h)
            (associatorCell (OppEnd.monoidal k A).pentagonator g l m))))
      (HigherFusion.compCell
        (associatorCell (OppEnd.monoidal k A).pentagonator (tensorFamily h g) l m)
        (associatorCell (OppEnd.monoidal k A).pentagonator h g (tensorFamily l m)))
      ((OppEnd.monoidal k A).pentagonator.app a b c d).hom := by
  refine cellCompatible_of_overCell k A fun X n => ?_
  rw [cellSquare_compCell, cellSquare_compCell, cellSquare_compCell]
  let p := (m X).hom.trans.app n
  let q := (l X).hom.trans.app (d.1.obj n)
  let r := (g X).hom.trans.app (c.1.obj (d.1.obj n))
  let s := (h X).hom.trans.app (b.1.obj (c.1.obj (d.1.obj n)))
  have h₁ := (readsOver_tensorCell_idCell k A
      (associatorCell (OppEnd.monoidal k A).pentagonator h g l) m X n).trans (P := M) (D := M)
    (readsOver_pasteNat_idNat (P := M) (D := M) X.1.toPseudofunctor
      (a.1.map (b.1.map (c.1.map p))) (readsOver_associatorCell k A h g l X (d.1.obj n)))
  have h₂ := readsOver_associatorCell k A h (tensorFamily g l) m X n
  have h₃ := (readsOver_idCell_tensorCell k A h
      (associatorCell (OppEnd.monoidal k A).pentagonator g l m) X n).trans (P := M) (D := M)
    (readsOver_mapSquare_id (P := M) (D := M) X.1.toPseudofunctor (G := a.1.toPseudofunctor)
      (H := a.1.toPseudofunctor)
      (readsOver_associatorCell k A g l m X n) ((h X).hom.trans.naturality (𝟙 _))
      ((h X).hom.trans.naturality_id _))
  have h₄ := readsOver_associatorCell k A (tensorFamily h g) l m X n
  have h₅ := readsOver_associatorCell k A h g (tensorFamily l m) X n
  let t₁ := readTensorFamily k A (tensorFamily (tensorFamily h g) l) m X n
  let t₂ := readTensorFamily k A (tensorFamily h g) l X (d.1.obj n)
  let t₃ := readTensorFamily k A h g X (c.1.obj (d.1.obj n))
  let t₄ := readTensorFamily k A (tensorFamily h (tensorFamily g l)) m X n
  let t₅ := readTensorFamily k A h (tensorFamily g l) X (d.1.obj n)
  let t₆ := readTensorFamily k A g l X (d.1.obj n)
  let t₇ := readTensorFamily k A h (tensorFamily (tensorFamily g l) m) X n
  let t₈ := readTensorFamily k A (tensorFamily g l) m X n
  let t₉ := readTensorFamily k A h (tensorFamily g (tensorFamily l m)) X n
  let t₁₀ := readTensorFamily k A g (tensorFamily l m) X n
  let t₁₁ := readTensorFamily k A l m X n
  let t₁₂ := readTensorFamily k A (tensorFamily h g) (tensorFamily l m) X n
  exact core_pentagonOver (P := M) (D := M)
    (h₁.endIso (P := M) (D := M) (pentagonRegroup (Q := M) a.1.toPseudofunctor b.1.toPseudofunctor
      c.1.toPseudofunctor p q r s))
    (h₂.endIso (P := M) (D := M) (whiskerRightIso (a.1.map₂Iso (whiskerLeftIso _ t₆ ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (b.1.mapComp (c.1.map p) q).symm r)) s))
    h₃
    (h₄.endIso (P := M) (D := M) (whiskerLeftIso _ t₃ ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (a.1.mapComp _ _).symm s))
    (h₅.endIso (P := M) (D := M)
      (whiskerRightIso (a.1.map₂Iso (whiskerRightIso (b.1.map₂Iso t₁₁) r)) s))
    (core_pentagonVertex₁ (Q := M) a.1.toPseudofunctor b.1.toPseudofunctor c.1.toPseudofunctor
      p q r s t₁ t₂ t₃)
    (core_pentagonVertex₂ (Q := M) a.1.toPseudofunctor b.1.toPseudofunctor c.1.toPseudofunctor
      p q r s t₄ t₅ t₆)
    (core_readRightComp_trans (Q := M) a.1.toPseudofunctor t₇ t₈ _)
    (core_readRightComp_trans (Q := M) a.1.toPseudofunctor t₉ t₁₀ _)
    (core_pentagonVertex₃ (Q := M) a.1.toPseudofunctor b.1.toPseudofunctor c.1.toPseudofunctor
      p q r s t₁₂ t₃ t₁₁)
    (reads_pentagonator k A (X.1.obj n) a b c d) (reads_pentagonator k A n a b c d)

/-- **The pentagonator of half-braided module endofunctors is a 2-morphism of the centre.** -/
theorem pentagonator_cellCompatible_oppEnd (h : TwoHalfBraiding (OppEnd.monoidal k A) a)
    (g : TwoHalfBraiding (OppEnd.monoidal k A) b) (l : TwoHalfBraiding (OppEnd.monoidal k A) c)
    (m : TwoHalfBraiding (OppEnd.monoidal k A) d) :
    CellCompatible
      (HigherFusion.compCell (HigherFusion.tensorCell
          (associatorCell (OppEnd.monoidal k A).pentagonator h.app g.app l.app) (idCell m.app))
        (HigherFusion.compCell
          (associatorCell (OppEnd.monoidal k A).pentagonator h.app (tensorFamily g.app l.app) m.app)
          (HigherFusion.tensorCell (idCell h.app)
            (associatorCell (OppEnd.monoidal k A).pentagonator g.app l.app m.app))))
      (HigherFusion.compCell
        (associatorCell (OppEnd.monoidal k A).pentagonator (tensorFamily h.app g.app) l.app m.app)
        (associatorCell (OppEnd.monoidal k A).pentagonator h.app g.app (tensorFamily l.app m.app)))
      ((OppEnd.monoidal k A).pentagonator.app a b c d).hom :=
  pentagonator_cellCompatible k A h.app g.app l.app m.app

end FurtherProofs.EmergentFermions

end
