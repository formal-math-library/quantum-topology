/-
The exchange of a composite of two module 2-functors.
-/
import Canon.HigherFusion.FusionTwo.ModuleComposite
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.ActionLeft
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.FunctorExchangeSplit

/-!
# Exchange of composite module 2-functors

Let `Y` and `Z` be module 2-functors over the endofunctors of a module 2-category. An endofunctor is
exchanged with `Y` followed by `Z` by exchanging it first with `Z` and then with `Y`. The squares
and cells of this exchange are pasted from those of the factors.

* `FurtherProofs.EmergentFermions.exchangeNat_composite`,
  `FurtherProofs.EmergentFermions.exchangeSquare_composite`: the squares.
* `FurtherProofs.EmergentFermions.exchangeSplit_composite`: the exchange with a composite of two
  endofunctors.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Pseudofunctor (OverCell)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {E : Type u₁} [Bicategory.{w₁, v₁} E] {F : D ⥤ᵖ E}

/-- Squares read from the same square along the same legs are equal. -/
theorem core_legsUnique {a b a' b' : D} {x : a ⟶ b} {x' : a' ⟶ b'} {u v : a ⟶ a'} {p q : b ⟶ b'}
    {n : u ≫ x' ≅ x ≫ p} {m m' : v ≫ x' ≅ x ≫ q} {s : u ≅ v} {t : p ≅ q}
    (h : LegsComm n m s.hom t.hom) (h' : LegsComm n m' s.hom t.hom) : m = m' := by
  unfold LegsComm at h h'
  ext
  rw [← cancel_epi (s.hom ▷ x'), h, h']

/-- A unit trivialised in two steps is dropped. -/
theorem core_dropUnit_trans {a : D} {d : E} {y y' : a ⟶ a} (i : y ≅ y') (j : y' ≅ 𝟙 a)
    (l : y ≅ 𝟙 a) (h : i.hom ≫ j.hom = l.hom) (ψ : F.obj a ⟶ d) :
    (F.map₂ i.hom ▷ ψ ≫ F.map y' ◁ 𝟙 ψ) ≫ (dropUnit j ψ).hom = (dropUnit l ψ).hom := by
  simp [← h]

/-- The splitting of a composite, from splittings of its factors and an exchange of the middle
ones. -/
def splitComposite {p q p₁ : D} {o o₁ o₂ : E} {x : p ⟶ q} {h' : p ⟶ p₁} {g' : p₁ ⟶ q}
    (y : x ≅ h' ≫ g') {c : o ⟶ F.obj p} {h : o ⟶ o₁} {g : o₁ ⟶ F.obj p} (z : c ≅ h ≫ g)
    {k : o₁ ⟶ o₂} {g₁ : o₂ ⟶ F.obj p₁} (ν : k ≫ g₁ ≅ g ≫ F.map h') {l : o ⟶ o₂} (κ : h ≫ k ≅ l) :
    c ≫ F.map x ≅ l ≫ g₁ ≫ F.map g' :=
  whiskerRightIso z _ ≪≫ whiskerLeftIso (h ≫ g) (F.map₂Iso y ≪≫ F.mapComp h' g') ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso h ((α_ _ _ _).symm ≪≫ whiskerRightIso ν.symm _ ≪≫ α_ _ _ _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso κ _

/-- The associativity cell of a composite, between padded 1-morphisms, from the splitting. -/
theorem core_splitComposite {p q p₁ : D} {o o₁ o₂ : E} {x : p ⟶ q} {h' : p ⟶ p₁} {g' : p₁ ⟶ q}
    {i : q ⟶ q} (μ : i ≅ 𝟙 q) (y : x ≅ h' ≫ g') {c : o ⟶ F.obj p} {h : o ⟶ o₁} {g : o₁ ⟶ F.obj p}
    (z : c ≅ h ≫ g) {k : o₁ ⟶ o₂} {g₁ : o₂ ⟶ F.obj p₁} (ν : k ≫ g₁ ≅ g ≫ F.map h') {l : o ⟶ o₂}
    (κ : h ≫ k ≅ l) {ωY : x ≫ i ≅ 𝟙 p ≫ (h' ≫ 𝟙 p₁) ≫ g'}
    (hY : ωY.hom = x ◁ μ.hom ≫ (ρ_ x).hom ≫ y.hom ≫ (ρ_ h').inv ▷ g' ≫ (λ_ _).inv)
    {ωZ : c ≫ F.map (𝟙 p) ≅ 𝟙 o ≫ (h ≫ 𝟙 o₁) ≫ g}
    (hZ : ωZ.hom = c ◁ (F.mapId p).hom ≫ (ρ_ c).hom ≫ z.hom ≫ (ρ_ h).inv ▷ g ≫ (λ_ _).inv)
    {N : (k ≫ 𝟙 o₂) ≫ g₁ ≅ g ≫ F.map (h' ≫ 𝟙 p₁)}
    (hN : N.inv = g ◁ F.map₂ (ρ_ h').hom ≫ ν.inv ≫ (ρ_ k).inv ▷ g₁)
    {m : (h ≫ 𝟙 o₁) ≫ k ≫ 𝟙 o₂ ≅ l ≫ 𝟙 o₂}
    (hm : m.hom = (ρ_ h).hom ▷ (k ≫ 𝟙 o₂) ≫ h ◁ (ρ_ k).hom ≫ κ.hom ≫ (ρ_ l).inv) :
    ((whiskerLeftIso (c ≫ F.map x) (F.map₂Iso μ ≪≫ F.mapId q) ≪≫ ρ_ _).symm ≪≫
        (α_ _ _ _ ≪≫ whiskerLeftIso c ((F.mapComp _ _).symm ≪≫ F.map₂Iso ωY ≪≫
            F.mapComp₃ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso ωZ (F.map (h' ≫ 𝟙 _) ≫ F.map g') ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso (𝟙 o) (α_ _ _ _ ≪≫ whiskerLeftIso (h ≫ 𝟙 o₁) ((α_ _ _ _).symm ≪≫
            whiskerRightIso N.symm _ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
              whiskerRightIso m (g₁ ≫ F.map g'))) ≪≫ λ_ _) ≪≫ whiskerRightIso (ρ_ l) _ =
      splitComposite y z ν κ := by
  have hF : F.map x ◁ (F.map₂Iso μ ≪≫ F.mapId q).inv ≫ (F.mapComp x i).inv ≫ F.map₂ ωY.hom ≫
        (F.mapComp₃ (𝟙 p) (h' ≫ 𝟙 _) g').hom =
      (ρ_ _).hom ≫ F.map₂ y.hom ≫ (F.mapComp h' g').hom ≫ F.map₂ (ρ_ h').inv ▷ F.map g' ≫
        (λ_ _).inv ≫ (F.mapId p).inv ▷ _ := by
    have e₁ : F.map x ◁ (F.map₂Iso μ ≪≫ F.mapId q).inv ≫ (F.mapComp x i).inv ≫
        F.map₂ (x ◁ μ.hom) ≫ F.map₂ (ρ_ x).hom = (ρ_ _).hom := by
      rw [Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_right_unitor]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      have e₀ : F.map₂ μ.hom ≫ (F.mapId q).hom = (F.map₂Iso μ ≪≫ F.mapId q).hom := rfl
      rw [← Bicategory.whiskerLeft_comp_assoc (F.map x) (F.map₂ μ.hom), e₀,
        Bicategory.whiskerLeft_inv_hom_assoc]
    have e₂ : F.map₂ ((ρ_ h').inv ▷ g') ≫ F.map₂ (λ_ _).inv ≫
          (F.mapComp₃ (𝟙 p) (h' ≫ 𝟙 _) g').hom =
        (F.mapComp h' g').hom ≫ F.map₂ (ρ_ h').inv ▷ F.map g' ≫ (λ_ _).inv ≫
          (F.mapId p).inv ▷ _ := by
      simp only [Pseudofunctor.mapComp₃, Iso.trans_hom, whiskerLeftIso_hom,
        Pseudofunctor.mapComp_id_left_hom, Category.assoc]
      rw [← F.map₂_comp_assoc (λ_ _).inv, Iso.inv_hom_id, F.map₂_id, Category.id_comp,
        Pseudofunctor.map₂_whisker_right]
      simp only [Category.assoc]
      rw [← whisker_exchange, ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]
    simp only [hY, F.map₂_comp, Category.assoc, e₂]
    rw [reassoc_of% e₁]
  have hG : c ◁ (F.mapId p).inv ≫ ωZ.hom =
      (ρ_ c).hom ≫ z.hom ≫ (ρ_ h).inv ▷ g ≫ (λ_ _).inv := by
    rw [hZ, Bicategory.whiskerLeft_inv_hom_assoc]
  have hρ : F.map₂ (ρ_ h').inv ≫ F.map₂ (ρ_ h').hom = 𝟙 _ := by
    rw [← F.map₂_comp, Iso.inv_hom_id, F.map₂_id]
  generalize F.map₂Iso μ ≪≫ F.mapId q = j at hF ⊢
  ext
  simp only [splitComposite, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.trans_inv, whiskerLeftIso_inv, hN, hm, F.map₂Iso_hom]
  calc
    _ = 𝟙 _ ⊗≫ c ◁ (F.map x ◁ j.inv ≫ (F.mapComp x i).inv ≫ F.map₂ ωY.hom ≫
          (F.mapComp₃ (𝟙 p) (h' ≫ 𝟙 _) g').hom) ⊗≫ ωZ.hom ▷ (F.map (h' ≫ 𝟙 _) ≫ F.map g') ⊗≫
          h ◁ g ◁ F.map₂ (ρ_ h').hom ▷ F.map g' ⊗≫ h ◁ ν.inv ▷ F.map g' ⊗≫
            κ.hom ▷ (g₁ ≫ F.map g') ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ c ◁ F.map₂ y.hom ⊗≫ c ◁ (F.mapComp h' g').hom ⊗≫
          c ◁ F.map₂ (ρ_ h').inv ▷ F.map g' ⊗≫
          (c ◁ (F.mapId p).inv ≫ ωZ.hom) ▷ (F.map (h' ≫ 𝟙 _) ≫ F.map g') ⊗≫
          h ◁ g ◁ F.map₂ (ρ_ h').hom ▷ F.map g' ⊗≫ h ◁ ν.inv ▷ F.map g' ⊗≫
            κ.hom ▷ (g₁ ≫ F.map g') ⊗≫ 𝟙 _ := by
      rw [hF]
      bicategory
    _ = 𝟙 _ ⊗≫ c ◁ F.map₂ y.hom ⊗≫ c ◁ (F.mapComp h' g').hom ⊗≫
          (c ◁ F.map₂ (ρ_ h').inv ▷ F.map g' ≫ z.hom ▷ (F.map (h' ≫ 𝟙 _) ≫ F.map g')) ⊗≫
          h ◁ g ◁ F.map₂ (ρ_ h').hom ▷ F.map g' ⊗≫ h ◁ ν.inv ▷ F.map g' ⊗≫
            κ.hom ▷ (g₁ ≫ F.map g') ⊗≫ 𝟙 _ := by
      rw [hG]
      bicategory
    _ = 𝟙 _ ⊗≫ c ◁ F.map₂ y.hom ⊗≫
          (c ◁ (F.mapComp h' g').hom ≫ z.hom ▷ (F.map h' ≫ F.map g')) ⊗≫
          h ◁ g ◁ (F.map₂ (ρ_ h').inv ≫ F.map₂ (ρ_ h').hom) ▷ F.map g' ⊗≫
            h ◁ ν.inv ▷ F.map g' ⊗≫ κ.hom ▷ (g₁ ≫ F.map g') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ (c ◁ F.map₂ y.hom ≫ z.hom ▷ _) ⊗≫ (h ≫ g) ◁ (F.mapComp h' g').hom ⊗≫
          h ◁ ν.inv ▷ F.map g' ⊗≫ κ.hom ▷ (g₁ ≫ F.map g') ⊗≫ 𝟙 _ := by
      rw [hρ, whisker_exchange]
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

/-- A cell between padded 1-morphisms from the cell without the padding. -/
theorem core_splitPadded {a b c : D} {x : a ⟶ b} {i : b ⟶ b} (μ : i ≅ 𝟙 b) {h : a ⟶ c} {g : c ⟶ b}
    (ω : x ≫ i ≅ 𝟙 a ≫ (h ≫ 𝟙 c) ≫ g) :
    ω.hom = x ◁ μ.hom ≫ (ρ_ x).hom ≫ (((whiskerLeftIso x μ ≪≫ ρ_ x).symm ≪≫ ω ≪≫ λ_ _) ≪≫
      whiskerRightIso (ρ_ h) g).hom ≫ (ρ_ h).inv ▷ g ≫ (λ_ _).inv := by
  simp

/-- A square between padded 1-morphisms from the square without the padding. -/
theorem core_naturalPadded {a b : E} {p q : D} {k : a ⟶ b} {g : a ⟶ F.obj p} {g₁ : b ⟶ F.obj q}
    {h : p ⟶ q} (N : (k ≫ 𝟙 b) ≫ g₁ ≅ g ≫ F.map (h ≫ 𝟙 q)) :
    N.inv = g ◁ F.map₂ (ρ_ h).hom ≫ (whiskerRightIso (ρ_ k).symm g₁ ≪≫ N ≪≫
      whiskerLeftIso g (F.map₂Iso (ρ_ h))).inv ≫ (ρ_ k).inv ▷ g₁ := by
  have e : g ◁ F.map₂ (ρ_ h).hom ≫ g ◁ F.map₂ (ρ_ h).inv = 𝟙 _ := by
    rw [← Bicategory.whiskerLeft_comp, ← F.map₂_comp, Iso.hom_inv_id, F.map₂_id,
      Bicategory.whiskerLeft_id]
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, F.map₂Iso_inv,
    Category.assoc, reassoc_of% e, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
    Category.comp_id]

/-- Merging two padded images, from the composition constraint. -/
theorem core_mergeInv {G : E ⥤ᵖ E} {o p q : E} (x : o ⟶ p) (y : p ⟶ q) :
    (G.map₂ (𝟙 (x ≫ y)) ▷ 𝟙 _ ≫ G.map (x ≫ y) ◁ (λ_ (𝟙 (G.obj q))).inv) ≫
        (G.mapComp x y).hom ▷ (𝟙 _ ≫ 𝟙 _) ≫ (α_ _ _ _).hom ≫ G.map x ◁ ((α_ _ _ _).inv ≫
          ((ρ_ (G.map y)).hom ≫ (λ_ _).inv) ▷ 𝟙 _ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv =
      (ρ_ _).hom ≫ (G.mapComp x y).hom ≫ (ρ_ _).inv ▷ _ ≫ _ ◁ (ρ_ _).inv := by
  rw [G.map₂_id]
  bicategory

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  {G G' : LinearModuleEnd k A} {m m' m'' : M}

/-- The composition constraint of the evaluation at an endofunctor. -/
theorem evalModule_mapComp (G : LinearModuleEnd k A) (x : m ⟶ m') (y : m' ⟶ m'') :
    ((Reduction.actLeft (evalModule k A) G).mapComp x y).hom = (ρ_ _).hom ≫ (G.1.mapComp x y).hom ≫
      (ρ_ (G.1.map x)).inv ▷ _ ≫ _ ◁ (ρ_ (G.1.map y)).inv :=
  (Reduction.actLeft_mapComp_hom (evalModule k A) G x y).trans
    (core_mergeInv (G := G.1.toPseudofunctor) x y)

/-- Merging two 1-morphisms on which an endofunctor acts. -/
theorem evalModule_mergeRight (G : LinearModuleEnd k A) (x : m ⟶ m') (y : m' ⟶ m'') :
    ((evalModule k A).mergeRight G x y).hom = (ρ_ (G.1.map x)).hom ▷ (G.1.map y ≫ 𝟙 _) ≫
      G.1.map x ◁ (ρ_ _).hom ≫ (G.1.mapComp x y).inv ≫ (ρ_ _).inv := by
  have h : (evalModule k A).mergeRight G x y = (ρ_ _ ≪≫ G.1.mapComp x y ≪≫
      whiskerRightIso (ρ_ (G.1.map x)).symm _ ≪≫ whiskerLeftIso _ (ρ_ (G.1.map y)).symm).symm :=
    Iso.ext_inv ((Reduction.actLeft_mapComp_hom (evalModule k A) G x y).symm.trans
      (evalModule_mapComp G x y))
  rw [h]
  simp only [Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv,
    Category.assoc]
  rw [whisker_exchange_assoc]

variable (Y Z : ModuleTwoFunctor (evalModule k A) (evalModule k A))

/-- The exchange with a composite is natural in the object as those with the factors. -/
theorem exchangeNat_composite (G : LinearModuleEnd k A) (x : m ⟶ m') :
    exchangeNat (Y.comp Z) G x = CategoryTheory.Bicategory.pasteNat (exchangeNat Z G (Y.map x))
      (Z.toPseudofunctor.mapSquare (exchangeNat Y G x)) :=
  core_legsUnique (D := M) (s := ρ_ (G.1.map (Z.map (Y.map x))))
    (t := (Y.comp Z).map₂Iso (ρ_ (G.1.map x)))
    (overCell_exchangeNat (Y.comp Z) G x) (LegsComm.pasteNat (overCell_exchangeNat Z G (Y.map x))
      (Z.toPseudofunctor.mapSquare_legsComm (overCell_exchangeNat Y G x)))

/-- The exchange with a composite is natural in the endofunctor as those with the factors. -/
theorem exchangeSquare_composite (θ : G ⟶ G') (m : M) :
    exchangeSquare (Y.comp Z) θ m =
      CategoryTheory.Bicategory.pasteNat (exchangeSquare Z θ (Y.obj m))
        (Z.toPseudofunctor.mapSquare (exchangeSquare Y θ m)) := by
  have h := OverCell.comp (overCell_χNat_map₂ Z (𝟙 θ) (Y.mapId m).hom)
    (overCell_exchangeSquare Z θ (Y.obj m))
  refine core_legsUnique (D := M) (s := dropUnit (F := G.1.toPseudofunctor) ((Y.comp Z).mapId m)
      (θ.hom.trans.app ((Y.comp Z).obj m))) (t := (Y.comp Z).map₂Iso
        (dropUnit (F := G.1.toPseudofunctor) (Iso.refl (𝟙 m)) (θ.hom.trans.app m)))
    (overCell_exchangeSquare (Y.comp Z) θ m) (LegsComm.pasteNat (LegsComm.of_eq h ?_ ?_)
      (Z.toPseudofunctor.mapSquare_legsComm (overCell_exchangeSquare Y θ m)))
  · exact core_dropUnit_trans (F := G.1.toPseudofunctor) (Z.map₂Iso (Y.mapId m))
      (Z.mapId (Y.obj m)) ((Y.comp Z).mapId m) rfl _
  · exact congrArg Z.map₂ (core_dropUnit_trans (F := G.1.toPseudofunctor) (Y.mapId m)
      (Iso.refl _) (Y.mapId m) (Category.comp_id _) _)

/-- **The exchange of two endofunctors with a composite splits as those with the factors.** -/
theorem exchangeSplit_composite (G H : LinearModuleEnd k A) (m : M) :
    exchangeSplit (Y.comp Z) G H m = splitComposite (F := Z.toPseudofunctor)
      (exchangeSplit Y G H m) (exchangeSplit Z G H (Y.obj m)) (exchangeNat Z G (Y.χApp H m))
      (G.1.mapComp (Z.χApp H (Y.obj m)) (Z.map (Y.χApp H m))).symm :=
  core_splitComposite (D := M) (E := M) (F := Z.toPseudofunctor) (Y.mapId _)
    (exchangeSplit Y G H m) (exchangeSplit Z G H (Y.obj m)) (exchangeNat Z G (Y.χApp H m))
    (G.1.mapComp (Z.χApp H (Y.obj m)) (Z.map (Y.χApp H m))).symm (ωY := Y.ω G H m)
    (core_splitPadded (D := M) _ _) (ωZ := Z.ω G H (Y.obj m)) (core_splitPadded (D := M) _ _)
    (N := Z.χNat (𝟙 G) (Y.χApp H m))
    (core_naturalPadded (D := M) (E := M) (F := Z.toPseudofunctor) _)
    (m := (evalModule k A).mergeRight G (Z.χApp H (Y.obj m)) (Z.map (Y.χApp H m)))
    (evalModule_mergeRight G _ _)

end FurtherProofs.EmergentFermions
