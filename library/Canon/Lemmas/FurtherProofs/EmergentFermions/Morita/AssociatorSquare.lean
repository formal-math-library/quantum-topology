/-
The squares of module transformations composed with associators.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionSquare

/-!
# Squares of transformations next to associators

The components of the associators of module 2-functors are identities. So a transformation after or
before an associator has the square of the transformation, up to unitors, with its ends regrouped.

* `FurtherProofs.EmergentFermions.actionSquare_assocInv_comp`,
  `FurtherProofs.EmergentFermions.actionSquare_comp_assocInv`: the squares.
* `FurtherProofs.EmergentFermions.actionSquare_betweenAssoc`: a transformation between two
  associators.
* `FurtherProofs.EmergentFermions.actionSquare_aroundAssoc`: two transformations around an
  associator.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open HigherFusion.ModuleTwoFunctor (assocTransformationInv assocχIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] {Q : Type u₂} [Bicategory.{w₂, v₂} Q] (F : D ⥤ᵖ Q)
  {a b : D} {p q : Q}

/-- The square of a composite with an identity on the left. -/
theorem core_actionUnitLeft {u : a ⟶ b} {x y : F.obj a ⟶ p} {z : F.obj b ⟶ q} {v : p ⟶ q}
    (e : x ≅ y) (N : F.map u ≫ z ≅ y ≫ v) {S : F.map (𝟙 a ≫ u) ≫ z ≅ x ≫ 𝟙 p ≫ v}
    {K : x ≫ 𝟙 p ≅ (F.map (𝟙 a) ≫ 𝟙 _) ≫ y} {i : 𝟙 (F.obj a) ≅ F.map (𝟙 a) ≫ 𝟙 _}
    (hi : i.inv = (ρ_ _).hom ≫ (F.mapId a).hom)
    (hK : K = whiskerRightIso e (𝟙 p) ≪≫ ρ_ y ≪≫ (λ_ y).symm ≪≫ whiskerRightIso i y)
    (h : LegsComm S (sqVPaste (whiskerRightIso (ρ_ _).symm y ≪≫ K.symm) N)
      (F.mapComp (𝟙 a) u).hom (𝟙 _)) :
    LegsComm S (N ≪≫ whiskerRightIso e.symm v) (F.map₂ (λ_ u).hom) (λ_ v).hom := by
  subst hK
  unfold LegsComm at h ⊢
  rw [Bicategory.whiskerLeft_id, Category.comp_id] at h
  rw [← h, F.map₂_left_unitor]
  simp only [sqVPaste, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    Iso.trans_inv, whiskerRightIso_inv, Iso.symm_inv, hi]
  calc
    _ = 𝟙 _ ⊗≫ (F.mapComp (𝟙 a) u).hom ▷ z ⊗≫
          ((F.mapId a).hom ▷ (F.map u ≫ z) ≫ 𝟙 _ ◁ N.hom) ⊗≫ e.inv ▷ v ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The square of a composite with an identity on the right. -/
theorem core_actionUnitRight {u : a ⟶ b} {x : F.obj a ⟶ p} {y z : F.obj b ⟶ q} {v : p ⟶ q}
    (e : y ≅ z) (N : F.map u ≫ y ≅ x ≫ v) {S : F.map (u ≫ 𝟙 b) ≫ z ≅ x ≫ v ≫ 𝟙 q}
    {K : y ≫ 𝟙 q ≅ (F.map (𝟙 b) ≫ 𝟙 _) ≫ z} {i : 𝟙 (F.obj b) ≅ F.map (𝟙 b) ≫ 𝟙 _}
    (hi : i.inv = (ρ_ _).hom ≫ (F.mapId b).hom)
    (hK : K = whiskerRightIso e (𝟙 q) ≪≫ ρ_ z ≪≫ (λ_ z).symm ≪≫ whiskerRightIso i z)
    (h : LegsComm S (sqVPaste N (whiskerRightIso (ρ_ _).symm z ≪≫ K.symm))
      (F.mapComp u (𝟙 b)).hom (𝟙 _)) :
    LegsComm S (whiskerLeftIso (F.map u) e.symm ≪≫ N) (F.map₂ (ρ_ u).hom) (ρ_ v).hom := by
  subst hK
  unfold LegsComm at h ⊢
  rw [Bicategory.whiskerLeft_id, Category.comp_id] at h
  rw [← h, F.map₂_right_unitor]
  simp only [sqVPaste, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    Iso.trans_inv, whiskerRightIso_inv, Iso.symm_inv, hi]
  bicategory

/-- The ends of a commuting pair of squares can be changed. -/
theorem core_legsEnd {a b a' b' : Q} {x y : a ⟶ b} {x' : a' ⟶ b'} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'}
    {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂} {s : u ⟶ u₂} {t : v ⟶ v₂}
    (h : LegsComm n m s t) (e : x ≅ y) :
    LegsComm (n ≪≫ whiskerRightIso e v) (m ≪≫ whiskerRightIso e v₂) s t := by
  unfold LegsComm at h ⊢
  simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [reassoc_of% h, whisker_exchange]

/-- The ends of a commuting pair of squares can be changed, the second square having a changed
right end already. -/
theorem core_legsBothEnds {a b a' b' : Q} {x y : a ⟶ b} {x' x₂' : a' ⟶ b'} {u u₂ : a ⟶ a'}
    {v v₂ : b ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {r : x' ≅ x₂'} {m : u₂ ≫ x₂' ≅ x ≫ v₂} {s : u ⟶ u₂}
    {t : v ⟶ v₂} (h : LegsComm n (whiskerLeftIso u₂ r ≪≫ m) s t) (e : x ≅ y) :
    LegsComm (n ≪≫ whiskerRightIso e v) (whiskerLeftIso u₂ r ≪≫ m ≪≫ whiskerRightIso e v₂) s t := by
  simpa only [Iso.trans_assoc] using core_legsEnd h e

/-- The image of a whiskered 2-morphism between composition constraints. -/
theorem core_mapWhisker {c : D} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    ((F.mapComp f g).hom ≫ F.map f ◁ F.map₂ η) ≫ (F.mapComp f g').inv = F.map₂ (f ◁ η) := by
  simp

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (E F G : ModuleTwoFunctor (evalModule k A) (evalModule k A))
  {P : ModuleTwoFunctor (evalModule k A) (evalModule k A)}

/-- The square of a transformation after an associator. -/
theorem actionSquare_assocInv_comp (θ : (E.comp F).comp G ⟶ P) (H : LinearModuleEnd k A) (m : M) :
    LegsComm (actionSquare (assocTransformationInv E F G ≫ θ) H m)
      (actionSquare θ H m ≪≫ whiskerRightIso (assocχIso E F G H m) _) (H.1.map₂ (λ_ _).hom)
      (λ_ _).hom :=
  core_actionUnitLeft (Q := M) H.1.toPseudofunctor (assocχIso E F G H m).symm (actionSquare θ H m)
    (i := ((evalModule k A).actIdIso H _).symm) rfl rfl
    (actionSquare_comp (assocTransformationInv E F G) θ H m)

/-- The square of a transformation before an associator. -/
theorem actionSquare_comp_assocInv (θ : P ⟶ E.comp (F.comp G)) (H : LinearModuleEnd k A) (m : M) :
    LegsComm (actionSquare (θ ≫ assocTransformationInv E F G) H m)
      (whiskerLeftIso _ (assocχIso E F G H m) ≪≫ actionSquare θ H m) (H.1.map₂ (ρ_ _).hom)
      (ρ_ _).hom :=
  core_actionUnitRight (Q := M) H.1.toPseudofunctor (assocχIso E F G H m).symm (actionSquare θ H m)
    (i := ((evalModule k A).actIdIso H _).symm) rfl rfl
    (actionSquare_comp θ (assocTransformationInv E F G) H m)

variable (E' F' G' : ModuleTwoFunctor (evalModule k A) (evalModule k A))
  {P' : ModuleTwoFunctor (evalModule k A) (evalModule k A)}

/-- The square of a transformation between two associators. -/
theorem actionSquare_betweenAssoc (θ : (E.comp F).comp G ⟶ E'.comp (F'.comp G'))
    (H : LinearModuleEnd k A) (m : M) :
    LegsComm
      (actionSquare (assocTransformationInv E F G ≫ θ ≫ assocTransformationInv E' F' G') H m)
      (whiskerLeftIso _ (assocχIso E' F' G' H m) ≪≫ actionSquare θ H m ≪≫
        whiskerRightIso (assocχIso E F G H m) _)
      (H.1.map₂ (λ_ (θ.trans.app m ≫ 𝟙 _) ≪≫ ρ_ (θ.trans.app m)).hom)
      (λ_ (θ.trans.app (H.1.obj m) ≫ 𝟙 _) ≪≫ ρ_ (θ.trans.app (H.1.obj m))).hom := by
  have h₁ := actionSquare_assocInv_comp E F G (θ ≫ assocTransformationInv E' F' G') H m
  have h₂ := core_legsBothEnds (Q := M) (actionSquare_comp_assocInv E' F' G' θ H m)
    (assocχIso E F G H m)
  refine (h₁.comp h₂).of_eq ?_ rfl
  rw [Iso.trans_hom]
  exact (H.1.map₂_comp _ _).symm

/-- The square of two transformations around an associator. -/
theorem actionSquare_aroundAssoc (θ : P ⟶ E.comp (F.comp G)) (θ' : (E.comp F).comp G ⟶ P')
    (H : LinearModuleEnd k A) (m : M) :
    LegsComm (actionSquare (θ ≫ assocTransformationInv E F G ≫ θ') H m)
      (whiskerRightIso (H.1.mapComp _ _) _ ≪≫ sqVPaste (actionSquare θ H m)
        (actionSquare θ' H m ≪≫ whiskerRightIso (assocχIso E F G H m) _))
      (H.1.map₂ (whiskerLeftIso (θ.trans.app m) (λ_ _)).hom)
      (whiskerLeftIso (θ.trans.app (H.1.obj m)) (λ_ _)).hom := by
  have h₁ := actionSquare_comp θ (assocTransformationInv E F G ≫ θ') H m
  have h₂ := LegsComm.sqVPaste_left (actionSquare θ H m) (actionSquare_assocInv_comp E F G θ' H m)
  have h₃ := LegsComm.inv (H.1.mapComp (θ.trans.app m) (θ'.trans.app m)) (Iso.refl _)
    (LegsComm.trans_left (H.1.mapComp (θ.trans.app m) (θ'.trans.app m))
      (sqVPaste (actionSquare θ H m) (actionSquare θ' H m ≪≫
        whiskerRightIso (assocχIso E F G H m) _)))
  exact ((h₁.comp h₂).comp h₃).of_eq (core_mapWhisker (D := M) (Q := M) H.1.toPseudofunctor _ _)
    ((Category.comp_id _).trans (Category.id_comp _))

end FurtherProofs.EmergentFermions

end
