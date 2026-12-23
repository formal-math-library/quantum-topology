import Canon.Lemmas.HigherFusion.FusionTwo.Module.TransformationComp

/-!
# The associator and unitors of module transformations are module modifications

For the comparison cells of identities and composites of module transformations, the componentwise
associators and unitors commute with the comparisons, which is the condition for a module
modification.

## Main results

* `HigherFusion.ActionData.mergeRight_assoc`, `mergeRight_id_left`, `mergeRight_id_right`: the
  coherence of merging.
* `HigherFusion.ModuleTwoFunctor.associator_comparison`, `leftUnitor_comparison`,
  `rightUnitor_comparison`: the modification condition for the associator and the unitors.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

section Pseudofunctor

variable {B : Type u₂} [Bicategory.{w₂, v₂} B] {D : Type u₃} [Bicategory.{w₃, v₃} D]
  (T : B ⥤ᵖ D)

/-- Composition comparisons followed by 2-cells are associative when the 2-cells are. -/
theorem mapComp_inv_map₂_assoc {a b c d : B} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {fg : a ⟶ c}
    {gh : b ⟶ d} {r s : a ⟶ d} (p : f ≫ g ⟶ fg) (p' : g ≫ h ⟶ gh) (q : fg ≫ h ⟶ r)
    (q' : f ≫ gh ⟶ s) (e : r ⟶ s)
    (hpq : p ▷ h ≫ q ≫ e = (α_ f g h).hom ≫ f ◁ p' ≫ q') :
    ((T.mapComp f g).inv ≫ T.map₂ p) ▷ T.map h ≫ (T.mapComp fg h).inv ≫ T.map₂ q ≫ T.map₂ e =
      (α_ _ _ _).hom ≫ T.map f ◁ ((T.mapComp g h).inv ≫ T.map₂ p') ≫ (T.mapComp f gh).inv ≫
        T.map₂ q' := by
  have e₁ : T.map₂ p ▷ T.map h ≫ (T.mapComp fg h).inv =
      (T.mapComp (f ≫ g) h).inv ≫ T.map₂ (p ▷ h) := by simp [T.map₂_whisker_right]
  have e₂ : T.map f ◁ T.map₂ p' ≫ (T.mapComp f gh).inv =
      (T.mapComp f (g ≫ h)).inv ≫ T.map₂ (f ◁ p') := by simp [T.map₂_whisker_left]
  rw [comp_whiskerRight, whiskerLeft_comp]
  simp only [Category.assoc]
  rw [reassoc_of% e₁, reassoc_of% e₂]
  simp only [← PrelaxFunctor.map₂_comp, hpq]
  simp only [PrelaxFunctor.map₂_comp, T.map₂_associator]
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

end Pseudofunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]

namespace ActionData

variable (A : ActionData MC N)

/-- Merging is associative. -/
theorem mergeRight_assoc (c : C) {m₀ m₁ m₂ m₃ : N} (x : m₀ ⟶ m₁) (y : m₁ ⟶ m₂) (z : m₂ ⟶ m₃) :
    (A.mergeRight c x y).hom ▷ A.actHom (𝟙 c) z ≫ (A.mergeRight c (x ≫ y) z).hom ≫
        (A.actHomIso (Iso.refl (𝟙 c)) (α_ x y z)).hom =
      (α_ _ _ _).hom ≫ A.actHom (𝟙 c) x ◁ (A.mergeRight c y z).hom ≫
        (A.mergeRight c x (y ≫ z)).hom := by
  let f : ((c, m₀) : C × N) ⟶ (c, m₁) := 𝟙 c ×ₘ x
  let g : ((c, m₁) : C × N) ⟶ (c, m₂) := 𝟙 c ×ₘ y
  let h : ((c, m₂) : C × N) ⟶ (c, m₃) := 𝟙 c ×ₘ z
  let fg : ((c, m₀) : C × N) ⟶ (c, m₂) := 𝟙 c ×ₘ (x ≫ y)
  let gh : ((c, m₁) : C × N) ⟶ (c, m₃) := 𝟙 c ×ₘ (y ≫ z)
  let p : f ≫ g ⟶ fg := (λ_ (𝟙 c)).hom ×ₘ 𝟙 (x ≫ y)
  let p' : g ≫ h ⟶ gh := (λ_ (𝟙 c)).hom ×ₘ 𝟙 (y ≫ z)
  let q : fg ≫ h ⟶ (𝟙 c ×ₘ ((x ≫ y) ≫ z)) := (λ_ (𝟙 c)).hom ×ₘ 𝟙 ((x ≫ y) ≫ z)
  let q' : f ≫ gh ⟶ (𝟙 c ×ₘ (x ≫ y ≫ z)) := (λ_ (𝟙 c)).hom ×ₘ 𝟙 (x ≫ y ≫ z)
  let e : ((𝟙 c ×ₘ ((x ≫ y) ≫ z)) : ((c, m₀) : C × N) ⟶ (c, m₃)) ⟶ (𝟙 c ×ₘ (x ≫ y ≫ z)) :=
    𝟙 (𝟙 c) ×ₘ (α_ x y z).hom
  have hpq : p ▷ h ≫ q ≫ e = (α_ f g h).hom ≫ f ◁ p' ≫ q' := by
    refine Prod.ext ?_ ?_
    · change (λ_ (𝟙 c)).hom ▷ 𝟙 c ≫ (λ_ (𝟙 c)).hom ≫ 𝟙 (𝟙 c) =
        (α_ (𝟙 c) (𝟙 c) (𝟙 c)).hom ≫ 𝟙 c ◁ (λ_ (𝟙 c)).hom ≫ (λ_ (𝟙 c)).hom
      bicategory
    · change 𝟙 (x ≫ y) ▷ z ≫ 𝟙 ((x ≫ y) ≫ z) ≫ (α_ x y z).hom =
        (α_ x y z).hom ≫ x ◁ 𝟙 (y ≫ z) ≫ 𝟙 (x ≫ y ≫ z)
      simp
  have H := mapComp_inv_map₂_assoc A.act p p' q q' e hpq
  simp only [mergeRight, actComp, actHomIso, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Category.assoc]
  exact H

/-- Merging with an identity on the left is the left unitor. -/
theorem mergeRight_id_left (c : C) {m m' : N} (x : m ⟶ m') :
    (A.actIdIso c m).inv ▷ A.actHom (𝟙 c) x ≫ (A.mergeRight c (𝟙 m) x).hom ≫
        (A.actHomIso (Iso.refl (𝟙 c)) (λ_ x)).hom = (λ_ (A.actHom (𝟙 c) x)).hom := by
  let f : ((c, m) : C × N) ⟶ (c, m') := 𝟙 c ×ₘ x
  let p : 𝟙 ((c, m) : C × N) ≫ f ⟶ (𝟙 c ×ₘ (𝟙 m ≫ x)) := (λ_ (𝟙 c)).hom ×ₘ 𝟙 (𝟙 m ≫ x)
  let q : ((𝟙 c ×ₘ (𝟙 m ≫ x)) : ((c, m) : C × N) ⟶ (c, m')) ⟶ f := 𝟙 (𝟙 c) ×ₘ (λ_ x).hom
  have hpq : p ≫ q = (λ_ f).hom := by
    refine Prod.ext ?_ ?_
    · exact Category.comp_id _
    · exact Category.id_comp _
  simp only [mergeRight, actComp, actHomIso, actIdIso, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Category.assoc]
  change (A.act.mapId (c, m)).inv ▷ A.act.map f ≫ (A.act.mapComp (𝟙 (c, m)) f).inv ≫
    A.act.map₂ p ≫ A.act.map₂ q = (λ_ (A.act.map f)).hom
  rw [← PrelaxFunctor.map₂_comp, hpq, A.act.map₂_left_unitor]
  simp

/-- Merging with an identity on the right is the right unitor. -/
theorem mergeRight_id_right (c : C) {m m' : N} (x : m ⟶ m') :
    A.actHom (𝟙 c) x ◁ (A.actIdIso c m').inv ≫ (A.mergeRight c x (𝟙 m')).hom ≫
        (A.actHomIso (Iso.refl (𝟙 c)) (ρ_ x)).hom = (ρ_ (A.actHom (𝟙 c) x)).hom := by
  let f : ((c, m) : C × N) ⟶ (c, m') := 𝟙 c ×ₘ x
  let p : f ≫ 𝟙 ((c, m') : C × N) ⟶ (𝟙 c ×ₘ (x ≫ 𝟙 m')) := (λ_ (𝟙 c)).hom ×ₘ 𝟙 (x ≫ 𝟙 m')
  let q : ((𝟙 c ×ₘ (x ≫ 𝟙 m')) : ((c, m) : C × N) ⟶ (c, m')) ⟶ f := 𝟙 (𝟙 c) ×ₘ (ρ_ x).hom
  have hpq : p ≫ q = (ρ_ f).hom := by
    refine Prod.ext ?_ ?_
    · exact (Category.comp_id _).trans unitors_equal
    · exact Category.id_comp _
  simp only [mergeRight, actComp, actHomIso, actIdIso, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Category.assoc]
  change A.act.map f ◁ (A.act.mapId (c, m')).inv ≫ (A.act.mapComp f (𝟙 (c, m'))).inv ≫
    A.act.map₂ p ≫ A.act.map₂ q = (ρ_ (A.act.map f)).hom
  rw [← PrelaxFunctor.map₂_comp, hpq, A.act.map₂_right_unitor]
  simp

end ActionData

namespace ModuleTwoFunctor

open ModuleTwoFunctorData ActionData

variable {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N}

/-- The associator commutes with the comparisons of the two composites of three module
transformations. -/
theorem associator_comparison {F G H K : ModuleTwoFunctor A B} (θ : Transformation F G)
    (φ : Transformation G H) (ψ : Transformation H K) (c : C) (m : M) :
    F.χApp c m ◁ (α_ (θ.trans.app (A.actObj c m)) (φ.trans.app (A.actObj c m))
          (ψ.trans.app (A.actObj c m))).hom ≫
        (pasteNat (θ.comparison c m) (φ.compComparison ψ c m)).hom ≫
          (B.mergeRight c (θ.trans.app m) (φ.trans.app m ≫ ψ.trans.app m)).hom ▷ K.χApp c m =
      ((pasteNat (θ.compComparison φ c m) (ψ.comparison c m)).hom ≫
          (B.mergeRight c (θ.trans.app m ≫ φ.trans.app m) (ψ.trans.app m)).hom ▷ K.χApp c m) ≫
        (B.actHomIso (Iso.refl (𝟙 c))
          (α_ (θ.trans.app m) (φ.trans.app m) (ψ.trans.app m))).hom ▷ K.χApp c m := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Transformation.compComparison_hom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (θ.comparison c m).hom ▷ (φ.trans.app _ ≫ ψ.trans.app _) ⊗≫
          B.actHom (𝟙 c) (θ.trans.app m) ◁ (φ.comparison c m).hom ▷ ψ.trans.app _ ⊗≫
          ((B.mergeRight c (θ.trans.app m) (φ.trans.app m)).hom ▷
              (H.χApp c m ≫ ψ.trans.app _) ≫
            B.actHom (𝟙 c) (θ.trans.app m ≫ φ.trans.app m) ◁ (ψ.comparison c m).hom) ⊗≫
          ((B.mergeRight c (θ.trans.app m ≫ φ.trans.app m) (ψ.trans.app m)).hom ≫
            (B.actHomIso (Iso.refl (𝟙 c))
              (α_ (θ.trans.app m) (φ.trans.app m) (ψ.trans.app m))).hom) ▷ K.χApp c m ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (θ.comparison c m).hom ▷ (φ.trans.app _ ≫ ψ.trans.app _) ⊗≫
          B.actHom (𝟙 c) (θ.trans.app m) ◁ (φ.comparison c m).hom ▷ ψ.trans.app _ ⊗≫
          (B.actHom (𝟙 c) (θ.trans.app m) ≫ B.actHom (𝟙 c) (φ.trans.app m)) ◁
            (ψ.comparison c m).hom ⊗≫
          ((B.mergeRight c (θ.trans.app m) (φ.trans.app m)).hom ▷
              B.actHom (𝟙 c) (ψ.trans.app m) ≫
            (B.mergeRight c (θ.trans.app m ≫ φ.trans.app m) (ψ.trans.app m)).hom ≫
            (B.actHomIso (Iso.refl (𝟙 c))
              (α_ (θ.trans.app m) (φ.trans.app m) (ψ.trans.app m))).hom) ▷ K.χApp c m ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = _ := by
      rw [B.mergeRight_assoc]
      bicategory

/-- The left unitor commutes with the comparisons. -/
theorem leftUnitor_comparison {F G : ModuleTwoFunctor A B} (θ : Transformation F G) (c : C)
    (m : M) :
    F.χApp c m ◁ (λ_ (θ.trans.app (A.actObj c m))).hom ≫ (θ.comparison c m).hom =
      ((pasteNat (idComparison F c m) (θ.comparison c m)).hom ≫
          (B.mergeRight c (𝟙 (F.obj m)) (θ.trans.app m)).hom ▷ G.χApp c m) ≫
        (B.actHomIso (Iso.refl (𝟙 c)) (λ_ (θ.trans.app m))).hom ▷ G.χApp c m := by
  simp only [pasteNat, idComparison, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ ((B.actIdIso c (F.obj m)).inv ▷ (F.χApp c m ≫ θ.trans.app (A.actObj c m)) ≫
            B.actHom (𝟙 c) (𝟙 (F.obj m)) ◁ (θ.comparison c m).hom) ⊗≫
          ((B.mergeRight c (𝟙 (F.obj m)) (θ.trans.app m)).hom ≫
            (B.actHomIso (Iso.refl (𝟙 c)) (λ_ (θ.trans.app m))).hom) ▷ G.χApp c m ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ 𝟙 (B.actObj c (F.obj m)) ◁ (θ.comparison c m).hom ⊗≫
          ((B.actIdIso c (F.obj m)).inv ▷ B.actHom (𝟙 c) (θ.trans.app m) ≫
            (B.mergeRight c (𝟙 (F.obj m)) (θ.trans.app m)).hom ≫
            (B.actHomIso (Iso.refl (𝟙 c)) (λ_ (θ.trans.app m))).hom) ▷ G.χApp c m ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = _ := by
      rw [B.mergeRight_id_left]
      bicategory

/-- The right unitor commutes with the comparisons. -/
theorem rightUnitor_comparison {F G : ModuleTwoFunctor A B} (θ : Transformation F G) (c : C)
    (m : M) :
    F.χApp c m ◁ (ρ_ (θ.trans.app (A.actObj c m))).hom ≫ (θ.comparison c m).hom =
      ((pasteNat (θ.comparison c m) (idComparison G c m)).hom ≫
          (B.mergeRight c (θ.trans.app m) (𝟙 (G.obj m))).hom ▷ G.χApp c m) ≫
        (B.actHomIso (Iso.refl (𝟙 c)) (ρ_ (θ.trans.app m))).hom ▷ G.χApp c m := by
  simp only [pasteNat, idComparison, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (θ.comparison c m).hom ⊗≫
          (B.actHom (𝟙 c) (θ.trans.app m) ◁ (B.actIdIso c (G.obj m)).inv ≫
            (B.mergeRight c (θ.trans.app m) (𝟙 (G.obj m))).hom ≫
            (B.actHomIso (Iso.refl (𝟙 c)) (ρ_ (θ.trans.app m))).hom) ▷ G.χApp c m ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [B.mergeRight_id_right]
      bicategory

end ModuleTwoFunctor

end HigherFusion
