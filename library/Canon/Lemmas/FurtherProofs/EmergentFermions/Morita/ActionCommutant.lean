/-
The action of a monoidal 2-category commutes with the endofunctors of the module.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.ComparisonFunctor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionPassMap
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangePseudofunctor

/-!
# The action over the endofunctors

A module 2-category `M` over `C` is a module 2-category over its endofunctors. The actions of the
objects, 1-morphisms and 2-morphisms of `C` are module 2-functors, module transformations and module
modifications over the endofunctors, and form a pseudofunctor.

* `FurtherProofs.EmergentFermions.comm`: the pseudofunctor.
* `FurtherProofs.EmergentFermions.isLinear_evalModule`,
  `FurtherProofs.EmergentFermions.isLinear_comm`: the evaluation action and the pseudofunctor are
  linear on 2-morphisms.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open HigherFusion.LinearModuleEnd (cellApp)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {R : Type u₁} [Bicategory.{w₁, v₁} R] {Q : Type u₂} [Bicategory.{w₂, v₂} Q] (T : R ⥤ᵖ Q)
  {a b c : R} {x x' : a ⟶ b} {y y' : b ⟶ c} {z z₁ z₂ : a ⟶ c}

/-- Images of 2-morphisms after a composition constraint. -/
theorem core_mapAfterMerge {p : x ≫ y ⟶ z} {q : z ⟶ z₁} {r : z₁ ⟶ z₂} {t : x ≫ y ⟶ z₂}
    (h : p ≫ q ≫ r = t) : (((T.mapComp x y).inv ≫ T.map₂ p) ≫ T.map₂ q) ≫ T.map₂ r =
      (T.mapComp x y).inv ≫ T.map₂ t := by
  simp [← h]

/-- Images of 2-morphisms between composition constraints. -/
theorem core_mapBeforeSplit {s : z ⟶ x ≫ y} {p : x ⟶ x'} {q : y ⟶ y'} {r : x' ≫ y' ⟶ z₁}
    {r' : z₁ ⟶ z₂} {t : z ⟶ z₂} (h : s ≫ (p ▷ y ≫ x' ◁ q) ≫ r ≫ r' = t) :
    (T.map₂ s ≫ (T.mapComp x y).hom) ≫ T.map₂ p ▷ T.map y ≫ T.map x' ◁ T.map₂ q ≫
      ((T.mapComp x' y').inv ≫ T.map₂ r) ≫ T.map₂ r' = T.map₂ t := by
  simp [← h, T.map₂_whisker_left, T.map₂_whisker_right]

end Plain

section Linear

variable (k : Type w) [Field k] {R : Type u₁} [Bicategory.{w₁, v₁} R] {Q : Type u₂}
  [Bicategory.{w₂, v₂} Q] [∀ a b : Q, Preadditive (a ⟶ b)] [∀ a b : Q, Linear k (a ⟶ b)]

/-- A pseudofunctor is linear if and only if it preserves linear combinations of 2-morphisms. -/
theorem isLinear_iff_map₂_add_smul [∀ a b : R, Preadditive (a ⟶ b)]
    [∀ a b : R, Linear k (a ⟶ b)] {T : R ⥤ᵖ Q} : T.IsLinear k ↔
      ∀ {a b : R} {f g : a ⟶ b} (η θ : f ⟶ g) (r : k),
        T.map₂ (η + r • θ) = T.map₂ η + r • T.map₂ θ := by
  refine ⟨fun h a b f g η θ r => ?_, fun h => ⟨fun a b => ⟨fun {f g η θ} => ?_⟩,
    fun a b => ⟨fun {f g} η r => ?_⟩⟩⟩
  · have := h.additive a b
    have := h.linear a b
    exact (T.mapFunctor a b).map_add.trans (congrArg _ ((T.mapFunctor a b).map_smul r θ))
  · exact (by simpa using h η θ 1 : T.map₂ (η + θ) = T.map₂ η + T.map₂ θ)
  · have h₀ : T.map₂ (0 : f ⟶ g) = 0 := by simpa using h (0 : f ⟶ g) 0 1
    exact (by simpa [h₀] using h 0 η r : T.map₂ (r • η) = r • T.map₂ η)

variable [LocallyLinear k Q] {a b c : Q} {f g : a ⟶ b} {u v : b ⟶ c}

/-- Horizontal composites are linear in the first 2-morphism. -/
theorem core_linearFirst (α β : f ⟶ g) (γ : u ⟶ v) (r : k) :
    (α + r • β) ▷ u ≫ g ◁ γ = α ▷ u ≫ g ◁ γ + r • (β ▷ u ≫ g ◁ γ) := by
  simp [LocallyLinear.add_whiskerRight (k := k), LocallyLinear.smul_whiskerRight]

/-- Horizontal composites are linear in the second 2-morphism. -/
theorem core_linearSecond (α : f ⟶ g) (γ δ : u ⟶ v) (r : k) :
    α ▷ u ≫ g ◁ (γ + r • δ) = α ▷ u ≫ g ◁ γ + r • (α ▷ u ≫ g ◁ δ) := by
  simp [LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.whiskerLeft_smul]

end Linear

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The action of a 2-morphism is a module modification over the endofunctors. -/
theorem actPassMap₂_mem {c c' : C} {f g : c ⟶ c'} (η : f ⟶ g) :
    ModuleTwoFunctor.Transformation.IsModuleModification
      (θ := actPassMap (k := k) (A := A) f) (θ' := actPassMap g) ((curryPseudo A.act).map₂ η) := by
  intro F m
  refine core_modification (Q := M) (A.actHomIso (Iso.refl f) ((evalModule k A).actIdIso F m))
    (A.actHomIso (Iso.refl g) ((evalModule k A).actIdIso F m)) (backNat (𝟙 F) f (𝟙 m))
    (backNat (𝟙 F) g (𝟙 m)) ?_ (backNat_map₂ (𝟙 (𝟙 F)) η (𝟙 (𝟙 m)))
  refine (A.act.map₂_comp _ _).symm.trans ((congrArg A.act.map₂ (Prod.ext ?_ ?_)).trans
    (A.act.map₂_comp _ _))
  · exact (Category.comp_id η).trans (Category.id_comp η).symm
  · exact (congrArg (· ≫ ((evalModule k A).actIdIso F m).hom)
      ((evalAct k A).map₂_id ((𝟙 F ×ₘ 𝟙 m : (F, m) ⟶ (F, m))))).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The unit constraint of the action is a module modification over the endofunctors. -/
def actPassId (c : C) : actPassMap (𝟙 c) ≅ 𝟙 (actPassFunctor k A c) :=
  ModuleTwoFunctor.isoMk ((curryPseudo A.act).mapId c) fun F m => by
    have e (m : M) : ((curryPseudo A.act).mapId c).hom.as.app m = (A.actIdIso c m).hom :=
      (congrArg (· ≫ _) (A.act.map₂_id _)).trans (Category.id_comp _)
    rw [e, e]
    exact core_idComparison (D := M) (backNat (𝟙 F) (𝟙 c) (𝟙 m))
      ((evalModule k A).actHomIso (Iso.refl (𝟙 F)) (A.actIdIso c m)).hom
      ((A.actHomIso (Iso.refl (𝟙 c)) ((evalModule k A).actIdIso F m)).hom ≫
        (A.actIdIso c (F.1.obj m)).hom)
      (A.actHomIso (Iso.refl (𝟙 c)) ((evalModule k A).actIdIso F m).symm).hom
      (A.actIdIso c (F.1.obj m)).hom ((evalModule k A).actIdIso F (A.actObj c m))
      ((A.actHomIso (Iso.refl (𝟙 c)) ((evalModule k A).actIdIso F m)).inv_hom_id_assoc _)
      (backNat_id F c m)

/-- The composition constraint of the action is a module modification over the endofunctors. -/
def actPassComp {c c' c'' : C} (f : c ⟶ c') (g : c' ⟶ c'') :
    actPassMap (k := k) (A := A) (f ≫ g) ≅ actPassMap f ≫ actPassMap g :=
  ModuleTwoFunctor.isoMk ((curryPseudo A.act).mapComp f g) fun F m => by
    let E := evalModule k A
    let i := E.actIdIso F m
    let P := E.actComp (𝟙 F) (𝟙 F) (A.actHom f (𝟙 m)) (A.actHom g (𝟙 m)) ≪≫
      E.actHomIso (Iso.refl _) (A.actComp f g (𝟙 m) (𝟙 m))
    let P' := A.actComp f g (E.actHom (𝟙 F) (𝟙 m)) (E.actHom (𝟙 F) (𝟙 m)) ≪≫
      A.actHomIso (Iso.refl _) (E.actComp (𝟙 F) (𝟙 F) (𝟙 m) (𝟙 m))
    have h₁ : LegsComm (sqVPaste (backNat (𝟙 F) f (𝟙 m)) (backNat (𝟙 F) g (𝟙 m)))
        (backNat (𝟙 F ≫ 𝟙 F) (f ≫ g) (𝟙 m ≫ 𝟙 m)) P.hom P'.hom :=
      LegsComm.inv P.symm P'.symm (backNat_comp (𝟙 F) (𝟙 F) f g (𝟙 m) (𝟙 m))
    have h₂ : LegsComm (backNat (𝟙 F ≫ 𝟙 F) (f ≫ g) (𝟙 m ≫ 𝟙 m)) (backNat (𝟙 F) (f ≫ g) (𝟙 m))
        (E.actHomIso (λ_ (𝟙 F)) (A.actHomIso (Iso.refl (f ≫ g)) (λ_ (𝟙 m)))).hom
        (A.actHomIso (Iso.refl (f ≫ g)) (E.actHomIso (λ_ (𝟙 F)) (λ_ (𝟙 m)))).hom :=
      backNat_map₂ (λ_ (𝟙 F)).hom (𝟙 (f ≫ g)) (λ_ (𝟙 m)).hom
    refine (congrArg (_ ≫ ·) (ModuleTwoFunctor.Transformation.compComparison_hom
      (actPassMap (k := k) (A := A) f) (actPassMap g) F m)).trans ?_
    refine core_compComparison (D := M) (backNat (𝟙 F) f (𝟙 m)) (backNat (𝟙 F) g (𝟙 m))
      (backNat (𝟙 F) (f ≫ g) (𝟙 m)) _ _ _ (A.actHomIso (Iso.refl f) i.symm)
      (A.actHomIso (Iso.refl g) i.symm) (A.actHomIso (Iso.refl (f ≫ g)) i.symm).hom _
      (E.actHomIso (Iso.refl (𝟙 F)) (Twist.actTransComp A f g m)).hom ?_ ?_
      (h₁.comp h₂)
    · refine core_mapAfterMerge (Q := M) E.act (Prod.ext ?_ ?_)
      · exact (Category.id_comp _).trans (Category.comp_id _)
      · exact (Category.assoc _ _ _).symm.trans
          (A.actComp f g (𝟙 m) (𝟙 m) ≪≫ A.actHomIso (Iso.refl _) (λ_ (𝟙 m))).hom_inv_id
    · refine core_mapBeforeSplit (Q := M) A.act (Prod.ext ?_ ?_)
      · change 𝟙 (f ≫ g) ≫ (𝟙 f ▷ g ≫ f ◁ 𝟙 g) ≫ 𝟙 (f ≫ g) ≫ 𝟙 (f ≫ g) = 𝟙 (f ≫ g)
        simp
      · exact (congrArg ((λ_ (𝟙 (F.1.obj m))).inv ≫ ·)
          (mapId_inv_whisker_mapComp E.act (F, m))).trans (Iso.inv_hom_id_assoc _ _)

variable [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]

/-- The action of an object as an endofunctor over the endofunctors. -/
def commObj (c : C) : LinearModuleEnd k (evalModule k A) :=
  ⟨actPassFunctor k A c, (isLinear_iff_map₂_add_smul k).2 fun η θ r =>
    ModuleTwoCategory.IsLinear.map₂_add_smul_right (A := A) (𝟙 (𝟙 c)) η θ r⟩

/-- **The action as a pseudofunctor to the endofunctors over the endofunctors.** -/
def comm : C ⥤ᵖ LinearModuleEnd k (evalModule k A) where
  obj c := commObj k A c
  map f := InducedBicategory.mkHom (actPassMap f)
  map₂ η := InducedBicategory.mkHom₂ ⟨(curryPseudo A.act).map₂ η, actPassMap₂_mem k A η⟩
  map₂_id f := InducedBicategory.hom₂_ext (Subtype.ext ((curryPseudo A.act).map₂_id f))
  map₂_comp η θ := InducedBicategory.hom₂_ext (Subtype.ext ((curryPseudo A.act).map₂_comp η θ))
  mapId c := InducedBicategory.isoMk (actPassId k A c)
  mapComp f g := InducedBicategory.isoMk (actPassComp k A f g)
  map₂_whisker_left f _ _ η := InducedBicategory.hom₂_ext
    (Subtype.ext ((curryPseudo A.act).map₂_whisker_left f η))
  map₂_whisker_right η h := InducedBicategory.hom₂_ext
    (Subtype.ext ((curryPseudo A.act).map₂_whisker_right η h))
  map₂_associator f g h := InducedBicategory.hom₂_ext
    (Subtype.ext ((curryPseudo A.act).map₂_associator f g h))
  map₂_left_unitor f := InducedBicategory.hom₂_ext
    (Subtype.ext ((curryPseudo A.act).map₂_left_unitor f))
  map₂_right_unitor f := InducedBicategory.hom₂_ext
    (Subtype.ext ((curryPseudo A.act).map₂_right_unitor f))

variable [LocallyLinear k M]

/-- The evaluation module is linear. -/
theorem isLinear_evalModule : (evalModule k A).IsLinear k where
  map₂_add_smul_right {F _ _ m' f _ _ g'} η θ θ' r :=
    (congrArg (· ▷ f.hom.trans.app m' ≫ F.1.map g' ◁ cellApp k A η m')
      ((isLinear_iff_map₂_add_smul k).1 F.2 θ θ' r)).trans (core_linearFirst (Q := M) k _ _ _ _)
  map₂_add_smul_left {F _ _ m' _ _ _ _} η η' θ r :=
    core_linearSecond (Q := M) k (F.1.map₂ θ) (cellApp k A η m') (cellApp k A η' m') r

/-- The action is linear on 2-morphisms. -/
theorem isLinear_comm :
    have := isLinear_evalModule k A
    (comm k A).IsLinear k := by
  have := isLinear_evalModule k A
  exact (isLinear_iff_map₂_add_smul k).2 fun η θ r => InducedBicategory.hom₂_ext
    (ModuleTwoFunctor.modification_ext fun m =>
      ModuleTwoCategory.IsLinear.map₂_add_smul_left (A := A) η θ (𝟙 (𝟙 m)) r)

end FurtherProofs.EmergentFermions

end
