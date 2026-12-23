/-
The action of an object of the monoidal 2-category passes the endofunctors of the module.
-/
import Canon.Lemmas.Bicategory.InverseSquare
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairTrans
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor.Cells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionExchange
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.EvaluationModule

/-!
# The action of an object passes the endofunctors

The 1-morphisms `c ▷ F m ⟶ F (c ▷ m)` of the endofunctors `F` of a module 2-category `M` have
inverses `F (c ▷ m) ⟶ c ▷ F m`. For a fixed object `c` they make the pseudofunctor `c ▷ -` of `M`
commute with the evaluation action of the endofunctors.

* `FurtherProofs.EmergentFermions.backApp`, `FurtherProofs.EmergentFermions.backNat`: the
  inverses and their naturality.
* `FurtherProofs.EmergentFermions.isInverseSquare_backNat`: their squares are inverse to those of
  the endofunctors.
* `FurtherProofs.EmergentFermions.actPass`, `FurtherProofs.EmergentFermions.actPassData`: the
  action of an object passes the endofunctors.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open HigherFusion.LinearModuleEnd (cellApp)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {Q : Type u₂} [Bicategory.{w₂, v₂} Q]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {a b c : B}

/-- Successive changes of a value next to an identity. -/
theorem core_mapBeside (G : B ⥤ᵖ Q) {x y z : a ⟶ b} (i : x ⟶ y) (j : y ⟶ z) {q : Q}
    {t : G.obj b ⟶ q} {u : t ⟶ t} (hu : u = 𝟙 t) {r : G.obj a ⟶ q} (e : G.map z ≫ t ⟶ r) :
    (G.map₂ i ▷ t ≫ G.map y ◁ u) ≫ (G.map₂ j ▷ t ≫ G.map z ◁ 𝟙 t) ≫ e =
      (G.map₂ (i ≫ j) ▷ t ≫ G.map z ◁ 𝟙 t) ≫ e := by
  simp [hu]

/-- The value at an identity 2-morphism next to an identity. -/
theorem core_mapId₂ (G : B ⥤ᵖ Q) (x : a ⟶ b) {q : Q} (t : G.obj b ⟶ q) :
    G.map₂ (𝟙 x) ▷ t ≫ G.map x ◁ 𝟙 t = 𝟙 (G.map x ≫ t) := by
  simp

/-- The values at 2-morphisms of the two factors commute. -/
theorem core_mapExchange (G : B × D ⥤ᵖ Q) {d d' : D} {x y : a ⟶ b} {z w : d ⟶ d'} (i : x ⟶ y)
    {u : z ⟶ z} (hu : u = 𝟙 z) (e : z ⟶ w) {r : G.obj (a, d) ⟶ G.obj (b, d')}
    (t : G.map (y ×ₘ w) ⟶ r) : G.map₂ (i ×ₘ u) ≫ G.map₂ (𝟙 y ×ₘ e) ≫ t =
      G.map₂ (𝟙 x ×ₘ e) ≫ G.map₂ (i ×ₘ 𝟙 w) ≫ t := by
  subst hu
  rw [← G.map₂_comp_assoc, ← G.map₂_comp_assoc]
  exact congrArg (fun s => G.map₂ s ≫ t) (Prod.ext
    ((Category.comp_id i).trans (Category.id_comp i).symm)
    ((Category.id_comp e).trans (Category.comp_id e).symm))

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  {F F' F'' : LinearModuleEnd k A} {c c' c'' : C} {m m' m'' : M}

/-- The 1-morphism `F (c ▷ m) ⟶ c ▷ F m`. -/
abbrev backApp (F : LinearModuleEnd k A) (c : C) (m : M) :
    F.1.obj (A.actObj c m) ⟶ A.actObj c (F.1.obj m) :=
  (passEquivalence k A).inv.app ((F, c), m)

/-- Its naturality at 1-morphisms. -/
def backNat (θ : F ⟶ F') (f : c ⟶ c') (x : m ⟶ m') :
    (F.1.map (A.actHom f x) ≫ θ.hom.trans.app (A.actObj c' m')) ≫ backApp F' c' m' ≅
      backApp F c m ≫ A.actHom f (F.1.map x ≫ θ.hom.trans.app m') :=
  (passEquivalence k A).inv.naturality ((θ ×ₘ f) ×ₘ x)

/-- The naturality is compatible with 2-morphisms. -/
theorem backNat_map₂ {θ θ' : F ⟶ F'} (η : θ ⟶ θ') {f f' : c ⟶ c'} (ζ : f ⟶ f')
    {x x' : m ⟶ m'} (ξ : x ⟶ x') : LegsComm (backNat θ f x) (backNat θ' f' x')
      (F.1.map₂ (A.act.map₂ (ζ ×ₘ ξ)) ▷ θ.hom.trans.app (A.actObj c' m') ≫
        F.1.map (A.actHom f' x') ◁ cellApp k A η (A.actObj c' m'))
      (A.act.map₂ (ζ ×ₘ (F.1.map₂ ξ ▷ θ.hom.trans.app m' ≫ F.1.map x' ◁ cellApp k A η m'))) :=
  (passEquivalence k A).inv.naturality_naturality
    (show ((θ ×ₘ f) ×ₘ x : ((F, c), m) ⟶ ((F', c'), m')) ⟶ (θ' ×ₘ f') ×ₘ x' from (η ×ₘ ζ) ×ₘ ξ)

/-- The naturality at identities. -/
theorem backNat_id (F : LinearModuleEnd k A) (c : C) (m : M) :
    LegsComm (backNat (𝟙 F) (𝟙 c) (𝟙 m)) (unitSquare (backApp F c m))
      ((F.1.map₂ (A.actIdIso c m).hom ▷ 𝟙 _ ≫ _ ◁ 𝟙 _) ≫ (ρ_ _).hom ≫
        (F.1.mapId (A.actObj c m)).hom)
      (A.act.map₂ (𝟙 (𝟙 c) ×ₘ ((ρ_ (F.1.map (𝟙 m))).hom ≫ (F.1.mapId m).hom)) ≫
        (A.actIdIso c (F.1.obj m)).hom) := by
  have h := (passEquivalence k A).inv.naturality_id ((F, c), m)
  rw [reassoc_comp_mapId, swap_comp_mapId, reassoc_comp_mapId] at h
  exact h.symm

/-- The naturality at composites. -/
theorem backNat_comp (θ : F ⟶ F') (θ' : F' ⟶ F'') (f : c ⟶ c') (f' : c' ⟶ c'') (x : m ⟶ m')
    (x' : m' ⟶ m'') : LegsComm (backNat (θ ≫ θ') (f ≫ f') (x ≫ x'))
      (sqVPaste (backNat θ f x) (backNat θ' f' x'))
      ((F.1.map₂ (A.actComp f f' x x').inv ▷ _ ≫ _ ◁ 𝟙 _) ≫
        (evalComp k A (X := (F, _)) (Y := (F', _)) (Z := (F'', _)) (θ ×ₘ A.actHom f x)
          (θ' ×ₘ A.actHom f' x')).hom)
      (A.act.map₂ (𝟙 (f ≫ f') ×ₘ (evalComp k A (X := (F, _)) (Y := (F', _)) (Z := (F'', _))
          (θ ×ₘ x) (θ' ×ₘ x')).hom) ≫ (A.actComp f f' _ _).inv) := by
  have h := (passEquivalence k A).inv.naturality_comp
    ((θ ×ₘ f) ×ₘ x : ((F, c), m) ⟶ ((F', c'), m')) ((θ' ×ₘ f') ×ₘ x' : _ ⟶ ((F'', c''), m''))
  rw [reassoc_comp_mapComp, swap_comp_mapComp, reassoc_comp_mapComp] at h
  exact h.symm

variable (k A)

/-- The action of an object passes the endofunctors. -/
def actPass (c : C) : ((Pseudofunctor.id (LinearModuleEnd k A)).prod (A.actBy c)).comp
    (evalAct k A) ⟶ (evalAct k A).comp (A.actBy c) where
  app X := backApp X.1 c X.2
  naturality f := backNat f.1 (𝟙 c) f.2
  naturality_naturality η := backNat_map₂ η.1 (𝟙 (𝟙 c)) η.2
  naturality_id X := ((backNat_id X.1 c X.2).of_eq
    (congrArg (fun t => (X.1.1.map₂ t ▷ _ ≫ _ ◁ 𝟙 _) ≫ _) (actBy_mapId A c X.2).symm)
    (congrArg (fun t => _ ≫ t) (actBy_mapId A c _).symm)).symm
  naturality_comp {X Y Z} f g := by
    have h := (backNat_map₂ (𝟙 (f.1 ≫ g.1)) (λ_ (𝟙 c)).inv (𝟙 (f.2 ≫ g.2))).comp
      (backNat_comp f.1 g.1 (𝟙 c) (𝟙 c) f.2 g.2)
    refine (h.of_eq ((core_mapBeside X.1.1.toPseudofunctor _ _ rfl _).trans ?_)
      ((core_mapExchange A.act _ ?_ _ _).trans ?_)).symm
    · exact congrArg (fun t => (X.1.1.map₂ t ▷ _ ≫ _ ◁ 𝟙 _) ≫ _)
        (congrArg Iso.inv (A.actBy_mapComp c f.2 g.2)).symm
    · exact core_mapId₂ X.1.1.toPseudofunctor _ _
    · exact congrArg (fun t => _ ≫ t) (congrArg Iso.inv (A.actBy_mapComp c _ _)).symm

variable {k A}

/-- The unit of the exchange at three objects. -/
def backUnit (F : LinearModuleEnd k A) (c : C) (m : M) :
    𝟙 (A.actObj c (F.1.obj m)) ≅ F.1.χApp c m ≫ backApp F c m :=
  Reduction.modAppIso (passEquivalence k A).unit ((F, c), m)

/-- The squares of the two exchanges are inverse to each other. -/
theorem isInverseSquare_backNat (θ : F ⟶ F') (f : c ⟶ c') (x : m ⟶ m') :
    IsInverseSquare (backUnit F c m) (backUnit F' c' m') (passActNat θ f x) (backNat θ f x) := by
  have h : SquareComm _ _ (backUnit F c m).hom (backUnit F' c' m').hom :=
    (passEquivalence k A).unit.hom.as.naturality ((θ ×ₘ f) ×ₘ x)
  rw [naturality_id_eq_idNat', naturality_comp_eq_pasteNat] at h
  exact h

theorem isEquivalence_backApp (F : LinearModuleEnd k A) (c : C) (m : M) :
    Bicategory.IsEquivalence (backApp F c m) :=
  ⟨F.1.χApp c m, ⟨(Reduction.modAppIso (passEquivalence k A).counit ((F, c), m)).symm⟩,
    ⟨(backUnit F c m).symm⟩⟩

variable (k A)

theorem isPseudonaturalEquivalence_actPass (c : C) : (actPass k A c).IsPseudonaturalEquivalence :=
  fun X => ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (Reduction.modAppIso (passEquivalence k A).counit ((X.1, c), X.2)).symm
    (backUnit X.1 c X.2).symm, rfl⟩

/-- The action of an object as a pseudofunctor that passes the endofunctors. -/
def actPassData (c : C) : ModuleTwoFunctorData (evalModule k A) (evalModule k A) where
  toPseudofunctor := A.actBy c
  χ := actPass k A c
  χ_isEquivalence := isPseudonaturalEquivalence_actPass k A c

end FurtherProofs.EmergentFermions

end
