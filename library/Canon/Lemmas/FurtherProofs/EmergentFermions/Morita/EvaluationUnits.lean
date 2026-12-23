/-
Associativity and unit of the action of endofunctors by evaluation.
-/
import Canon.HigherFusion.FusionTwo.ModuleTwoCategory
import Canon.Lemmas.Bicategory.PointwiseEquivalence
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.EvaluationAction
import Canon.Lemmas.StatementNotions.ConstantTransformation

/-!
# Associativity and unit of the evaluation action

Evaluating a tensor product of endofunctors is evaluating in succession, and evaluating the identity
changes nothing. Both comparisons are pseudonatural, with identity components.

* `FurtherProofs.EmergentFermions.evalAssocHom`, `FurtherProofs.EmergentFermions.evalUnitHom`:
  the comparisons.
* `FurtherProofs.EmergentFermions.evalData`: the action with its associativity and unit.
* `FurtherProofs.EmergentFermions.evalPentagon`, `FurtherProofs.EmergentFermions.evalLambda`,
  `FurtherProofs.EmergentFermions.evalMu`: its cells, comparisons of composites of identities.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion StatementNotions
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Merge

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {E : Type u₃} [Bicategory.{w₃, v₃} E]

/-- The comparison of the image of `x`, that of `t` and `z` with the image of `x ≫ t` and `z`, as a
square between identities. -/
def mergeHom (F : D ⥤ᵖ E) {b₀ b₁ b₂ : D} (x : b₀ ⟶ b₁) (t : b₁ ⟶ b₂) {d : E} (z : F.obj b₂ ⟶ d) :
    (F.map x ≫ F.map t ≫ z) ≫ 𝟙 d ⟶ 𝟙 (F.obj b₀) ≫ F.map (x ≫ t) ≫ z :=
  (ρ_ _).hom ≫ ((α_ _ _ _).inv ≫ (F.mapComp x t).inv ▷ z) ≫ (λ_ _).inv

/-- The comparison is natural. -/
theorem mergeHom_natural (F : D ⥤ᵖ E) {b₀ b₁ b₂ : D} {x x' : b₀ ⟶ b₁} (γ : x ⟶ x')
    {t t' : b₁ ⟶ b₂} (δ : t ⟶ t') {d : E} {z z' : F.obj b₂ ⟶ d} (θ : z ⟶ z') :
    (F.map₂ γ ▷ (F.map t ≫ z) ≫ F.map x' ◁ (F.map₂ δ ▷ z ≫ F.map t' ◁ θ)) ▷ 𝟙 d ≫
        mergeHom F x' t' z' =
      mergeHom F x t z ≫
        𝟙 (F.obj b₀) ◁ (F.map₂ (γ ▷ t ≫ x' ◁ δ) ▷ z ≫ F.map (x' ≫ t') ◁ θ) := by
  have h : (F.mapComp x' t').inv ▷ z ≫ F.map (x' ≫ t') ◁ θ =
      (F.map x' ≫ F.map t') ◁ θ ≫ (F.mapComp x' t').inv ▷ z' := (whisker_exchange _ _).symm
  simp [mergeHom, h]

/-- The comparison at identities. -/
theorem mergeHom_id (F : D ⥤ᵖ E) {b : D} {x : b ⟶ b} (i : x ⟶ 𝟙 b) :
    mergeHom F x (𝟙 b) (𝟙 (F.obj b)) ≫
        𝟙 (F.obj b) ◁ ((F.map₂ ((ρ_ x).hom ≫ i) ▷ 𝟙 _ ≫ F.map (𝟙 b) ◁ 𝟙 (𝟙 _)) ≫
          (ρ_ _).hom ≫ (F.mapId b).hom) =
      ((F.map₂ (𝟙 x) ▷ (F.map (𝟙 b) ≫ 𝟙 _) ≫ F.map x ◁ ((ρ_ _).hom ≫ (F.mapId b).hom)) ≫
        (ρ_ _).hom ≫ F.map₂ i ≫ (F.mapId b).hom) ▷ 𝟙 _ ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  rw [mergeHom, F.map₂_comp, F.map₂_right_unitor, F.map₂_id]
  calc _ = 𝟙 _ ⊗≫ ((F.mapComp x (𝟙 b)).inv ≫ (F.mapComp x (𝟙 b)).hom) ⊗≫
        F.map x ◁ (F.mapId b).hom ⊗≫ F.map₂ i ⊗≫ (F.mapId b).hom ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The object of the terminal bicategory. -/
abbrev terminalPt : LocallyDiscrete (Discrete PUnit.{1}) := ⟨⟨⟨⟩⟩⟩

/-- The comparison of the values at a composite with the composite of the values. -/
def valueComp {G G' G'' : B ⥤ᵖ D} (τ : G ⟶ G') (τ' : G' ⟶ G'') {b b' b'' : B} (x : b ⟶ b')
    (x' : b' ⟶ b'') : G.map (x ≫ x') ≫ τ.app b'' ≫ τ'.app b'' ⟶
      (G.map x ≫ τ.app b') ≫ G'.map x' ≫ τ'.app b'' :=
  (hcompComp (constantTrans x) (constantTrans x') τ τ').hom.as.app terminalPt

/-- The comparison at composites. -/
theorem mergeHom_comp {F F' F'' : D ⥤ᵖ E} {G G' G'' : B ⥤ᵖ D} (υ : F ⟶ F') (υ' : F' ⟶ F'')
    (τ : G ⟶ G') (τ' : G' ⟶ G'') {b b' b'' : B} (x : b ⟶ b') (x' : b' ⟶ b'') :
    mergeHom F (G.map (x ≫ x')) (τ.app b'' ≫ τ'.app b'') (υ.app _ ≫ υ'.app _) ≫
      𝟙 _ ◁ ((F.map₂ (valueComp τ τ' x x') ▷ (υ.app _ ≫ υ'.app _) ≫ F.map _ ◁ 𝟙 _) ≫
        valueComp υ υ' (G.map x ≫ τ.app b') (G'.map x' ≫ τ'.app b'')) =
    ((F.map₂ (G.map₂ (𝟙 (x ≫ x'))) ▷ _ ≫
        F.map (G.map (x ≫ x')) ◁ (hcompComp τ τ' υ υ').hom.as.app b'') ≫
      valueComp (hcompHom τ υ) (hcompHom τ' υ') x x') ▷ 𝟙 _ ≫ (α_ _ _ _).hom ≫
        _ ◁ mergeHom F' (G'.map x') (τ'.app b'') (υ'.app _) ≫ (α_ _ _ _).inv ≫
          mergeHom F (G.map x) (τ.app b') (υ.app _) ▷ _ ≫ (α_ _ _ _).hom := by
  have e {G G' : B ⥤ᵖ D} {F F' : D ⥤ᵖ E} (τ : G ⟶ G') (υ : F ⟶ F') {b b' : B}
      (σ : Pseudofunctor.constPt b ⟶ Pseudofunctor.constPt b') :
      (OppEnd.oppSquare (assocTransNatApp σ τ υ terminalPt)).hom =
        mergeHom F (G.map (σ.app terminalPt)) (τ.app b') (υ.app _) := OppEnd.oppSquare_unitors _ _
  have h := OppEnd.oppSquare_comp
    (assocTransNatApp (constantTrans x) τ υ terminalPt)
    (assocTransNatApp (constantTrans x') τ' υ' terminalPt)
    (assocTransNatApp (constantTrans x ≫ constantTrans x') (τ ≫ τ') (υ ≫ υ') terminalPt) _ _
    (congrArg (fun Γ => Γ.as.app terminalPt)
      (assocTransNat_comp (constantTrans x) (constantTrans x') τ τ' υ υ'))
  rw [e, e, e] at h
  exact h

end Merge

open HigherFusion.LinearModuleEnd (cellApp)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The values of the action at a tensor product and in succession. -/
def evalAssocIso {F G F' G' : LinearModuleEnd k A} {m m' : M} (f : F ⟶ F') (g : G ⟶ G')
    (x : m ⟶ m') :
    F.1.map (G.1.map x) ≫ F.1.map (g.hom.trans.app m') ≫ f.hom.trans.app (G'.1.obj m') ≅
      F.1.map (G.1.map x ≫ g.hom.trans.app m') ≫ f.hom.trans.app (G'.1.obj m') :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (F.1.mapComp _ _).symm _

/-- The composition constraint of the action is the comparison of values at composites. -/
theorem evalComp_hom {X Y Z : LinearModuleEnd k A × M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (evalComp k A f g).hom = valueComp f.1.hom.trans g.1.hom.trans f.2 g.2 :=
  (hcompComp_hom_app (constantTrans f.2) (constantTrans g.2) f.1.hom.trans g.1.hom.trans
    terminalPt).symm

section Associativity

/-- Evaluating a tensor product. -/
abbrev evalSource : (LinearModuleEnd k A × LinearModuleEnd k A) × M ⥤ᵖ M :=
  ((OppEnd.monoidal k A).tensor.prod (Pseudofunctor.id M)).comp (evalAct k A)

/-- Evaluating in succession. -/
abbrev evalTarget : (LinearModuleEnd k A × LinearModuleEnd k A) × M ⥤ᵖ M :=
  (Prod.reassoc (LinearModuleEnd k A) (LinearModuleEnd k A) M).toPseudofunctor.comp
    (((Pseudofunctor.id (LinearModuleEnd k A)).prod (evalAct k A)).comp (evalAct k A))

variable {X Y Z : (LinearModuleEnd k A × LinearModuleEnd k A) × M}

/-- The composition constraint of evaluating a tensor product. -/
theorem evalSource_mapComp_hom (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((evalSource k A).mapComp f g).hom =
      (X.1.1.1.map₂ (X.1.2.1.map₂ (𝟙 (f.2 ≫ g.2))) ▷ _ ≫
        X.1.1.1.map (X.1.2.1.map (f.2 ≫ g.2)) ◁
          (hcompComp f.1.2.hom.trans g.1.2.hom.trans f.1.1.hom.trans g.1.1.hom.trans).hom.as.app
            Z.2) ≫
      valueComp (hcompHom f.1.2.hom.trans f.1.1.hom.trans)
        (hcompHom g.1.2.hom.trans g.1.1.hom.trans) f.2 g.2 := by
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (evalComp_hom k A ((OppEnd.tensor k A).map f.1 ×ₘ f.2)
    ((OppEnd.tensor k A).map g.1 ×ₘ g.2)))
  rfl

/-- The composition constraint of evaluating in succession. -/
theorem evalTarget_mapComp_hom (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((evalTarget k A).mapComp f g).hom =
      (X.1.1.1.map₂ (valueComp f.1.2.hom.trans g.1.2.hom.trans f.2 g.2) ▷
          (f.1.1.hom.trans.app (Z.1.2.1.obj Z.2) ≫ g.1.1.hom.trans.app (Z.1.2.1.obj Z.2)) ≫
        X.1.1.1.map ((evalAct k A).map (f.1.2 ×ₘ f.2) ≫ (evalAct k A).map (g.1.2 ×ₘ g.2)) ◁
          𝟙 _) ≫
      valueComp f.1.1.hom.trans g.1.1.hom.trans ((evalAct k A).map (f.1.2 ×ₘ f.2))
        ((evalAct k A).map (g.1.2 ×ₘ g.2)) := by
  let R := ((Pseudofunctor.id (LinearModuleEnd k A)).prod (evalAct k A)).comp (evalAct k A)
  let u : ((X.1.1, (X.1.2, X.2)) : LinearModuleEnd k A × LinearModuleEnd k A × M) ⟶
    (Y.1.1, (Y.1.2, Y.2)) := f.1.1 ×ₘ (f.1.2 ×ₘ f.2)
  let v : ((Y.1.1, (Y.1.2, Y.2)) : LinearModuleEnd k A × LinearModuleEnd k A × M) ⟶
    (Z.1.1, (Z.1.2, Z.2)) := g.1.1 ×ₘ (g.1.2 ×ₘ g.2)
  have h : ((evalTarget k A).mapComp f g).hom = R.map₂ (𝟙 (u ≫ v)) ≫ (R.mapComp u v).hom := rfl
  rw [h, R.map₂_id, ← evalComp_hom k A (f.1.2 ×ₘ f.2) (g.1.2 ×ₘ g.2),
    ← evalComp_hom k A (f.1.1 ×ₘ (evalAct k A).map (f.1.2 ×ₘ f.2))
      (g.1.1 ×ₘ (evalAct k A).map (g.1.2 ×ₘ g.2))]
  exact Category.id_comp _

/-- The naturality of the associativity transformation. -/
def evalAssocNat (f : X ⟶ Y) :
    (evalSource k A).map f ≫ 𝟙 (Y.1.1.1.obj (Y.1.2.1.obj Y.2)) ≅
      𝟙 (X.1.1.1.obj (X.1.2.1.obj X.2)) ≫ (evalTarget k A).map f :=
  ρ_ _ ≪≫ evalAssocIso k A f.1.1 f.1.2 f.2 ≪≫ (λ_ _).symm

/-- The naturality at 2-morphisms. -/
theorem evalAssocNat_natural {f g : X ⟶ Y} (η : f ⟶ g) :
    (evalSource k A).map₂ η ▷ 𝟙 (Y.1.1.1.obj (Y.1.2.1.obj Y.2)) ≫ (evalAssocNat k A g).hom =
      (evalAssocNat k A f).hom ≫ 𝟙 (X.1.1.1.obj (X.1.2.1.obj X.2)) ◁ (evalTarget k A).map₂ η :=
  mergeHom_natural X.1.1.1.toPseudofunctor (X.1.2.1.map₂ η.2) (cellApp k A η.1.2 Y.2)
    (cellApp k A η.1.1 (Y.1.2.1.obj Y.2))

/-- The naturality at identities. -/
theorem evalAssocNat_id (X : (LinearModuleEnd k A × LinearModuleEnd k A) × M) :
    (evalAssocNat k A (𝟙 X)).hom ≫
        𝟙 (X.1.1.1.obj (X.1.2.1.obj X.2)) ◁ ((evalTarget k A).mapId X).hom =
      ((evalSource k A).mapId X).hom ▷ 𝟙 (X.1.1.1.obj (X.1.2.1.obj X.2)) ≫ (λ_ _).hom ≫
        (ρ_ _).inv := by
  let Y : LinearModuleEnd k A × LinearModuleEnd k A × M := (X.1.1, (X.1.2, X.2))
  let R := ((Pseudofunctor.id (LinearModuleEnd k A)).prod (evalAct k A)).comp (evalAct k A)
  have h : ((evalTarget k A).mapId X).hom = R.map₂ (𝟙 (𝟙 Y)) ≫ (R.mapId Y).hom := rfl
  have h' : ((evalSource k A).mapId X).hom =
    (X.1.1.1.map₂ (X.1.2.1.map₂ (𝟙 (𝟙 X.2))) ▷ _ ≫ X.1.1.1.map (X.1.2.1.map (𝟙 X.2)) ◁
      cellApp k A ((OppEnd.tensorAssociator k A).tensorIdIso X.1.1 X.1.2).hom X.2) ≫
    (ρ_ _).hom ≫ X.1.1.1.map₂ (X.1.2.1.mapId X.2).hom ≫ (X.1.1.1.mapId _).hom := rfl
  rw [h, h', R.map₂_id, Category.id_comp, OppEnd.cellApp_tensorIdIso, X.1.2.1.map₂_id]
  exact mergeHom_id X.1.1.1.toPseudofunctor (X.1.2.1.mapId X.2).hom

/-- The naturality at composites. -/
theorem evalAssocNat_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (evalAssocNat k A (f ≫ g)).hom ≫
        𝟙 (X.1.1.1.obj (X.1.2.1.obj X.2)) ◁ ((evalTarget k A).mapComp f g).hom =
      ((evalSource k A).mapComp f g).hom ▷ 𝟙 (Z.1.1.1.obj (Z.1.2.1.obj Z.2)) ≫ (α_ _ _ _).hom ≫
        _ ◁ (evalAssocNat k A g).hom ≫ (α_ _ _ _).inv ≫ (evalAssocNat k A f).hom ▷ _ ≫
          (α_ _ _ _).hom := by
  rw [evalTarget_mapComp_hom, evalSource_mapComp_hom]
  exact mergeHom_comp f.1.1.hom.trans g.1.1.hom.trans f.1.2.hom.trans g.1.2.hom.trans f.2 g.2

end Associativity

/-- The associativity transformation of the evaluation action, with identity components. -/
def evalAssocHom : ((OppEnd.monoidal k A).tensor.prod (Pseudofunctor.id M)).comp (evalAct k A) ⟶
    (Prod.reassoc (LinearModuleEnd k A) (LinearModuleEnd k A) M).toPseudofunctor.comp
      (((Pseudofunctor.id (LinearModuleEnd k A)).prod (evalAct k A)).comp (evalAct k A)) where
  app X := 𝟙 (X.1.1.1.obj (X.1.2.1.obj X.2))
  naturality f := evalAssocNat k A f
  naturality_naturality η := evalAssocNat_natural k A η
  naturality_id X := evalAssocNat_id k A X
  naturality_comp f g := evalAssocNat_comp k A f g

/-- The unit transformation of the evaluation action, with identity components. -/
def evalUnitHom : (Prod.sectR (OppEnd.monoidal k A).tensorUnit.unit M).toPseudofunctor.comp
    (evalAct k A) ⟶ Pseudofunctor.id M where
  app m := 𝟙 m
  naturality {m m'} x := ρ_ _ ≪≫ ρ_ x ≪≫ (λ_ x).symm
  naturality_naturality {a b f g} η := by
    change (η ▷ 𝟙 b ≫ g ◁ 𝟙 (𝟙 b)) ▷ 𝟙 b ≫ (ρ_ (g ≫ 𝟙 b)).hom ≫ (ρ_ g).hom ≫ (λ_ g).inv =
      ((ρ_ (f ≫ 𝟙 b)).hom ≫ (ρ_ f).hom ≫ (λ_ f).inv) ≫ 𝟙 a ◁ η
    simp
  naturality_id a := by
    change ((ρ_ (𝟙 a ≫ 𝟙 a)).hom ≫ (ρ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).inv) ≫ 𝟙 a ◁ 𝟙 (𝟙 a) =
      ((𝟙 (𝟙 a) ▷ 𝟙 a ≫ 𝟙 a ◁ 𝟙 (𝟙 a)) ≫ (ρ_ (𝟙 a)).hom ≫ 𝟙 (𝟙 a)) ▷ 𝟙 a ≫
        (λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv
    bicategory
  naturality_comp {a b c} f g := by
    change ((ρ_ ((f ≫ g) ≫ 𝟙 c)).hom ≫ (ρ_ (f ≫ g)).hom ≫ (λ_ (f ≫ g)).inv) ≫
        𝟙 a ◁ 𝟙 (f ≫ g) =
      ((𝟙 (f ≫ g) ▷ 𝟙 c ≫ (f ≫ g) ◁ (ρ_ (𝟙 c)).inv) ≫ 𝟙 (f ≫ g) ▷ (𝟙 c ≫ 𝟙 c) ≫ (α_ _ _ _).hom ≫
        f ◁ ((α_ _ _ _).inv ≫ ((ρ_ g).hom ≫ (λ_ g).inv) ▷ 𝟙 c ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv) ▷ 𝟙 c ≫ (α_ _ _ _).hom ≫
        (f ≫ 𝟙 b) ◁ ((ρ_ (g ≫ 𝟙 c)).hom ≫ (ρ_ g).hom ≫ (λ_ g).inv) ≫ (α_ _ _ _).inv ≫
          ((ρ_ (f ≫ 𝟙 b)).hom ≫ (ρ_ f).hom ≫ (λ_ f).inv) ▷ g ≫ (α_ _ _ _).hom
    bicategory

/-- The associativity transformation is an equivalence. -/
theorem isEquivalence_evalAssocHom : Bicategory.IsEquivalence (evalAssocHom k A) :=
  Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun _ => ⟨𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩

/-- The unit transformation is an equivalence. -/
theorem isEquivalence_evalUnitHom : Bicategory.IsEquivalence (evalUnitHom k A) :=
  Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun _ => ⟨𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩

/-- The evaluation action with its associativity and unit. -/
def evalData : ActionData (OppEnd.monoidal k A) M where
  act := evalAct k A
  assoc := Bicategory.Equivalence.mkOfAdjointifyCounit
    (isEquivalence_evalAssocHom k A).choose_spec.1.some
    (isEquivalence_evalAssocHom k A).choose_spec.2.some
  unit := Bicategory.Equivalence.mkOfAdjointifyCounit
    (isEquivalence_evalUnitHom k A).choose_spec.1.some
    (isEquivalence_evalUnitHom k A).choose_spec.2.some

/-- The image of an identity, followed by an identity, is an identity. -/
abbrev evalTriv (F : LinearModuleEnd k A) (m : M) :
    F.1.map (𝟙 m) ≫ 𝟙 (F.1.obj m) ≅ 𝟙 (F.1.obj m) :=
  trivComp (trivMap F.1.toPseudofunctor (Iso.refl (𝟙 m))) (Iso.refl (𝟙 (F.1.obj m)))

/-- The pentagonator of the evaluation action compares identities. -/
def evalPentagon (E F G : LinearModuleEnd k A) (m : M) : (evalData k A).PentagonCell E F G m :=
  trivComp (evalTriv k A ((OppEnd.monoidal k A).tensorObj
        ((OppEnd.monoidal k A).tensorObj E F) G) m)
      (trivComp (Iso.refl (𝟙 (E.1.obj (F.1.obj (G.1.obj m)))))
        (evalTriv k A E (F.1.obj (G.1.obj m)))) ≪≫
    (trivComp (Iso.refl (𝟙 (E.1.obj (F.1.obj (G.1.obj m)))))
      (Iso.refl (𝟙 (E.1.obj (F.1.obj (G.1.obj m)))))).symm

/-- The left triangle of the evaluation action compares identities. -/
def evalLambda (F : LinearModuleEnd k A) (m : M) : (evalData k A).LambdaCell F m :=
  evalTriv k A ((OppEnd.monoidal k A).tensorObj (OppEnd.monoidal k A).tensorUnit.unit F) m ≪≫
    (trivComp (Iso.refl (𝟙 (F.1.obj m))) (Iso.refl (𝟙 (F.1.obj m)))).symm

/-- The middle triangle of the evaluation action compares identities. -/
def evalMu (F : LinearModuleEnd k A) (m : M) : (evalData k A).MuCell F m :=
  evalTriv k A ((OppEnd.monoidal k A).tensorObj F (OppEnd.monoidal k A).tensorUnit.unit) m ≪≫
    (trivComp (Iso.refl (𝟙 (F.1.obj m))) (evalTriv k A F m)).symm

end FurtherProofs.EmergentFermions

end
