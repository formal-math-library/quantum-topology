import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism
import Canon.Lemmas.FurtherNotions.GrayMonoidal.StrictHomomorphism

/-!
# Monoidal transformations with canonical cells

Between bicategories with strict tensor products, the axioms of a monoidal transformation hold when
all its cells and those of the two monoidal homomorphisms are canonical.  So a pseudofunctor that
preserves strict tensor products is isomorphic to every monoidal homomorphism with the same
underlying pseudofunctor and with canonical cells.

## Main definitions

* `CategoryTheory.Bicategory.StrictTensorHom.transformation`: the transformation.
-/

universe w v u w' v' u'

open CategoryTheory Bicategory
open CategoryTheory.Bicategory.TensorCompanions
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

namespace StrictTensor

variable {B : Type u} [Bicategory.{w, v} B] (S : StrictTensor B)

/-- The left unitor is canonical at marked 1-morphisms. -/
instance isCanonical_lNat {a b : B} (f : a ⟶ b) [mf : S.companions.toCompanions.Marked f] :
    S.companions.toCompanions.IsCanonical (S.monoidalCompanions.tensorUnit.lNat f).hom := by
  have h : ∀ φ : S.companions.Tight a b, S.companions.toCompanions.IsCanonical
      (S.monoidalCompanions.tensorUnit.lNat (S.companions.companion φ)).hom := by
    rintro ⟨rfl⟩
    have h₁ := @Companions.isCanonical_comp _ _ S.companions.toCompanions _ _ _ _ _ _ _ _ _ _
      (isCanonical_map₂ S.companions (𝟙 (𝟙 S.unit)) (𝟙 (𝟙 a)))
      (isCanonical_mapId S.companions S.unit a)
    exact @Companions.Natural.isCanonical_id _ _ _ _ _ _ _ (naturalOfEq S.unit_tensor) a
      (markedTensor S.companions (𝟙 S.unit) (𝟙 a)) (S.companions.toCompanions.markedId a) h₁
      (S.companions.toCompanions.isCanonical_id (𝟙 a))
  exact @Companions.Natural.isCanonical_of_iso _ _ _ _ _ _ _ (naturalOfEq S.unit_tensor) _ _ _ _
    mf.iso (markedTensor S.companions (𝟙 S.unit) f)
    (markedTensor S.companions (𝟙 S.unit) (S.companions.companion mf.tight)) mf
    (S.companions.toCompanions.markedCompanion mf.tight)
    (isCanonical_map₂ S.companions (𝟙 (𝟙 S.unit)) mf.iso.hom)
    (S.companions.toCompanions.isCanonical_inv mf.iso) (h _)

/-- The right unitor is canonical at marked 1-morphisms. -/
instance isCanonical_rNat {a b : B} (f : a ⟶ b) [mf : S.companions.toCompanions.Marked f] :
    S.companions.toCompanions.IsCanonical (S.monoidalCompanions.tensorUnit.rNat f).hom := by
  have h : ∀ φ : S.companions.Tight a b, S.companions.toCompanions.IsCanonical
      (S.monoidalCompanions.tensorUnit.rNat (S.companions.companion φ)).hom := by
    rintro ⟨rfl⟩
    have h₁ := @Companions.isCanonical_comp _ _ S.companions.toCompanions _ _ _ _ _ _ _ _ _ _
      (isCanonical_map₂ S.companions (𝟙 (𝟙 a)) (𝟙 (𝟙 S.unit)))
      (isCanonical_mapId S.companions a S.unit)
    exact @Companions.Natural.isCanonical_id _ _ _ _ _ _ _ (naturalOfEq S.tensor_unit) a
      (markedTensor S.companions (𝟙 a) (𝟙 S.unit)) (S.companions.toCompanions.markedId a) h₁
      (S.companions.toCompanions.isCanonical_id (𝟙 a))
  exact @Companions.Natural.isCanonical_of_iso _ _ _ _ _ _ _ (naturalOfEq S.tensor_unit) _ _ _ _
    mf.iso (markedTensor S.companions f (𝟙 S.unit))
    (markedTensor S.companions (S.companions.companion mf.tight) (𝟙 S.unit)) mf
    (S.companions.toCompanions.markedCompanion mf.tight)
    (isCanonical_map₂ S.companions mf.iso.hom (𝟙 (𝟙 S.unit)))
    (S.companions.toCompanions.isCanonical_inv mf.iso) (h _)

end StrictTensor

set_option allowUnsafeReducibility true in
attribute [local reducible] Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp
  PrelaxFunctorStruct.comp Prefunctor.comp

namespace StrictTensor

open TensorComparison

variable {B : Type u} [Bicategory.{w, v} B] {B' : Type u'} [Bicategory.{w', v'} B']
  {S : StrictTensor B} {S' : StrictTensor B'} {F₁ F₂ : B ⥤ᵖ B'}
  {χ₁ : (F₁.prod F₁).comp S'.monoidalCompanions.tensorAssociator.tensor ⟶
    S.monoidalCompanions.tensorAssociator.tensor.comp F₁}
  {χ₂ : (F₂.prod F₂).comp S'.monoidalCompanions.tensorAssociator.tensor ⟶
    S.monoidalCompanions.tensorAssociator.tensor.comp F₂}
  {ι₁ : S'.monoidalCompanions.unit ⟶ F₁.obj S.monoidalCompanions.unit}
  {ι₂ : S'.monoidalCompanions.unit ⟶ F₂.obj S.monoidalCompanions.unit}
  (θ : Pseudofunctor.StrongTrans F₁ F₂)
  [mF₁ : ∀ {a b : B} (f : a ⟶ b) [S.companions.toCompanions.Marked f],
    S'.companions.toCompanions.Marked (F₁.map f)]
  [mF₂ : ∀ {a b : B} (f : a ⟶ b) [S.companions.toCompanions.Marked f],
    S'.companions.toCompanions.Marked (F₂.map f)]
  [∀ a, S'.companions.toCompanions.Marked (θ.app a)]
  [∀ {a b : B} (f : a ⟶ b) [S.companions.toCompanions.Marked f],
    S'.companions.toCompanions.IsCanonical (θ.naturality f).hom]
  [∀ a b, S'.companions.toCompanions.Marked (χApp χ₁ a b)]
  [∀ a b, S'.companions.toCompanions.Marked (χApp χ₂ a b)]
  (q : ∀ a b, TensorModCell χ₁ χ₂ θ a b)
  [∀ a b, S'.companions.toCompanions.IsCanonical
    (f := S'.companions.tensor.map (θ.app a ×ₘ θ.app b) ≫ χApp χ₂ a b)
    (g := χApp χ₁ a b ≫ θ.app (S.companions.tensor.obj (a, b))) (q a b).hom]

set_option synthInstance.maxSize 20000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
/-- The axiom (MBTA1), when all cells are canonical. -/
theorem mbta1 (ω₁ : ∀ a b c, AssocCell χ₁ a b c) (ω₂ : ∀ a b c, AssocCell χ₂ a b c)
    [∀ a b c, S'.companions.toCompanions.IsCanonical
      (f := S'.companions.tensor.map (χApp χ₁ a b ×ₘ 𝟙 (F₁.obj c)) ≫
        χApp χ₁ (S.companions.tensor.obj (a, b)) c ≫
          F₁.map (S.monoidalCompanions.tensorAssociator.assocApp a b c))
      (g := S'.monoidalCompanions.tensorAssociator.assocApp (F₁.obj a) (F₁.obj b) (F₁.obj c) ≫
        S'.companions.tensor.map (𝟙 (F₁.obj a) ×ₘ χApp χ₁ b c) ≫
          χApp χ₁ a (S.companions.tensor.obj (b, c))) (ω₁ a b c).hom]
    [∀ a b c, S'.companions.toCompanions.IsCanonical
      (f := S'.companions.tensor.map (χApp χ₂ a b ×ₘ 𝟙 (F₂.obj c)) ≫
        χApp χ₂ (S.companions.tensor.obj (a, b)) c ≫
          F₂.map (S.monoidalCompanions.tensorAssociator.assocApp a b c))
      (g := S'.monoidalCompanions.tensorAssociator.assocApp (F₂.obj a) (F₂.obj b) (F₂.obj c) ≫
        S'.companions.tensor.map (𝟙 (F₂.obj a) ×ₘ χApp χ₂ b c) ≫
          χApp χ₂ a (S.companions.tensor.obj (b, c))) (ω₂ a b c).hom] :
    MBTA1 θ q ω₁ ω₂ := by
  intro a b c
  dsimp only [mbta1a, mbta1b, splitTensorMod, TensorAssociator.tensorNat, idNat,
    TensorAssociator.tensorIso3]
  exact Companions.IsCanonical.eq (K := S'.companions.toCompanions) _ _

variable [S'.companions.toCompanions.Marked ι₁] [S'.companions.toCompanions.Marked ι₂]
  (e : UnitModCell (U := S.monoidalCompanions.tensorUnit)
    (U' := S'.monoidalCompanions.tensorUnit) ι₁ ι₂ θ)
  [S'.companions.toCompanions.IsCanonical (f := ι₁ ≫ θ.app S.monoidalCompanions.unit) e.hom]

set_option synthInstance.maxSize 20000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
/-- The axiom (MBTA2), when all cells are canonical. -/
theorem mbta2 (γ₁ : ∀ a, LeftUnitCell (U := S.monoidalCompanions.tensorUnit)
      (U' := S'.monoidalCompanions.tensorUnit) χ₁ ι₁ a)
    (γ₂ : ∀ a, LeftUnitCell (U := S.monoidalCompanions.tensorUnit)
      (U' := S'.monoidalCompanions.tensorUnit) χ₂ ι₂ a)
    [∀ a, S'.companions.toCompanions.IsCanonical
      (f := S'.monoidalCompanions.tensorUnit.lApp (F₁.obj a))
      (g := S'.companions.tensor.map (ι₁ ×ₘ 𝟙 (F₁.obj a)) ≫
        χApp χ₁ S.monoidalCompanions.unit a ≫ F₁.map (S.monoidalCompanions.tensorUnit.lApp a))
      (γ₁ a).hom]
    [∀ a, S'.companions.toCompanions.IsCanonical
      (f := S'.monoidalCompanions.tensorUnit.lApp (F₂.obj a))
      (g := S'.companions.tensor.map (ι₂ ×ₘ 𝟙 (F₂.obj a)) ≫
        χApp χ₂ S.monoidalCompanions.unit a ≫ F₂.map (S.monoidalCompanions.tensorUnit.lApp a))
      (γ₂ a).hom] :
    MBTA2 θ q e γ₁ γ₂ := by
  intro a
  dsimp only [mbta2a, mbta2b, splitTensorMod, TensorAssociator.tensorNat, idNat]
  exact Companions.IsCanonical.eq (K := S'.companions.toCompanions) _ _

set_option synthInstance.maxSize 20000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
/-- The axiom (MBTA3), when all cells are canonical. -/
theorem mbta3 (δ₁ : ∀ a, RightUnitCell (U := S.monoidalCompanions.tensorUnit)
      (U' := S'.monoidalCompanions.tensorUnit) χ₁ ι₁ a)
    (δ₂ : ∀ a, RightUnitCell (U := S.monoidalCompanions.tensorUnit)
      (U' := S'.monoidalCompanions.tensorUnit) χ₂ ι₂ a)
    [∀ a, S'.companions.toCompanions.IsCanonical
      (f := S'.companions.tensor.map (𝟙 (F₁.obj a) ×ₘ ι₁) ≫
        χApp χ₁ a S.monoidalCompanions.unit ≫ F₁.map (S.monoidalCompanions.tensorUnit.rApp a))
      (g := S'.monoidalCompanions.tensorUnit.rApp (F₁.obj a)) (δ₁ a).hom]
    [∀ a, S'.companions.toCompanions.IsCanonical
      (f := S'.companions.tensor.map (𝟙 (F₂.obj a) ×ₘ ι₂) ≫
        χApp χ₂ a S.monoidalCompanions.unit ≫ F₂.map (S.monoidalCompanions.tensorUnit.rApp a))
      (g := S'.monoidalCompanions.tensorUnit.rApp (F₂.obj a)) (δ₂ a).hom] :
    MBTA3 θ q e δ₁ δ₂ := by
  intro a
  dsimp only [mbta3a, mbta3b, splitTensorMod, TensorAssociator.tensorNat, idNat]
  exact Companions.IsCanonical.eq (K := S'.companions.toCompanions) _ _

end StrictTensor

/-- The naturality square of an identity is canonical for two markings with the same value. -/
theorem isCanonical_square {B : Type u} [Bicategory.{w, v} B] (K : Companions.{0, 0} B) {a b : B}
    (x : a ⟶ b) (m₁ m₂ : K.Marked x) (h : @Companions.IsCanonical _ _ K _ _ x x m₁ m₂ (𝟙 x)) :
    @Companions.IsCanonical _ _ K _ _ (x ≫ 𝟙 b) (𝟙 a ≫ x)
      (@Companions.markedComp _ _ K _ _ _ _ _ m₁ (K.markedId b))
      (@Companions.markedComp _ _ K _ _ _ _ _ (K.markedId a) m₂)
      ((ρ_ x).hom ≫ 𝟙 x ≫ (λ_ x).inv) :=
  @Companions.isCanonical_comp _ _ K _ _ _ _ _
    (@Companions.markedComp _ _ K _ _ _ _ _ m₁ (K.markedId b)) m₁
    (@Companions.markedComp _ _ K _ _ _ _ _ (K.markedId a) m₂) _ _
    (@Companions.isCanonical_rightUnitor _ _ K _ _ x m₁)
    (@Companions.isCanonical_comp _ _ K _ _ _ _ _ m₁ m₂
      (@Companions.markedComp _ _ K _ _ _ _ _ (K.markedId a) m₂) _ _ h
      (@Companions.isCanonical_inv _ _ K _ _ _ _
        (@Companions.markedComp _ _ K _ _ _ _ _ (K.markedId a) m₂) m₂ (λ_ x)
        (@Companions.isCanonical_leftUnitor _ _ K _ _ x m₂)))

/-- The transformation between equal pseudofunctors is canonical at marked 1-morphisms. -/
theorem isCanonical_naturalOfEq {B : Type u} [Bicategory.{w, v} B] {B' : Type u'}
    [Bicategory.{w', v'} B'] {F G : B ⥤ᵖ B'} (h : F = G) {a b : B} (f : a ⟶ b)
    [m : (equalityCompanionSystem B).Marked f] [mG : (equalityCompanionSystem B').Marked (G.map f)]
    (hG : @Companions.IsCanonical _ _ (equalityCompanionSystem B') _ _ _ _ (markedImage G f) mG
      (𝟙 (G.map f))) :
    @Companions.IsCanonical _ _ (equalityCompanionSystem B') _ _ _ _
      (@Companions.markedComp _ _ (equalityCompanionSystem B') _ _ _ _ _ (markedImage F f)
        (Companions.markedCompanion _ ((naturalOfEq h).app b)))
      (@Companions.markedComp _ _ (equalityCompanionSystem B') _ _ _ _ _
        (Companions.markedCompanion _ ((naturalOfEq h).app a)) mG)
      ((naturalOfEq h).toStrongTrans.naturality f).hom := by
  subst h
  exact isCanonical_square _ _ _ _ hG

namespace StrictTensorHom

open TensorComparison

variable {B : Type u} [Bicategory.{w, v} B] {B' : Type u'} [Bicategory.{w', v'} B']
  {S : StrictTensor B} {S' : StrictTensor B'} (H : StrictTensorHom S S')
  (K : MonoidalHomomorphismData S.monoidalCompanions.tensorUnit S'.monoidalCompanions.tensorUnit)
  (h : H.toPseudofunctor = K.toPseudofunctor)
  [mK : ∀ {a b : B} (f : a ⟶ b) [S.companions.toCompanions.Marked f],
    S'.companions.toCompanions.Marked (K.map f)]
  (hK : ∀ {a b : B} (f : a ⟶ b) [m : S.companions.toCompanions.Marked f],
    @Companions.IsCanonical _ _ S'.companions.toCompanions _ _ (K.map f) (K.map f)
      (markedImage K.toPseudofunctor f (m := m)) (mK f) (𝟙 (K.map f)))

/-- The transformation to an equal pseudofunctor. -/
abbrev trans : Pseudofunctor.StrongTrans H.toPseudofunctor K.toPseudofunctor :=
  (naturalOfEq h).toStrongTrans

/-- A component of the transformation is marked. -/
@[reducible]
def markedTrans (a : B) : S'.companions.toCompanions.Marked ((H.trans K h).app a) :=
  ⟨(naturalOfEq h).app a, Iso.refl _⟩

attribute [local instance] markedTrans

include hK in
/-- The transformation is canonical at marked 1-morphisms. -/
theorem isCanonical_trans {a b : B} (f : a ⟶ b) [m : S.companions.toCompanions.Marked f] :
    S'.companions.toCompanions.IsCanonical ((H.trans K h).naturality f).hom :=
  isCanonical_naturalOfEq h f (m := m) (mG := mK f) (hK f)

variable [mχ : ∀ a b, S'.companions.toCompanions.Marked (K.χApp a b)]
  [mι : S'.companions.toCompanions.Marked K.ι.hom]

/-- The comparison of tensor products. -/
def transTensor (a b : B) : TensorModCell (S := S.monoidalCompanions.tensorAssociator)
    (S' := S'.monoidalCompanions.tensorAssociator) H.χ.hom K.χ.hom (H.trans K h) a b :=
  S'.companions.toCompanions.comparison
    (S'.companions.tensor.map ((H.trans K h).app a ×ₘ (H.trans K h).app b) ≫ K.χApp a b)
    (H.χApp a b ≫ (H.trans K h).app (S.companions.tensor.obj (a, b))) rfl

/-- The comparison of units. -/
def transUnit : UnitModCell (U := S.monoidalCompanions.tensorUnit)
    (U' := S'.monoidalCompanions.tensorUnit) H.ι.hom K.ι.hom (H.trans K h) :=
  S'.companions.toCompanions.comparison (H.ι.hom ≫ (H.trans K h).app S.monoidalCompanions.unit)
    K.ι.hom rfl

/-- The comparison of tensor products is canonical. -/
instance isCanonical_transTensor (a b : B) : S'.companions.toCompanions.IsCanonical
    (f := S'.companions.tensor.map ((H.trans K h).app a ×ₘ (H.trans K h).app b) ≫
      K.χApp a b)
    (g := H.χApp a b ≫ (H.trans K h).app (S.companions.tensor.obj (a, b)))
    (H.transTensor K h a b).hom :=
  S'.companions.toCompanions.isCanonical_comparison _ _ _

/-- The comparison of units is canonical. -/
instance isCanonical_transUnit : S'.companions.toCompanions.IsCanonical
    (f := H.ι.hom ≫ (H.trans K h).app S.monoidalCompanions.unit) (H.transUnit K h).hom :=
  S'.companions.toCompanions.isCanonical_comparison _ _ _

variable (hχ : ∀ {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b'),
    S'.companions.toCompanions.IsSquare (x := K.χApp a b) (x' := K.χApp a' b')
      (K.χNat f g) ⟨⟩)
  [hω : ∀ a b c, S'.companions.toCompanions.IsCanonical
    (f := S'.companions.tensor.map (K.χApp a b ×ₘ 𝟙 (K.obj c)) ≫
      K.χApp (S.companions.tensor.obj (a, b)) c ≫
        K.map (S.monoidalCompanions.tensorAssociator.assocApp a b c))
    (g := S'.monoidalCompanions.tensorAssociator.assocApp (K.obj a) (K.obj b) (K.obj c) ≫
      S'.companions.tensor.map (𝟙 (K.obj a) ×ₘ K.χApp b c) ≫
        K.χApp a (S.companions.tensor.obj (b, c))) (K.ω a b c).hom]
  [hγ : ∀ a, S'.companions.toCompanions.IsCanonical
    (f := S'.monoidalCompanions.tensorUnit.lApp (K.obj a))
    (g := S'.companions.tensor.map (K.ι.hom ×ₘ 𝟙 (K.obj a)) ≫
      K.χApp S.monoidalCompanions.unit a ≫ K.map (S.monoidalCompanions.tensorUnit.lApp a))
    (K.γ a).hom]
  [hδ : ∀ a, S'.companions.toCompanions.IsCanonical
    (f := S'.companions.tensor.map (𝟙 (K.obj a) ×ₘ K.ι.hom) ≫
      K.χApp a S.monoidalCompanions.unit ≫ K.map (S.monoidalCompanions.tensorUnit.rApp a))
    (g := S'.monoidalCompanions.tensorUnit.rApp (K.obj a)) (K.δ a).hom]

/-- The transformation to a monoidal homomorphism with the same pseudofunctor and with canonical
cells. -/
def transformation
    (h₁ : HTA1 K.χ.hom K.ω S.monoidalCompanions.pentagonator S'.monoidalCompanions.pentagonator)
    (h₂ : HTA2 K.χ.hom K.ι.hom K.ω K.γ K.δ S.monoidalCompanions.twoUnitors
      S'.monoidalCompanions.twoUnitors) :
    MonoidalTransformation H.monoidalHomomorphism
      (.ofData (MB := S.monoidalBicategory) (MB' := S'.monoidalBicategory) K h₁ h₂) :=
  haveI := @isCanonical_trans _ _ _ _ _ _ H K h mK hK
  { toStrongTrans := H.trans K h
    tensorMod := H.transTensor K h
    tensorMod_naturality := by
      intro a b a' b' f g
      have hs := (isSquare_tensor S'.companions
        (S'.companions.toCompanions.isSquare_cell ((naturalOfEq h).isOver f))
        (S'.companions.toCompanions.isSquare_cell ((naturalOfEq h).isOver g))).paste (hχ f g)
      have ht := (H.isSquare_χNat f g).paste (S'.companions.toCompanions.isSquare_cell
        ((naturalOfEq h).isOver (S.companions.tensor.map (f ×ₘ g))))
      exact hs.modification ht _ _ (hμ := H.isCanonical_transTensor K h a b)
        (hμ' := H.isCanonical_transTensor K h a' b')
    unitMod := H.transUnit K h
    mbta1 := StrictTensor.mbta1 (mF₁ := fun f _ => H.markedMap f)
      (mF₂ := fun f _ => mK f) (H.trans K h) (H.transTensor K h) H.ω K.ω
    mbta2 := StrictTensor.mbta2 (mF₁ := fun f _ => H.markedMap f)
      (mF₂ := fun f _ => mK f) (H.trans K h) (H.transTensor K h) (H.transUnit K h) H.γ K.γ
    mbta3 := StrictTensor.mbta3 (mF₁ := fun f _ => H.markedMap f)
      (mF₂ := fun f _ => mK f) (H.trans K h) (H.transTensor K h) (H.transUnit K h) H.δ K.δ }

end StrictTensorHom

end CategoryTheory.Bicategory
