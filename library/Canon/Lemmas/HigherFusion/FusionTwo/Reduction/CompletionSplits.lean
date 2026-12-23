/-
A separable monad as the object that splits its included monad.
-/
import Canon.CategoryTheory.Bicategory.IdempotentCompletion.Inclusion
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.MonadSplits

/-!
# A separable monad splits its included monad

In the idempotent completion a separable monad `P`, acting on itself from either side, gives an
adjunction between the identity monad of its object and `P`, with a section of the counit, whose
monad is the included `P` (`HigherFusion.splitsThrough_inclusion`).
-/

universe w v u

open CategoryTheory Bicategory MonadBimod IdempotentCompletion
open CategoryTheory.Bicategory.SeparableMonad

namespace HigherFusion

section Triangles

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {l : a ⟶ b} {r : b ⟶ a}

/-- An adjunction from the two triangles followed by unitors. -/
def adjunctionOfTriangles (η : 𝟙 a ⟶ l ≫ r) (ε : r ≫ l ⟶ 𝟙 b)
    (hl : η ▷ l ≫ (α_ l r l).hom ≫ l ◁ ε ≫ (ρ_ l).hom = (λ_ l).hom)
    (hr : r ◁ η ≫ (α_ r l r).inv ≫ ε ▷ r ≫ (λ_ r).hom = (ρ_ r).hom) :
    Bicategory.Adjunction l r where
  unit := η
  counit := ε
  left_triangle := by
    rw [← hl]
    simp only [leftZigzag, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    bicategory
  right_triangle := by
    rw [← hr]
    simp only [rightZigzag, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    bicategory

/-- An adjunction splits a multiplication when it does so after moving to the composite. -/
theorem splitsThrough_of_inv (adj : Bicategory.Adjunction l r) (s : 𝟙 b ⟶ r ≫ l)
    (hs : s ≫ adj.counit = 𝟙 (𝟙 b)) {t : a ⟶ a} {m : t ≫ t ⟶ t} (ψ : l ≫ r ≅ t)
    (h : ψ.inv ▷ t ≫ (l ≫ r) ◁ ψ.inv ≫ (α_ l r (l ≫ r)).hom ≫ l ◁ (α_ r l r).inv ≫
      l ◁ adj.counit ▷ r ≫ l ◁ (λ_ r).hom = m ≫ ψ.inv) :
    SplitsThrough t m b := by
  refine ⟨l, r, adj, ⟨s, hs⟩, ψ, ?_⟩
  calc _ = ψ.hom ▷ (l ≫ r) ≫ t ◁ ψ.hom ≫ (ψ.inv ▷ t ≫ (l ≫ r) ◁ ψ.inv ≫
        (α_ l r (l ≫ r)).hom ≫ l ◁ (α_ r l r).inv ≫ l ◁ adj.counit ▷ r ≫ l ◁ (λ_ r).hom) ≫
          ψ.hom := by
        rw [adjunctionMul]
        simp only [Category.assoc]
        rw [whisker_exchange_assoc ψ.inv, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
          id_whiskerRight, Category.id_comp,
          ← Bicategory.whiskerLeft_comp_assoc (l ≫ r) ψ.hom, Iso.hom_inv_id,
          Bicategory.whiskerLeft_id, Category.id_comp]
    _ = _ := by rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Triangles

variable {X : Type u} [Bicategory.{w, v} X] (P : SeparableMonad X)

/-- A separable monad as a bimodule from the identity monad of its object. -/
@[reducible]
def monadFromTrivial : MonadBimod (trivial P.obj).p P.p where
  X := P.p
  actDom := (λ_ P.p).hom
  one_actDom := (ofHom P.p).one_actDom
  mul_actDom := (ofHom P.p).mul_actDom
  actCod := monadMul P.p
  actCod_one := (regular P.p).actCod_one
  actCod_assoc := (regular P.p).actCod_assoc
  middle_assoc := by
    change (λ_ P.p).hom ▷ P.p ≫ monadMul P.p =
      (α_ (𝟙 P.obj) P.p P.p).hom ≫ 𝟙 P.obj ◁ monadMul P.p ≫ (λ_ P.p).hom
    rw [leftUnitor_naturality]
    bicategory

/-- A separable monad as a bimodule to the identity monad of its object. -/
@[reducible]
def monadToTrivial : MonadBimod P.p (trivial P.obj).p where
  X := P.p
  actDom := monadMul P.p
  one_actDom := (regular P.p).one_actDom
  mul_actDom := (regular P.p).mul_actDom
  actCod := (ρ_ P.p).hom
  actCod_one := (ofHom P.p).actCod_one
  actCod_assoc := (ofHom P.p).actCod_assoc
  middle_assoc := by
    change monadMul P.p ▷ 𝟙 P.obj ≫ (ρ_ P.p).hom =
      (α_ P.p P.p (𝟙 P.obj)).hom ≫ P.p ◁ (ρ_ P.p).hom ≫ monadMul P.p
    rw [rightUnitor_naturality]
    bicategory

/-- The multiplication, on the composite through the monad. -/
def monadCompositeHom :
    (monadFromTrivial P).composite (monadToTrivial P) ⟶ ofHom P.p where
  hom := monadMul P.p
  commDom := by
    change ((α_ (𝟙 P.obj) P.p P.p).inv ≫ (λ_ P.p).hom ▷ P.p) ≫ monadMul P.p =
      𝟙 P.obj ◁ monadMul P.p ≫ (λ_ P.p).hom
    rw [leftUnitor_naturality]
    bicategory
  commCod := by
    change ((α_ P.p P.p (𝟙 P.obj)).hom ≫ P.p ◁ (ρ_ P.p).hom) ≫ monadMul P.p =
      monadMul P.p ▷ 𝟙 P.obj ≫ (ρ_ P.p).hom
    rw [rightUnitor_naturality]
    bicategory

/-- The multiplication, on the composite through the identity monad. -/
def trivialCompositeHom :
    (monadToTrivial P).composite (monadFromTrivial P) ⟶ regular P.p where
  hom := monadMul P.p
  commDom := by
    change ((α_ P.p P.p P.p).inv ≫ monadMul P.p ▷ P.p) ≫ monadMul P.p =
      P.p ◁ monadMul P.p ≫ monadMul P.p
    rw [Category.assoc, (regular P.p).mul_actDom, Iso.inv_hom_id_assoc]
  commCod := by
    change ((α_ P.p P.p P.p).hom ≫ P.p ◁ monadMul P.p) ≫ monadMul P.p =
      monadMul P.p ▷ P.p ≫ monadMul P.p
    rw [Category.assoc, (regular P.p).mul_actDom]

/-- The unit of the monad as a map of bimodules between identity monads. -/
def unitBimodHom : regular (trivial P.obj).p ⟶ ofHom P.p where
  hom := monadUnit P.p
  commDom := (leftUnitor_naturality (monadUnit P.p)).symm
  commCod := by
    change (λ_ (𝟙 P.obj)).hom ≫ monadUnit P.p = monadUnit P.p ▷ 𝟙 P.obj ≫ (ρ_ P.p).hom
    rw [rightUnitor_naturality, unitors_equal]

variable [∀ a b : X, IsIdempotentComplete (a ⟶ b)]

/-- Over the monad the two bimodules compose to the included monad. -/
noncomputable def monadCompositeIso :
    comp (monadFromTrivial P) (monadToTrivial P) ≅ ofHom P.p :=
  isoMk ((rel (monadFromTrivial P) (monadToTrivial P)).ιHom ≫ monadCompositeHom P)
    ((λ_ P.p).inv ≫ monadUnit P.p ▷ P.p ≫ (rel (monadFromTrivial P) (monadToTrivial P)).π)
    ((rel (monadFromTrivial P) (monadToTrivial P)).cancel_π <| by
      have hb := (rel (monadFromTrivial P) (monadToTrivial P)).balanced
      change (α_ P.p P.p P.p).inv ≫ monadMul P.p ▷ P.p ≫
          (rel (monadFromTrivial P) (monadToTrivial P)).π =
        P.p ◁ monadMul P.p ≫ (rel (monadFromTrivial P) (monadToTrivial P)).π at hb
      have hμ : relIdem P.sep (monadFromTrivial P).toMonadLMod (monadToTrivial P).toMonadRMod ≫
          monadMul P.p = monadMul P.p :=
        relIdem_comp_eq_self _ _ _ _ (by
          change (α_ P.p P.p P.p).inv ≫ monadMul P.p ▷ P.p ≫ monadMul P.p =
            P.p ◁ monadMul P.p ≫ monadMul P.p
          rw [(regular P.p).mul_actDom, Iso.inv_hom_id_assoc])
      simp only [comp_hom', RelativeComposite.ιHom_hom, monadCompositeHom, Category.assoc]
      rw [reassoc_of% (rel (monadFromTrivial P) (monadToTrivial P)).π_ι, reassoc_of% hμ,
        leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
      erw [← hb, Category.comp_id]
      calc _ = ((λ_ P.p).inv ≫ monadUnit P.p ▷ P.p ≫ monadMul P.p) ▷ P.p ≫
            (rel (monadFromTrivial P) (monadToTrivial P)).π := by bicategory
        _ = _ := by erw [(regular P.p).one_actDom, id_whiskerRight, Category.id_comp])
    (by
      simp only [comp_hom', RelativeComposite.ιHom_hom, monadCompositeHom, Category.assoc]
      rw [reassoc_of% (rel (monadFromTrivial P) (monadToTrivial P)).π_ι,
        relIdem_comp_eq_self _ _ _ _ (by
          change (α_ P.p P.p P.p).inv ≫ monadMul P.p ▷ P.p ≫ monadMul P.p =
            P.p ◁ monadMul P.p ≫ monadMul P.p
          rw [(regular P.p).mul_actDom, Iso.inv_hom_id_assoc])]
      exact (regular P.p).one_actDom)

/-- The inverse of the comparison is the unit followed by the projection. -/
theorem monadCompositeIso_inv_hom : (monadCompositeIso P).inv.hom =
    (λ_ P.p).inv ≫ monadUnit P.p ▷ P.p ≫ (rel (monadFromTrivial P) (monadToTrivial P)).π :=
  rfl

/-- The counit, on the composite through the identity monad. -/
noncomputable def trivialCounit : comp (monadToTrivial P) (monadFromTrivial P) ⟶ regular P.p :=
  (rel (monadToTrivial P) (monadFromTrivial P)).ιHom ≫ trivialCompositeHom P

/-- The counit, seen through the projection, is the multiplication. -/
theorem π_trivialCounit :
    (rel (monadToTrivial P) (monadFromTrivial P)).π ≫ (trivialCounit P).hom = monadMul P.p := by
  simp only [trivialCounit, comp_hom', RelativeComposite.ιHom_hom, trivialCompositeHom]
  rw [reassoc_of% (rel (monadToTrivial P) (monadFromTrivial P)).π_ι]
  refine relIdem_comp_eq_self _ _ _ _ ?_
  change (α_ P.p (𝟙 P.obj) P.p).inv ≫ (ρ_ P.p).hom ▷ P.p ≫ monadMul P.p =
    P.p ◁ (λ_ P.p).hom ≫ monadMul P.p
  bicategory

/-- The first triangle, followed by the unitor. -/
theorem trivial_left_triangle :
    whiskerRightHom (P := trivial P.obj) (unitBimodHom P ≫ (monadCompositeIso P).inv)
        (monadFromTrivial P) ≫
      assocHom (monadFromTrivial P) (monadToTrivial P) (monadFromTrivial P) ≫
        whiskerLeftHom (monadFromTrivial P) (trivialCounit P) ≫
          rightUnitorHom (monadFromTrivial P) = leftUnitorHom (monadFromTrivial P) := by
  refine hom_ext <| (rel _ _).cancel_π ?_
  simp only [comp_hom']
  erw [π_whiskerRightHom_assoc, π_leftUnitorHom]
  simp only [comp_hom', monadCompositeIso_inv_hom, unitBimodHom, comp_whiskerRight,
    Category.assoc]
  erw [π_assocHom_assoc (monadFromTrivial P) (monadToTrivial P) (monadFromTrivial P)]
  erw [π_whiskerLeftHom_assoc, ← Bicategory.whiskerLeft_comp_assoc, π_trivialCounit,
    π_rightUnitorHom]
  calc _ = monadUnit P.p ▷ P.p ≫
        ((λ_ P.p).inv ≫ monadUnit P.p ▷ P.p ≫ monadMul P.p) ▷ P.p ≫ monadMul P.p := by
        simp only [comp_whiskerRight, Category.assoc]
        erw [(regular P.p).mul_actDom]
    _ = _ := by
        erw [(regular P.p).one_actDom, id_whiskerRight, Category.id_comp]
        exact MonObj.one_mul P.p

/-- The second triangle, followed by the unitor. -/
theorem trivial_right_triangle :
    whiskerLeftHom (monadToTrivial P) (R := trivial P.obj)
        (unitBimodHom P ≫ (monadCompositeIso P).inv) ≫
      assocInv (monadToTrivial P) (monadFromTrivial P) (monadToTrivial P) ≫
        whiskerRightHom (trivialCounit P) (monadToTrivial P) ≫
          leftUnitorHom (monadToTrivial P) = rightUnitorHom (monadToTrivial P) := by
  refine hom_ext <| (rel _ _).cancel_π ?_
  simp only [comp_hom']
  erw [π_whiskerLeftHom_assoc, π_rightUnitorHom]
  simp only [comp_hom', monadCompositeIso_inv_hom, unitBimodHom,
    Bicategory.whiskerLeft_comp, Category.assoc]
  erw [π_assocInv_assoc (monadToTrivial P) (monadFromTrivial P) (monadToTrivial P)]
  erw [π_whiskerRightHom_assoc, ← comp_whiskerRight_assoc, π_trivialCounit, π_leftUnitorHom]
  calc _ = P.p ◁ monadUnit P.p ≫
        P.p ◁ ((λ_ P.p).inv ≫ monadUnit P.p ▷ P.p ≫ monadMul P.p) ≫ monadMul P.p := by
        rw [(regular P.p).mul_actDom]
        simp only [Bicategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
    _ = _ := by
        erw [(regular P.p).one_actDom, Bicategory.whiskerLeft_id, Category.id_comp]
        exact MonObj.mul_one P.p

/-- The adjunction between the identity monad and a separable monad. -/
noncomputable def trivialAdjunction :
    Bicategory.Adjunction (B := SeparableMonad X) (a := trivial P.obj) (b := P)
      (monadFromTrivial P) (monadToTrivial P) :=
  adjunctionOfTriangles (B := SeparableMonad X) (a := trivial P.obj) (b := P)
    (unitBimodHom P ≫ (monadCompositeIso P).inv) (trivialCounit P)
    (trivial_left_triangle P) (trivial_right_triangle P)

/-- The monad of the adjunction has the included multiplication, moved to the composite. -/
theorem trivial_mul :
    whiskerRightHom (P := trivial P.obj) (monadCompositeIso P).inv (ofHom P.p) ≫
      whiskerLeftHom (P := trivial P.obj) (R := trivial P.obj)
          (comp (monadFromTrivial P) (monadToTrivial P)) (monadCompositeIso P).inv ≫
        assocHom (monadFromTrivial P) (monadToTrivial P)
            (comp (monadFromTrivial P) (monadToTrivial P)) ≫
          whiskerLeftHom (monadFromTrivial P)
              (assocInv (monadToTrivial P) (monadFromTrivial P) (monadToTrivial P)) ≫
            whiskerLeftHom (monadFromTrivial P)
                (whiskerRightHom (trivialCounit P) (monadToTrivial P)) ≫
              whiskerLeftHom (monadFromTrivial P) (leftUnitorHom (monadToTrivial P)) =
      (ofHomCompIso P.p P.p).inv ≫ ofHomMap (monadMul P.p) ≫ (monadCompositeIso P).inv := by
  refine hom_ext <| (rel _ _).cancel_π ?_
  simp only [comp_hom', ofHomMap_hom, monadCompositeIso_inv_hom]
  erw [π_whiskerRightHom_assoc]
  erw [π_whiskerLeftHom_assoc]
  simp only [monadCompositeIso_inv_hom, Bicategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  rw [← whisker_exchange_assoc ((rel (monadFromTrivial P) (monadToTrivial P)).π)]
  rw [← whisker_exchange_assoc ((rel (monadFromTrivial P) (monadToTrivial P)).π),
    ← whisker_exchange_assoc ((rel (monadFromTrivial P) (monadToTrivial P)).π)]
  erw [π_assocHom_assoc (monadFromTrivial P) (monadToTrivial P)
    (comp (monadFromTrivial P) (monadToTrivial P))]
  erw [π_whiskerLeftHom_assoc, π_whiskerLeftHom_assoc, π_whiskerLeftHom]
  erw [associator_naturality_right_assoc, relOfHom_π_ι_assoc]
  simp only [← Bicategory.whiskerLeft_comp_assoc]
  erw [π_assocInv_assoc (monadToTrivial P) (monadFromTrivial P) (monadToTrivial P)]
  erw [π_whiskerRightHom_assoc,
    ← comp_whiskerRight_assoc (rel (monadToTrivial P) (monadFromTrivial P)).π, π_trivialCounit,
    π_leftUnitorHom]
  calc (λ_ P.p).inv ▷ P.p ≫ monadUnit P.p ▷ P.p ▷ P.p ≫
        (P.p ≫ P.p) ◁ ((λ_ P.p).inv ≫ monadUnit P.p ▷ P.p) ≫
          (α_ P.p P.p (P.p ≫ P.p)).hom ≫
            P.p ◁ ((α_ P.p P.p P.p).inv ≫ monadMul P.p ▷ P.p ≫ monadMul P.p) ≫
              (rel (monadFromTrivial P) (monadToTrivial P)).π
      = (λ_ P.p).inv ▷ P.p ≫ monadUnit P.p ▷ P.p ▷ P.p ≫ (α_ P.p P.p P.p).hom ≫
          P.p ◁ (P.p ◁ ((λ_ P.p).inv ≫ monadUnit P.p ▷ P.p ≫ monadMul P.p) ≫ monadMul P.p) ≫
            (rel (monadFromTrivial P) (monadToTrivial P)).π := by
        rw [(regular P.p).mul_actDom, Iso.inv_hom_id_assoc]
        simp only [Bicategory.whiskerLeft_comp, Category.assoc]
        rw [associator_naturality_right_assoc, associator_naturality_right_assoc]
    _ = (λ_ (P.p ≫ P.p)).inv ≫ (monadUnit P.p ▷ (P.p ≫ P.p) ≫ P.p ◁ monadMul P.p) ≫
          (rel (monadFromTrivial P) (monadToTrivial P)).π := by
        erw [(regular P.p).one_actDom, Bicategory.whiskerLeft_id, Category.id_comp]
        bicategory
    _ = _ := by
        rw [← whisker_exchange, Category.assoc, ← leftUnitor_inv_naturality_assoc]

/-- A section of the multiplication, as a map into the composite. -/
noncomputable def trivialSection : regular P.p ⟶ comp (monadToTrivial P) (monadFromTrivial P) :=
  ({ hom := P.sep.sec
     commDom := P.sep.mul_sec_dom
     commCod := P.sep.mul_sec_cod } :
    regular P.p ⟶ (monadToTrivial P).composite (monadFromTrivial P)) ≫
      (rel (monadToTrivial P) (monadFromTrivial P)).πHom

/-- **A separable monad splits its included monad.** -/
theorem splitsThrough_inclusion :
    SplitsThrough ((IdempotentCompletion.inclusion X).map P.p)
      (mapMul (IdempotentCompletion.inclusion X) (monadMul P.p)) P := by
  refine splitsThrough_of_inv (B := SeparableMonad X) (a := trivial P.obj) (b := P)
    (trivialAdjunction P) (trivialSection P) (hom_ext ?_) (monadCompositeIso P) ?_
  · change (P.sep.sec ≫ (rel (monadToTrivial P) (monadFromTrivial P)).π) ≫
      (trivialCounit P).hom = 𝟙 P.p
    rw [Category.assoc, π_trivialCounit, P.sep.sec_mul]
  · exact (trivial_mul P).trans (Category.assoc _ _ _).symm

end HigherFusion
