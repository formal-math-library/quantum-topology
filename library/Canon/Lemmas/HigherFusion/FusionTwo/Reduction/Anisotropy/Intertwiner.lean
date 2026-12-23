/-
Monoidal families of endomorphisms intertwined by a 1-morphism.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.UnitBraiding
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.Bicategory.SquareCalculus
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Transport

/-!
# Intertwiners of monoidal families of endomorphisms

Let `X : P ⥤ End a` and `Y : P ⥤ End b` be lax monoidal functors and `w : a ⟶ b`. An
intertwiner is a natural family of squares `X p ≫ w ≅ w ≫ Y p` compatible with the tensorators.
Intertwiners are pasted, carried along pseudofunctors and restricted along monoidal functors;
the components of transformations and the equivalences give examples. Two families intertwined
with the same one along the same equivalence are monoidally isomorphic.

## Main definitions

* `HigherFusion.Reduction.Intertwiner`: intertwiners.
* `HigherFusion.Reduction.Intertwiner.trans`, `HigherFusion.Reduction.Intertwiner.reindex`,
  `HigherFusion.Reduction.Intertwiner.mapPseudofunctor`,
  `HigherFusion.Reduction.Intertwiner.precompose`,
  `HigherFusion.Reduction.Intertwiner.prod`: operations.
* `HigherFusion.Reduction.Intertwiner.ofTransformation`,
  `HigherFusion.Reduction.Intertwiner.conjugation`: examples.
* `HigherFusion.Reduction.Intertwiner.compare`: the comparison along an equivalence.
-/

universe w' v' u' w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open Functor.LaxMonoidal
open scoped CategoryTheory.Prod

noncomputable section

namespace HigherFusion.Reduction

/-- Two endomorphisms, in two bicategories, as an endomorphism in their product; for one
bicategory it is `UnitBraiding.pairFunctor`. -/
def pairEnd {B : Type u} [Bicategory.{w, v} B] {B' : Type u'} [Bicategory.{w', v'} B'] (a : B)
    (b : B') : EndMonoidal a × EndMonoidal b ⥤ EndMonoidal ((a, b) : B × B') where
  obj p := p.1 ×ₘ p.2
  map η := η.1 ×ₘ η.2
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Pairing of endomorphisms is strictly monoidal. -/
instance pairEndMonoidal {B : Type u} [Bicategory.{w, v} B] {B' : Type u'}
    [Bicategory.{w', v'} B'] (a : B) (b : B') : (pairEnd a b).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun f g h => Prod.ext (by simp [pairEnd]) (by simp [pairEnd])
      left_unitality := fun f => Prod.ext (by simp [pairEnd]) (by simp [pairEnd])
      right_unitality := fun f => Prod.ext (by simp [pairEnd]) (by simp [pairEnd]) }

variable {P : Type*} [Category P] [MonoidalCategory P] {B : Type u} [Bicategory.{w, v} B]

/-- A natural family of squares `X p ≫ w ≅ w ≫ Y p` compatible with the tensorators. -/
structure Intertwiner {a b : B} (X : P ⥤ EndMonoidal a) (Y : P ⥤ EndMonoidal b) [X.LaxMonoidal]
    [Y.LaxMonoidal] (w : a ⟶ b) where
  /-- The squares. -/
  sq (p : P) : X.obj p ≫ w ≅ w ≫ Y.obj p
  /-- They are natural. -/
  natural {p q : P} (f : p ⟶ q) : LegsComm (sq p) (sq q) (X.map f) (Y.map f)
  /-- They are compatible with the tensorators. -/
  comp (p q : P) : LegsComm (sqVPaste (sq p) (sq q))
    (sq (MonoidalCategoryStruct.tensorObj p q)) (μ X p q) (μ Y p q)

namespace Intertwiner

variable {a b c : B} {X : P ⥤ EndMonoidal a} {Y : P ⥤ EndMonoidal b} {Z : P ⥤ EndMonoidal c}
  [X.LaxMonoidal] [Y.LaxMonoidal] [Z.LaxMonoidal]

/-- Intertwiners are pasted. -/
def trans {w : a ⟶ b} {w' : b ⟶ c} (s : Intertwiner X Y w) (t : Intertwiner Y Z w') :
    Intertwiner X Z (w ≫ w') where
  sq p := pasteNat (s.sq p) (t.sq p)
  natural f := sqPaste2_legs (s.natural f) (t.natural f)
  comp p q := by
    rw [← pasteNat_sqVPaste]
    exact sqPaste2_legs (s.comp p q) (t.comp p q)

/-- An intertwiner is read on an isomorphic 1-morphism. -/
def reindex {w w' : a ⟶ b} (s : Intertwiner X Y w) (e : w ≅ w') : Intertwiner X Y w' where
  sq p := Bicategory.conjSquare (s.sq p) e e
  natural f := LegsComm.congr_ends e e (conjSquare_squareComm _ e e) (conjSquare_squareComm _ e e)
    (s.natural f)
  comp p q := LegsComm.congr_ends e e
    ((conjSquare_squareComm _ e e).sqVPaste (conjSquare_squareComm _ e e))
    (conjSquare_squareComm _ e e) (s.comp p q)

/-- An intertwiner restricted along a monoidal functor. -/
def precompose {w : a ⟶ b} (s : Intertwiner X Y w) {Q : Type*} [Category Q] [MonoidalCategory Q]
    (F : Q ⥤ P) [F.LaxMonoidal] : Intertwiner (F ⋙ X) (F ⋙ Y) w where
  sq q := s.sq (F.obj q)
  natural f := s.natural (F.map f)
  comp p q := (s.comp (F.obj p) (F.obj q)).comp (s.natural (μ F p q))

/-- The image of an intertwiner under a pseudofunctor. -/
def mapPseudofunctor {w : a ⟶ b} (s : Intertwiner X Y w) {C : Type u₁} [Bicategory.{w₁, v₁} C]
    (F : B ⥤ᵖ C) :
    Intertwiner (X ⋙ F.endFunctor a) (Y ⋙ F.endFunctor b) (F.map w) where
  sq p := F.mapSquare (s.sq p)
  natural f := F.mapSquare_legsComm (s.natural f)
  comp p q := (F.mapSquare_sqVPaste (s.sq p) (s.sq q)).comp (F.mapSquare_legsComm (s.comp p q))

/-- The square of conjugation by an equivalence. -/
def conjugationSquare (e : Bicategory.Equivalence a b) (f : b ⟶ b) :
    (e.hom ≫ f ≫ e.inv) ≫ e.hom ≅ e.hom ≫ f :=
  α_ _ _ _ ≪≫ whiskerLeftIso e.hom (α_ _ _ _ ≪≫ whiskerLeftIso f e.counit ≪≫ ρ_ f)

/-- Conjugation by an equivalence is intertwined with the identity. -/
def conjugation (e : Bicategory.Equivalence a b) :
    Intertwiner e.endFunctor (𝟭 (EndMonoidal b)) e.hom where
  sq f := conjugationSquare e f
  natural {f g} η := by
    change (e.hom ◁ η ▷ e.inv) ▷ e.hom ≫ (conjugationSquare e g).hom =
      (conjugationSquare e f).hom ≫ e.hom ◁ η
    simp only [conjugationSquare, Iso.trans_hom, whiskerLeftIso_hom]
    calc _ = 𝟙 _ ⊗≫ e.hom ◁ (η ▷ (e.inv ≫ e.hom) ≫ g ◁ e.counit.hom) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory
  comp f g := by
    change (e.endFunctorCompIso f g).hom ▷ e.hom ≫ (conjugationSquare e (f ≫ g)).hom =
      (sqVPaste (conjugationSquare e f) (conjugationSquare e g)).hom ≫ e.hom ◁ 𝟙 (f ≫ g)
    simp only [Equivalence.endFunctorCompIso, conjugationSquare, sqVPaste, Iso.trans_hom,
      Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    calc _ = 𝟙 _ ⊗≫ e.hom ◁ f ◁ (e.counit.hom ▷ (g ≫ e.inv ≫ e.hom) ≫
          𝟙 b ◁ g ◁ e.counit.hom) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory

/-- The square of an endomorphism with an identity commutes with 2-morphisms. -/
theorem legsComm_idNat {f g : a ⟶ a} (η : f ⟶ g) : LegsComm (idNat f) (idNat g) η η := by
  simp [LegsComm, idNat]

/-- The squares with an identity paste to that of the composite. -/
theorem legsComm_idNat_comp {f g h : a ⟶ a} (η : f ≫ g ⟶ h) :
    LegsComm (sqVPaste (idNat f) (idNat g)) (idNat h) η η := by
  simp [LegsComm, idNat, sqVPaste]

variable (X) in
/-- A family is intertwined with itself along the identity. -/
protected def id : Intertwiner X X (𝟙 a) where
  sq p := idNat (X.obj p)
  natural f := legsComm_idNat (X.map f)
  comp p q := legsComm_idNat_comp (μ X p q)

/-- The component of a transformation intertwines the two pseudofunctors on endomorphisms. -/
def ofTransformation {C : Type u₁} [Bicategory.{w₁, v₁} C] {F G : B ⥤ᵖ C}
    (η : Pseudofunctor.StrongTrans F G) (a : B) :
    Intertwiner (F.endFunctor a) (G.endFunctor a) (η.app a) where
  sq f := η.naturality f
  natural θ := η.naturality_naturality θ
  comp f g := η.naturality_sqVPaste f g

variable {B' : Type u'} [Bicategory.{w', v'} B'] {a' b' : B'} {P' : Type*} [Category P']
  [MonoidalCategory P']
  {X' : P' ⥤ EndMonoidal a'} {Y' : P' ⥤ EndMonoidal b'} [X'.LaxMonoidal] [Y'.LaxMonoidal]

/-- Two intertwiners make one in the product bicategory. -/
def prod {w : a ⟶ b} {w' : a' ⟶ b'} (s : Intertwiner X Y w) (t : Intertwiner X' Y' w') :
    Intertwiner (X.prod X' ⋙ pairEnd a a')
      (Y.prod Y' ⋙ pairEnd b b') (w ×ₘ w') where
  sq p := Iso.prod (s.sq p.1) (t.sq p.2)
  natural f := Prod.ext (s.natural f.1) (t.natural f.2)
  comp p q := Prod.ext
    (((LegsComm.refl _).comp (s.comp p.1 q.1)))
    (((LegsComm.refl _).comp (t.comp p.2 q.2)))

variable {X₁ : P ⥤ EndMonoidal a} [X₁.LaxMonoidal] (e : Bicategory.Equivalence a b)

/-- Two families intertwined with one family along an equivalence, compared. -/
def compare (s : Intertwiner X Y e.hom) (t : Intertwiner X₁ Y e.hom) (p : P) :
    X.obj p ≅ X₁.obj p :=
  (e.postcompEquivalence a).fullyFaithfulFunctor.preimageIso (s.sq p ≪≫ (t.sq p).symm)

variable (s : Intertwiner X Y e.hom) (t : Intertwiner X₁ Y e.hom)

/-- The defining equation of the comparison. -/
theorem compare_whiskerRight (p : P) :
    (compare e s t p).hom ▷ e.hom ≫ (t.sq p).hom = (s.sq p).hom := by
  have h : (compare e s t p).hom ▷ e.hom = (s.sq p).hom ≫ (t.sq p).inv := by
    rw [compare, Functor.FullyFaithful.preimageIso_hom]
    exact (e.postcompEquivalence a).fullyFaithfulFunctor.map_preimage _
  rw [h]
  simp

/-- The comparison is natural. -/
theorem compare_natural {p q : P} (f : p ⟶ q) :
    X.map f ≫ (compare e s t q).hom = (compare e s t p).hom ≫ X₁.map f := by
  have hs := s.natural f
  have ht := t.natural f
  unfold LegsComm at hs ht
  refine eq_of_whiskerRight_equivalence e ((cancel_mono (t.sq q).hom).1 ?_)
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    compare_whiskerRight, hs, ht, reassoc_of% (compare_whiskerRight e s t p)]

/-- The comparison is monoidal. -/
theorem compare_comp (p q : P) :
    μ X p q ≫ (compare e s t (MonoidalCategoryStruct.tensorObj p q)).hom =
      ((compare e s t p).hom ▷ X.obj q ≫ X₁.obj p ◁ (compare e s t q).hom) ≫ μ X₁ p q := by
  have hs := s.comp p q
  have ht := t.comp p q
  unfold LegsComm at hs ht
  simp only [sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] at hs ht
  refine eq_of_whiskerRight_equivalence e
    ((cancel_mono (t.sq (MonoidalCategoryStruct.tensorObj p q)).hom).1 ?_)
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    compare_whiskerRight, hs, ht, ← compare_whiskerRight e s t p, ← compare_whiskerRight e s t q]
  generalize (compare e s t p).hom = k
  generalize (compare e s t q).hom = l
  calc _ = 𝟙 _ ⊗≫ (X.obj p ◁ (l ▷ e.hom ≫ (t.sq q).hom) ≫ k ▷ (e.hom ≫ Y.obj q)) ⊗≫
        (t.sq p).hom ▷ Y.obj q ⊗≫ e.hom ◁ μ Y p q ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

end Intertwiner

end HigherFusion.Reduction

end
