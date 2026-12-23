/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.ObjectRestriction
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.NerveCriterion
import Canon.Lemmas.InfinityCat.RelativeFibreMaps

/-!
# Squares that keep lifts

Composition with the upper side of a commutative square takes the lifts of a map along the left side
to lifts along the right side.  For a pullback square this is an isomorphism.  It is a weak
equivalence for the square in which diagrams, and their images under a left fibration, are evaluated
at an initial vertex, and for the maps from a simplicial set to such squares.

## Main definitions and results

* `InfinityCat.mapOver.uncurryIso`: lifts to the maps out of `T`.
* `InfinityCat.KeepsLifts`: the squares for which composition is a weak equivalence.
* `InfinityCat.KeepsLifts.of_isPullback`, `InfinityCat.KeepsLifts.comp`,
  `InfinityCat.KeepsLifts.ihom`, `InfinityCat.KeepsLifts.evalAt`.
* `InfinityCat.mapOver.toLifts`: lifts along a map over the maps out of `T`, as lifts of maps out of
  the product with `T`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed (uncurry)
open HigherCat (IsWeakEquivalence)

noncomputable section

namespace InfinityCat

variable {A B B' B'' X X' X'' T : SSet.{u}}

/-- Lifts to a simplicial set of maps out of `T` are lifts of maps out of the product with `T`. -/
def mapOver.uncurryIso (a : A ⟶ (ihom T).obj B) (q : X ⟶ B) :
    mapOver a ((ihom T).map q) ≅ mapOver (uncurry a) q where
  hom := curry _ q ((α_ T A _).hom ≫ uncurry (ev a ((ihom T).map q))) (by
    rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right, ev_comp,
      MonoidalClosed.uncurry_natural_left, ← Category.assoc]
    congr 1)
  inv := curry a _ (MonoidalClosed.curry ((α_ T A _).inv ≫ ev _ q)) (by
    rw [← MonoidalClosed.curry_natural_right, Category.assoc, ev_comp]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left, ← Category.assoc]
    congr 1)
  hom_inv_id := by
    apply hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_curry_ev,
      ← MonoidalClosed.curry_natural_left, associator_inv_naturality_right_assoc,
      whiskerLeft_curry_ev, Iso.inv_hom_id_assoc, MonoidalClosed.curry_uncurry,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  inv_hom_id := by
    apply hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_curry_ev,
      associator_naturality_right_assoc, ← MonoidalClosed.uncurry_natural_left,
      whiskerLeft_curry_ev, MonoidalClosed.uncurry_curry, Iso.hom_inv_id_assoc,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The lifts in the product with `T`, evaluated. -/
@[reassoc]
theorem mapOver.whiskerLeft_uncurryIso_hom_ev (a : A ⟶ (ihom T).obj B) (q : X ⟶ B) :
    (T ⊗ A) ◁ (uncurryIso a q).hom ≫ ev (uncurry a) q =
      (α_ T A _).hom ≫ uncurry (ev a ((ihom T).map q)) := by
  rw [uncurryIso, whiskerLeft_curry_ev]

section

variable {e : X' ⟶ X} {q' : X' ⟶ B'} {q : X ⟶ B} {b : B' ⟶ B}

/-- Composition of lifts with the upper side of a commutative square. -/
def mapOver.alongSquare (w : e ≫ q = q' ≫ b) {c : A ⟶ B'} {a : A ⟶ B} (hc : c ≫ b = a) :
    mapOver c q' ⟶ mapOver a q :=
  pushforward (P := Over.mk q') (F := Over.mk q) e w hc

/-- The composed lifts, evaluated. -/
@[reassoc]
theorem mapOver.whiskerLeft_alongSquare_ev (w : e ≫ q = q' ≫ b) {c : A ⟶ B'} {a : A ⟶ B}
    (hc : c ≫ b = a) : A ◁ alongSquare w hc ≫ ev a q = ev c q' ≫ e :=
  whiskerLeft_pushforward_ev (P := Over.mk q') (F := Over.mk q) e w hc

/-- A commutative square *keeps lifts* if composition with its upper side is a weak equivalence
from the lifts of every map along the left side to the lifts along the right side. -/
structure KeepsLifts (e : X' ⟶ X) (q' : X' ⟶ B') (q : X ⟶ B) (b : B' ⟶ B) : Prop where
  w : e ≫ q = q' ≫ b
  isWeakEquivalence_rfl {A : SSet.{u}} (c : A ⟶ B') :
    IsWeakEquivalence (mapOver.alongSquare w (rfl : c ≫ b = _))

end

namespace KeepsLifts

variable {e : X' ⟶ X} {q' : X' ⟶ B'} {q : X ⟶ B} {b : B' ⟶ B}

/-- The weak equivalence of a square that keeps lifts. -/
theorem isWeakEquivalence (h : KeepsLifts e q' q b) {c : A ⟶ B'} {a : A ⟶ B} (hc : c ≫ b = a) :
    IsWeakEquivalence (mapOver.alongSquare h.w hc) := by
  subst hc
  exact h.isWeakEquivalence_rfl c

/-- Pullback squares keep lifts. -/
theorem of_isPullback (sq : IsPullback e q' q b) : KeepsLifts e q' q b :=
  ⟨sq.w, fun c => HigherCat.isWeakEquivalence_of_isIso (mapOverIsoOfIsPullback sq c).hom⟩

/-- Squares that keep lifts can be put side by side. -/
theorem comp {e' : X'' ⟶ X'} {q'' : X'' ⟶ B''} {b' : B'' ⟶ B'} (h' : KeepsLifts e' q'' q' b')
    (h : KeepsLifts e q' q b) : KeepsLifts (e' ≫ e) q'' q (b' ≫ b) := by
  have w : (e' ≫ e) ≫ q = q'' ≫ b' ≫ b := by rw [Category.assoc, h.w, ← Category.assoc, h'.w,
    Category.assoc]
  refine ⟨w, fun c => ?_⟩
  convert (h'.isWeakEquivalence (rfl : c ≫ b' = _)).comp
    (h.isWeakEquivalence (Category.assoc c b' b)) using 1
  apply mapOver.hom_ext
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_alongSquare_ev,
    mapOver.whiskerLeft_alongSquare_ev, mapOver.whiskerLeft_alongSquare_ev_assoc]

/-- Maps out of a simplicial set keep squares that keep lifts. -/
theorem ihom (h : KeepsLifts e q' q b) (T : SSet.{u}) :
    KeepsLifts ((ihom T).map e) ((ihom T).map q') ((ihom T).map q) ((ihom T).map b) := by
  have w : (CategoryTheory.ihom T).map e ≫ (CategoryTheory.ihom T).map q =
      (CategoryTheory.ihom T).map q' ≫ (CategoryTheory.ihom T).map b := by
    rw [← Functor.map_comp, h.w, Functor.map_comp]
  refine ⟨w, fun {A} c => ?_⟩
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_of_isIso (mapOver.uncurryIso _ q).hom) ?_
  convert (HigherCat.isWeakEquivalence_of_isIso (mapOver.uncurryIso c q').hom).comp
    (h.isWeakEquivalence (MonoidalClosed.uncurry_natural_right c b).symm) using 1
  apply mapOver.hom_ext
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_uncurryIso_hom_ev,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_alongSquare_ev,
    mapOver.whiskerLeft_uncurryIso_hom_ev_assoc, associator_naturality_right_assoc,
    ← MonoidalClosed.uncurry_natural_left, mapOver.whiskerLeft_alongSquare_ev,
    MonoidalClosed.uncurry_natural_right]

/-- Evaluation at a left anodyne vertex keeps lifts along a left fibration. -/
theorem evalAt (hq : SSet.leftFibrations q) (t : T _⦋0⦌)
    (ht : SSet.leftAnodyne (SSet.const t : (Δ[0] : SSet.{u}) ⟶ T)) :
    KeepsLifts (SSet.evalAt X t) ((CategoryTheory.ihom T).map q) q (SSet.evalAt B t) := by
  have hw {A Z : SSet.{u}} (a : A ⟶ (CategoryTheory.ihom T).obj Z) :
      lift (SSet.const t) (𝟙 A) ≫ uncurry a = a ≫ SSet.evalAt Z t := by
    rw [MonoidalClosed.uncurry_eq, ← Category.assoc, lift_whiskerLeft, Category.id_comp,
      SSet.evalAt, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
  have w : SSet.evalAt X t ≫ q = (CategoryTheory.ihom T).map q ≫ SSet.evalAt B t := by
    rw [SSet.evalAt, Category.assoc, (CategoryTheory.ihom.ev_naturality T q).symm, ← Category.assoc,
      lift_whiskerLeft, Category.id_comp, SSet.evalAt, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
  refine ⟨w, fun {A} c => ?_⟩
  have : Mono (lift (SSet.const t) (𝟙 A) : A ⟶ T ⊗ A) :=
    mono_of_mono_fac (lift_snd (SSet.const t) (𝟙 A))
  have hi : SSet.leftAnodyne (lift (SSet.const t) (𝟙 A) : A ⟶ T ⊗ A) := by
    have h : IsIso (snd Δ[0] A) := ⟨lift (SSet.stdSimplex.isTerminalObj₀.from A) (𝟙 A),
      CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp),
      by simp⟩
    refine (MorphismProperty.cancel_left_of_respectsIso _ (snd Δ[0] A) _).1 ?_
    convert SSet.leftAnodyne_whiskerRight ht A using 1
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  convert (HigherCat.isWeakEquivalence_of_isIso (mapOver.uncurryIso c q).hom).comp
    (hq.isWeakEquivalence_precomp _ hi (hw c)) using 1
  apply mapOver.hom_ext
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_alongSquare_ev,
    mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc, mapOver.whiskerLeft_uncurryIso_hom_ev,
    ← hw, ← Category.assoc]
  congr 1

end KeepsLifts

variable {A' D D' E E' T' : SSet.{u}} {q : E ⟶ D} {π : X ⟶ B} {e : E ⟶ (ihom T).obj X}
  {d : D ⟶ (ihom T).obj B} (w : e ≫ (ihom T).map π = q ≫ d) {c : A ⟶ D} {b : A ⊗ T ⟶ B}
  (hb : (β_ A T).hom ≫ uncurry (c ≫ d) = b)

/-- Lifts along a map over the maps out of `T`, as lifts of maps out of the product with `T`. -/
def mapOver.toLifts : mapOver c q ⟶ mapOver b π :=
  alongSquare w rfl ≫ (uncurryIso (c ≫ d) π).hom ≫ precomp (β_ A T).hom hb π

/-- The lifts, evaluated. -/
theorem mapOver.whiskerLeft_toLifts_ev :
    (A ⊗ T) ◁ toLifts w hb ≫ ev b π =
      (β_ A T).hom ▷ _ ≫ (α_ T A _).hom ≫ uncurry (ev c q ≫ e) := by
  rw [toLifts, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Category.assoc, whiskerLeft_precomp_ev, whisker_exchange_assoc,
    whisker_exchange_assoc, whiskerLeft_uncurryIso_hom_ev, associator_naturality_right_assoc,
    ← MonoidalClosed.uncurry_natural_left, whiskerLeft_alongSquare_ev]

/-- The lifts are natural. -/
theorem mapOver.toLifts_naturality {q' : E' ⟶ D'} {e' : E' ⟶ (ihom T').obj X}
    {d' : D' ⟶ (ihom T').obj B} (w' : e' ≫ (ihom T').map π = q' ≫ d') {c' : A' ⟶ D'}
    {b' : A' ⊗ T' ⟶ B} (hb' : (β_ A' T').hom ≫ uncurry (c' ≫ d') = b') (f : A' ⟶ A) (t : T' ⟶ T)
    (g : E ⟶ E') (hg : g ≫ e' = e ≫ (MonoidalClosed.pre t).app X)
    (φ : mapOver c q ⟶ mapOver c' q') (hφ : A' ◁ φ ≫ ev c' q' = f ▷ _ ≫ ev c q ≫ g)
    (h : (f ⊗ₘ t) ≫ b = b') :
    φ ≫ toLifts w' hb' = toLifts w hb ≫ precomp (f ⊗ₘ t) h π := by
  apply hom_ext
  have h' : uncurry (A' ◁ φ ≫ ev c' q' ≫ e') =
      T' ◁ f ▷ _ ≫ t ▷ _ ≫ uncurry (ev c q ≫ e) := by
    rw [← MonoidalClosed.uncurry_pre_app, ← MonoidalClosed.uncurry_natural_left, Category.assoc,
      ← hg, ← Category.assoc, hφ, Category.assoc, Category.assoc]
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_toLifts_ev,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_precomp_ev,
    whisker_exchange_assoc, whisker_exchange_assoc, whiskerLeft_toLifts_ev,
    associator_naturality_right_assoc, ← MonoidalClosed.uncurry_natural_left, h']
  rfl

/-- The lifts are a weak equivalence when the square keeps lifts. -/
theorem mapOver.isWeakEquivalence_toLifts (h : KeepsLifts e q ((ihom T).map π) d) :
    IsWeakEquivalence (toLifts h.w hb) :=
  (h.isWeakEquivalence rfl).comp ((HigherCat.isWeakEquivalence_of_isIso (uncurryIso _ π).hom).comp
    (isWeakEquivalence_precomp_iso (β_ A T) hb π))

end InfinityCat

end
