import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.NerveAdjunctionLocality

/-!
# Locality along a map, with the target over the base

`SSet.IsLocalOver W f w` says that `W` is local along `f : X ⟶ Y` for the structure map
`w : Y ⟶ B` and the induced one on `X`.  This form lets composites of nerves be cancelled
without handling morphisms of `Over B`.

## Main definitions and results

* `SSet.IsLocalOver W f w`.
* `SSet.IsLocalOver.comp`, `SSet.IsLocalOver.of_comp_left`, `SSet.IsLocalOver.of_comp_right`.
* `InfinityCat.isLocalOver_nerveMap_of_isEquivalence`: nerves of equivalences.
-/

universe v u

open CategoryTheory InfinityCat

namespace SSet

/-- `W` is local along `f`, with the target of `f` over the base by `w`. -/
def IsLocalOver {B : SSet.{u}} (W : Over B) {X Y : SSet.{u}} (f : X ⟶ Y) (w : Y ⟶ B) : Prop :=
  IsLocalAlong (Over.homMk f rfl : Over.mk (f ≫ w) ⟶ Over.mk w) W

namespace IsLocalOver

variable {B : SSet.{u}} {W : Over B} {X Y Z : SSet.{u}}

/-- The structure map of the source may be any map equal to the induced one. -/
theorem iff_of_eq {f : X ⟶ Y} {w : Y ⟶ B} {v : X ⟶ B} (e : f ≫ w = v) :
    IsLocalOver W f w ↔ IsLocalAlong (Over.homMk f e : Over.mk v ⟶ Over.mk w) W := by
  subst e
  rfl

/-- The composite of two maps with their induced structure maps. -/
private theorem homMk_comp_homMk (f : X ⟶ Y) (g : Y ⟶ Z) (w : Z ⟶ B) :
    (Over.homMk f rfl : Over.mk (f ≫ g ≫ w) ⟶ Over.mk (g ≫ w)) ≫
        (Over.homMk g rfl : Over.mk (g ≫ w) ⟶ Over.mk w) =
      (Over.homMk (f ≫ g) (Category.assoc f g w) : Over.mk (f ≫ g ≫ w) ⟶ Over.mk w) :=
  Over.OverMorphism.ext rfl

/-- Composites of local maps are local. -/
theorem comp {f : X ⟶ Y} {g : Y ⟶ Z} {w : Z ⟶ B} (hf : IsLocalOver W f (g ≫ w))
    (hg : IsLocalOver W g w) : IsLocalOver W (f ≫ g) w := by
  rw [iff_of_eq (Category.assoc f g w)]
  rw [← homMk_comp_homMk]
  exact IsLocalAlong.comp hf hg

/-- Locality cancels on the left. -/
theorem of_comp_left {f : X ⟶ Y} {g : Y ⟶ Z} {w : Z ⟶ B} (hf : IsLocalOver W f (g ≫ w))
    (hfg : IsLocalOver W (f ≫ g) w) : IsLocalOver W g w := by
  rw [iff_of_eq (Category.assoc f g w), ← homMk_comp_homMk] at hfg
  exact IsLocalAlong.of_comp_left hf hfg

/-- Locality cancels on the right. -/
theorem of_comp_right {f : X ⟶ Y} {g : Y ⟶ Z} {w : Z ⟶ B} (hg : IsLocalOver W g w)
    (hfg : IsLocalOver W (f ≫ g) w) : IsLocalOver W f (g ≫ w) := by
  rw [iff_of_eq (Category.assoc f g w), ← homMk_comp_homMk] at hfg
  exact IsLocalAlong.of_comp_right hg hfg

/-- Left fibrations are local along isomorphisms. -/
theorem of_isIso (hW : leftFibrations W.hom) (f : X ⟶ Y) [IsIso f] (w : Y ⟶ B) :
    IsLocalOver W f w := by
  let e : (Over.mk (f ≫ w) : Over B) ⟶ Over.mk w := Over.homMk f rfl
  have : IsIso ((Over.forget B).map e) := inferInstanceAs (IsIso f)
  have : IsIso e := isIso_of_reflects_iso e (Over.forget B)
  exact isLocalAlong_of_isIso hW e

end IsLocalOver

end SSet

namespace InfinityCat

open SSet

variable {C D : Type u} [Category.{v} C] [Category.{v} D] {B : SSet.{max u v}} {W : Over B}

/-- Left fibrations are local along nerves of left adjoints. -/
theorem isLocalOver_nerveMap_of_adjunction {L : D ⥤ C} {G : C ⥤ D} (adj : L ⊣ G)
    (w : nerve C ⟶ B) (hW : leftFibrations W.hom) : IsLocalOver W (nerveMap L) w :=
  isLocalAlong_nerveMap_of_adjunction adj w hW

/-- Left fibrations are local along nerves of equivalences. -/
theorem isLocalOver_nerveMap_of_isEquivalence (F : D ⥤ C) [F.IsEquivalence]
    (w : nerve C ⟶ B) (hW : leftFibrations W.hom) : IsLocalOver W (nerveMap F) w :=
  isLocalAlong_nerveMap_of_adjunction F.asEquivalence.toAdjunction w hW

variable {E : Type u} [Category.{v} E] {F : D ⥤ C} {G : C ⥤ E} {H : D ⥤ E} {w : nerve E ⟶ B}

/-- Composites of functors with local nerves have local nerves. -/
theorem isLocalOver_nerveMap_comp (e : F ⋙ G = H)
    (hF : IsLocalOver W (nerveMap F) (nerveMap G ≫ w)) (hG : IsLocalOver W (nerveMap G) w) :
    IsLocalOver W (nerveMap H) w := by
  subst e
  exact hF.comp hG

/-- Locality of nerves cancels on the left. -/
theorem isLocalOver_nerveMap_of_comp_left (e : F ⋙ G = H)
    (hF : IsLocalOver W (nerveMap F) (nerveMap G ≫ w)) (hH : IsLocalOver W (nerveMap H) w) :
    IsLocalOver W (nerveMap G) w := by
  subst e
  exact IsLocalOver.of_comp_left hF hH

/-- Locality of nerves cancels on the right. -/
theorem isLocalOver_nerveMap_of_comp_right (e : F ⋙ G = H)
    (hG : IsLocalOver W (nerveMap G) w) (hH : IsLocalOver W (nerveMap H) w) :
    IsLocalOver W (nerveMap F) (nerveMap G ≫ w) := by
  subst e
  exact IsLocalOver.of_comp_right hG hH

end InfinityCat
