import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.ProductKernel

/-!
# The squares of a relative transform

The space of a relative kernel `W × (T × D)` is the base change of `W` along `T × D` and of `D`
along `T × W`.  So its changes of `T`, and its map to `W × D`, sit in strict pullback squares
over those of `T × D` and of `T × W`, and its two projections are left fibrations.

## Main results

* `LanglandsTheory.isPullback_points_middleMap`: the space as a base change of `D`.
* `LanglandsTheory.isPullback_points_of_bases`, `LanglandsTheory.isPullback_dgPoints_of_bases`: squares
  of base changes of one prestack.
-/

universe u

open CategoryTheory Limits Simplicial SSet MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] {W D T C X Y X' Y' : Prestack k}

/-- A square of base changes of one prestack is a strict pullback on points. -/
theorem isPullback_points_of_bases {f : X ⟶ Y} {c : X ⟶ C}
    (hX : IsPullback (Hom.points f) (Hom.points c) Y.proj C.proj) {f' : X' ⟶ Y'} {c' : X' ⟶ C}
    (hX' : IsPullback (Hom.points f') (Hom.points c') Y'.proj C.proj) {a : X' ⟶ X} {g : Y' ⟶ Y}
    (w : a ≫ f = f' ≫ g) (hc : a ≫ c = c') :
    IsPullback (Hom.points a) (Hom.points f') (Hom.points f) (Hom.points g) := by
  refine IsPullback.of_right ?_ (congrArg (fun m : X' ⟶ Y => Hom.points m) w) hX.flip
  rw [Hom.points_proj]
  convert hX'.flip using 1
  exact congrArg (fun m : X' ⟶ C => Hom.points m) hc

/-- A square of base changes of one prestack is a strict pullback on dg points. -/
theorem isPullback_dgPoints_of_bases {f : X ⟶ Y} {c : X ⟶ C}
    (hX : IsPullback (Hom.points f) (Hom.points c) Y.proj C.proj) {f' : X' ⟶ Y'} {c' : X' ⟶ C}
    (hX' : IsPullback (Hom.points f') (Hom.points c') Y'.proj C.proj) {a : X' ⟶ X} {g : Y' ⟶ Y}
    (w : a ≫ f = f' ≫ g) (hc : a ≫ c = c') :
    IsPullback (dgPointsMap a) (dgPointsMap f') (dgPointsMap f) (dgPointsMap g) :=
  isPullback_dgPointsMap_of_points (isPullback_points_of_bases hX hX' w hc) w

/-- A product is the base change of its first factor. -/
theorem isPullback_points_prodSnd (W E : Prestack k) :
    IsPullback (Hom.points (prod.snd W E)) (Hom.points (prod.fst W E)) E.proj W.proj :=
  (IsPullback.of_hasPullback W.proj E.proj).flip

/-- A product is the base change of its second factor. -/
theorem isPullback_points_prodFst (W E : Prestack k) :
    IsPullback (Hom.points (prod.fst W E)) (Hom.points (prod.snd W E)) W.proj E.proj :=
  IsPullback.of_hasPullback W.proj E.proj

/-- **The space of a relative kernel is the base change of `D` along `T × W`.** -/
theorem isPullback_points_middleMap (W T D : Prestack k) :
    IsPullback (Hom.points (middleMap W T D))
      (Hom.points (prod.snd W (prod T D) ≫ prod.snd T D)) (prod T W).proj D.proj := by
  have h₁ : middleMap W T D ≫ prod.snd T W = prod.fst W (prod T D) := prod.lift_snd _ _
  have h₂ : middleMap W T D ≫ prod.fst T W = prod.snd W (prod T D) ≫ prod.fst T D :=
    prod.lift_fst _ _
  have top : IsPullback (Hom.points (middleMap W T D)) (Hom.points (prod.snd W (prod T D)))
      (Hom.points (prod.fst T W)) (Hom.points (prod.fst T D)) := by
    refine IsPullback.of_right ?_
      (congrArg (fun m : prod W (prod T D) ⟶ T => Hom.points m) h₂)
      (isPullback_points_prodFst T W).flip
    rw [Hom.points_proj]
    convert isPullback_points_prodFst W (prod T D) using 1
    exact congrArg (fun m : prod W (prod T D) ⟶ W => Hom.points m) h₁
  have h := top.paste_vert (isPullback_points_prodFst T D)
  rw [Hom.points_proj] at h
  exact h

/-- The projections of a product are left fibrations on dg points. -/
theorem leftFibrations_dgPointsMap_prodSnd (W E : Prestack k) :
    SSet.leftFibrations (dgPointsMap (prod.snd W E)) :=
  leftFibrations_dgPointsMap _ (MorphismProperty.of_isPullback
    (P := SSet.leftHornInclusions.{u + 1}.rlp) (isPullback_points_prodSnd W E).flip W.property)

end LanglandsTheory
