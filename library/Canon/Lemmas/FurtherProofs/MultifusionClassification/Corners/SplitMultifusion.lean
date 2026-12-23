/-
Multifusion 2-categories with the projections to the simple summands of their units, and the
contexts of these summands.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BimoduleContexts
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.CornerMap
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Duals
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.MugerCentre
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Nonzero
import Canon.Lemmas.FurtherProofs.MultifusionClassification.SuperContexts

/-!
# Contexts of the simple summands of the unit

The simple summands of the unit of a multifusion 2-category with centre `sVect` are the objects of a
Morita context: its 2-categories of morphisms are the corners.

## Main definitions

* `FurtherProofs.MultifusionClassification.SplitMultifusion`: the category of multifusion
  2-categories with centre `sVect` and the projections to `n + 1` simple summands of their units.
* `FurtherProofs.MultifusionClassification.SplitMultifusion.context`: the context of the summands.

## Main results

* `FurtherProofs.MultifusionClassification.Framed.IsSplit.isInvertible`: the corners are a
  context.
-/

universe u

open CategoryTheory HigherFusion TensorCat
open ShortProofs.HigherFusion (InvertibleContext)

namespace FurtherProofs.MultifusionClassification

/-- **The corners of a multifusion 2-category with centre `sVect` are a Morita context.** -/
theorem Framed.IsSplit.isInvertible {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    {X : Framed.{u, u} k (Fin (n + 1)) (SuperVec k).1} (hX : X.IsSplit) :
    InvertibleContext k (Framed.corners.obj X) where
  isFiniteSemisimple := isFiniteSemisimple_corner _ _ hX.idempotent
    hX.isMultifusion.isFiniteSemisimpleTwoCategory.isFiniteSemisimple
  hasAdjoints := hasAdjoints_corner _ _ hX.isMultifusion.isFiniteSemisimpleTwoCategory.hasAdjoints
  hasDuals := hasDuals_corner _ _ hX.isMultifusion.hasDuals
  isFusion := hX.isFusion
  mugerCenter_eq := hX.mugerCenter_eq
  detectedByUnit := hX.detectedByUnit
  exists_not_isZero := hX.exists_not_isZero

variable (k : Type u) [Field k]

/-- Multifusion 2-categories with centre `sVect` and the projections to the simple summands of their
units. -/
@[ext]
structure SplitMultifusion (n : ℕ) where
  /-- The linear Gray monoid with its central functor and the projections. -/
  toFramed : Framed.{u, u} k (Fin (n + 1)) (SuperVec k).1
  /-- It is multifusion, and these are the projections. -/
  isSplit : toFramed.IsSplit

namespace SplitMultifusion

variable {k} {n : ℕ}

/-- The morphisms are the weak equivalences. -/
instance : Category (SplitMultifusion k n) where
  Hom X Y := {Φ : X.toFramed ⟶ Y.toFramed //
    LinearGrayCat.Functor.IsWeakEquivalence Φ.1.functor}
  id X := ⟨𝟙 X.toFramed, LinearGrayCat.Functor.isWeakEquivalence_id _⟩
  comp Φ Ψ := ⟨Φ.1 ≫ Ψ.1, Φ.2.comp Ψ.2⟩
  id_comp Φ := Subtype.ext (Category.id_comp Φ.1)
  comp_id Φ := Subtype.ext (Category.comp_id Φ.1)
  assoc Φ Ψ Θ := Subtype.ext (Category.assoc Φ.1 Ψ.1 Θ.1)

/-- The context of the simple summands of the unit. -/
def context [IsAlgClosed k] [CharZero k] : SplitMultifusion k n ⥤ BimoduleContext k n where
  obj X := ⟨Framed.corners.obj X.toFramed, X.isSplit.isInvertible⟩
  map {X Y} Φ := ⟨Framed.corners.map Φ.1, Y.isSplit.isInvertible.isWeakEquivalence _
    (fun i j x y => Framed.isEquivalence_corners_map Φ.1 i j x y (Φ.2.isEquivalence _ _ _ _))
    X.isSplit.isInvertible.exists_not_isZero⟩
  map_id _ := Subtype.ext (Framed.corners.map_id _)
  map_comp _ _ := Subtype.ext (Framed.corners.map_comp _ _)

end SplitMultifusion

end FurtherProofs.MultifusionClassification
