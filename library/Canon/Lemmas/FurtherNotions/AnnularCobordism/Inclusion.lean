/-
The functor of Bar-Natan categories given by an inclusion of open sets.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Category
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Functoriality of the Bar-Natan category in the open set

Curves and dotted surfaces over an open set `M` of the plane are curves and dotted surfaces over
every larger open set, and the relations are kept.

## Main definitions

* `FurtherNotions.AnnularCobordism.inclusion`: the functor.
-/

open Set TopologicalSpace Function CategoryTheory
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

variable {M M' : Opens ℂ} {C D E : Curve M} {k : Type*} [CommRing k]

/-- A curve in an open set is a curve in every larger one. -/
def Curve.incl (C : Curve M) (h : M ≤ M') : Curve M' :=
  ⟨C.carrier, C.isCompact, C.subset.trans h, C.isCurveAt⟩

/-- A dotted surface over an open set is one over every larger open set. -/
def DottedSurface.incl (W : DottedSurface C D) (h : M ≤ M') :
    DottedSurface (C.incl h) (D.incl h) where
  carrier := W.carrier
  dots := W.dots
  isClosed := W.isClosed
  isSurfaceAt := W.isSurfaceAt
  exists_isCompact := by
    obtain ⟨K, hK, hKM, hW⟩ := W.exists_isCompact
    exact ⟨K, hK, hKM.trans h, hW⟩
  exists_collar := W.exists_collar
  finite_dots := W.finite_dots
  dots_subset := W.dots_subset

/-- Regarding surfaces over an open set as surfaces over a larger one is a placement by the identity
of space. -/
theorem isPlacement_incl (C D : Curve M) (h : M ≤ M') :
    IsPlacement (C := C) (D := D) id fun W => W.incl h where
  contDiffOn := contDiff_id.contDiffOn
  injOn := injective_id.injOn
  bijective_fderiv q _ := by
    rw [fderiv_id]
    exact bijective_id
  mapsTo q hq := ⟨h hq.1, hq.2⟩
  mem_iff W q _ := Iff.rfl
  mem_dots_iff W q _ := Iff.rfl
  mem_of_notMem W W' q hq hW := by
    rw [image_id] at hq
    exact DottedSurface.mem_of_notMem_slab (W := W) (W' := W') hq hW
  mem_dots_of_notMem W W' q hq hW := by
    rw [image_id] at hq
    exact absurd (W.dots_subset_slab hW) hq

variable (k) in
/-- The functor given by an inclusion of open sets. -/
def inclusion (h : M ≤ M') : BarNatan k M ⥤ BarNatan k M' where
  obj C := ⟨C.curve.incl h⟩
  map {C D} f := (isPlacement_incl C.curve D.curve h).map (k := k) f
  map_id C := (isPlacement_incl C.curve C.curve h).map_cls _
  map_comp {C D E} f g := by
    show (isPlacement_incl C.curve E.curve h).map (comp _ _ _ f g) =
      comp _ _ _ ((isPlacement_incl C.curve D.curve h).map f)
        ((isPlacement_incl D.curve E.curve h).map g)
    induction f using mor_induction with
    | zero => simp
    | add f f' hf hf' => simp [hf, hf']
    | smul a f hf => simp [hf]
    | cls W =>
    induction g using mor_induction with
    | zero => simp
    | add f f' hf hf' => simp [hf, hf']
    | smul a f hf => simp [hf]
    | cls V =>
    rw [comp_cls, IsPlacement.map_cls, IsPlacement.map_cls, IsPlacement.map_cls, comp_cls]
    rfl

instance (h : M ≤ M') : (inclusion k h).Additive where
  map_add {C D _ _} := ((isPlacement_incl C.curve D.curve h).map (k := k)).map_add _ _

instance (h : M ≤ M') : (inclusion k h).Linear k where
  map_smul {C D} _ _ := ((isPlacement_incl C.curve D.curve h).map (k := k)).map_smul _ _

end FurtherNotions.AnnularCobordism
