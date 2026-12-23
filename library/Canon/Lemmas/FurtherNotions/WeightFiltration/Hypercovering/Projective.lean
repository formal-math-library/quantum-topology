/-
Compactified hypercoverings of projective varieties.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.BaseMap
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.RegularMap
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hypercovering.Basic
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hypercovering.Constant
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hypercovering.Push

/-!
# Hypercoverings of projective varieties

A compactified hypercovering of a compact variety has no boundary.  So over a projective variety it
is a hypercovering by nonsingular projective varieties.

* `FurtherNotions.CompactifiedHypercovering.isHypercovering_toTruncation`: it is a hypercovering.
* `FurtherNotions.CompactifiedHypercovering.ofIsHypercovering`: conversely.
-/

open Module Module.Grassmannian Set

noncomputable section

namespace FurtherNotions

open WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {a b r : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} {hZ : IsZariskiClosedPair Z}

namespace CompactifiedHypercovering

section

variable [CompactSpace Z] (H : CompactifiedHypercovering (ComplexVariety.ofPair hZ) r)

/-- A hypercovering of a projective variety, with its maps to that variety. -/
def toTruncation : SmoothTruncation Z (r + 1) where
  obj := H.levels.obj
  face := H.levels.face
  isRegular_face := H.levels.isRegular_face
  continuous_face := H.levels.continuous_face
  face_face := H.levels.face_face
  toBase p := H.baseMap p
  isRegular_toBase p := isRegularOver_coe_iff.1 (by
    simpa using (isRegularMap_ofPair_iff _).1 (H.isRegularMap_toBase p))
  continuous_toBase p := (H.baseMap p).continuous
  toBase_face := H.baseMap_face

/-- It is a hypercovering. -/
theorem isHypercovering_toTruncation : IsHypercovering H.toTruncation where
  surjective_toBase h x := by
    obtain ⟨y, hy⟩ := H.exists_toBase_eq x
    exact ⟨y, OnePoint.coe_injective ((H.coe_baseMap _ y).trans hy)⟩
  exists_face_eq
    | 0, hp, y, hy => H.exists_face_zero_eq hp y ((H.coe_baseMap _ (y 0)).symm.trans
        ((congrArg _ hy).trans (H.coe_baseMap _ (y 1)))) (H.toBase_ne_infty _ _)
    | p + 1, hp, y, hy => H.exists_face_succ_eq p hp y hy (H.toBase_ne_infty _ _)

end

/-- A hypercovering by smooth projective varieties, as one with an empty boundary. -/
def ofIsHypercovering {D : SmoothTruncation Z (r + 1)} (hD : IsHypercovering D) :
    CompactifiedHypercovering (ComplexVariety.ofPair hZ) r where
  levels := pushTruncation (g := .const Z point) (isRegularPairMap_pointPair _) D
  toBase p x := D.toBase p x
  isRegularMap_toBase p := (isRegularMap_ofPair_iff _).2
    (isRegularOver_coe_iff.2 (D.isRegular_toBase p))
  continuous_toBase p := OnePoint.continuous_coe.comp (D.continuous_toBase p)
  toBase_face p hp i x := congrArg _ (D.toBase_face p hp i x)
  isNormalCrossing p := isNormalCrossing_empty (D.obj p).isNonsingular fun x =>
    OnePoint.coe_ne_infty (D.toBase p x)
  exists_toBase_eq x := by
    obtain ⟨y, hy⟩ := hD.surjective_toBase r.succ_pos x
    exact ⟨y, congrArg _ hy⟩
  exists_face_zero_eq h y hy _ := hD.exists_face_eq 0 h y (OnePoint.coe_injective hy)
  exists_face_succ_eq p h y hy _ := hD.exists_face_eq (p + 1) h y hy

end CompactifiedHypercovering

end FurtherNotions
