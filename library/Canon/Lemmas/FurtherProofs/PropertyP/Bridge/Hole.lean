/-
Cylinders over framed three-manifolds with holes along surfaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.CylinderFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Slab
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.OpenCover

/-!
# Cylinders with holes

Let `F` be a complex function on an open part of the cylinder over a framed three-manifold.  Off
the zeros of `F` two functions `a F` and `b` without zeros have square roots on a covering, which is
a piece.  The zeros of `F` are holes: around them the covering is not trivial.  Four-manifolds that
contain a neighbourhood of a three-manifold with a hole along a fibre of a map to the circle are
compared through such pieces.

## Main definitions

* `FurtherProofs.PropertyP.HoledCylinder`: the cylinders with holes.
* `FurtherProofs.PropertyP.HoledCylinder.piece`: the coverings, with the projections
  `FurtherProofs.PropertyP.HoledCylinder.base`.
* `FurtherProofs.PropertyP.HoledCylinder.IsIn C v X j`: the twisted space `X` contains the
  covering, with the complex structure given by `v`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module TopologicalSpace
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- An open part of the cylinder over a framed three-manifold with two functions without zeros on
the three-manifold and a function on the cylinder whose zeros are the holes. -/
structure HoledCylinder where
  /-- The three-manifold. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [sigmaCompactSpace : SigmaCompactSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) carrier]
  [isManifold : IsManifold (𝓡 3) ∞ carrier]
  /-- The frame. -/
  frame : Fin 3 → (y : carrier) → TangentSpace (𝓡 3) y
  isLocalFrameOn : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ frame univ
  /-- The first function on the three-manifold. -/
  left : carrier → ℂ
  /-- The second function on the three-manifold. -/
  right : carrier → ℂ
  contMDiff_left : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ left
  contMDiff_right : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ right
  left_ne_zero (y : carrier) : left y ≠ 0
  right_ne_zero (y : carrier) : right y ≠ 0
  /-- The open part of the cylinder. -/
  region : Opens (ℝ × carrier)
  /-- The function whose zeros are the holes. -/
  hole : ℝ × carrier → ℂ
  contMDiffOn_hole : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ hole region

namespace HoledCylinder

instance : CoeSort HoledCylinder Type := ⟨carrier⟩

variable (C : HoledCylinder)

instance : TopologicalSpace C := C.topologicalSpace
instance : T2Space C := C.t2Space
instance : SigmaCompactSpace C := C.sigmaCompactSpace
instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C := C.chartedSpace
instance : IsManifold (𝓡 3) ∞ C := C.isManifold

/-- The open part without the holes. -/
def part : Opens (ℝ × C) where
  carrier := {p | p ∈ C.region ∧ C.hole p ≠ 0}
  is_open' := C.contMDiffOn_hole.continuousOn.isOpen_inter_preimage C.region.isOpen isOpen_ne

/-- The functions whose square roots define the covering. -/
def label : Fin 2 → ℝ × C → ℂ := ![fun p => C.left p.2 * C.hole p, fun p => C.right p.2]

theorem isLabelling : IsLabelling (𝓘(ℝ).prod (𝓡 3)) C.label C.part where
  contMDiffOn := by
    refine Fin.forall_fin_two.2 ⟨?_, (C.contMDiff_right.comp contMDiff_snd).contMDiffOn⟩
    exact contMDiffOn_complex_mul (C.contMDiff_left.comp contMDiff_snd).contMDiffOn
      (C.contMDiffOn_hole.mono fun p hp => hp.1)
  ne_zero := Fin.forall_fin_two.2 ⟨fun p hp => mul_ne_zero (C.left_ne_zero _) hp.2,
    fun p _ => C.right_ne_zero _⟩

theorem finrank_cylinder : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by simp

/-- **The covering of the cylinder without the holes.** -/
def piece : Piece (Fin 2 → ℤˣ) pairTwist :=
  C.isLabelling.piece finrank_cylinder (isLocalFrameOn_cylinderFrame C.isLocalFrameOn)

/-- The projection of the covering. -/
def base : C.piece → ℝ × C :=
  C.isLabelling.base finrank_cylinder (isLocalFrameOn_cylinderFrame C.isLocalFrameOn)

variable {C}

theorem base_mem (x : C.piece) : C.base x ∈ C.part := IsLabelling.base_mem x

@[simp] theorem base_smul (g : Fin 2 → ℤˣ) (x : C.piece) : C.base (g • x) = C.base x :=
  IsLabelling.base_smul g x

theorem contMDiff_base : ContMDiff (𝓡 4) (𝓘(ℝ).prod (𝓡 3)) ∞ C.base := IsLabelling.contMDiff_base

theorem isLocalDiffeomorph_base : IsLocalDiffeomorph (𝓡 4) (𝓘(ℝ).prod (𝓡 3)) ∞ C.base :=
  IsLabelling.isLocalDiffeomorph_base

theorem mfderiv_base_frame (i : Fin 4) (x : C.piece) :
    mfderiv (𝓡 4) (𝓘(ℝ).prod (𝓡 3)) C.base x (C.piece.frame i x) =
      cylinderFrame C.frame i (C.base x) := IsLabelling.mfderiv_base_frame i x

/-- The points of the covering over one point are an orbit. -/
theorem base_eq_iff {x y : C.piece} : C.base x = C.base y ↔ ∃ g : Fin 2 → ℤˣ, g • x = y :=
  IsLabelling.base_eq_iff

theorem range_base : range C.base = C.part := IsLabelling.range_base

/-- The part of the covering over a compact set is compact. -/
theorem isCompact_preimage_base {K : Set (ℝ × C)} (hK : IsCompact K) (h : K ⊆ C.part) :
    IsCompact (C.base ⁻¹' K) := IsLabelling.isCompact_preimage_base hK h

end HoledCylinder

/-- **The twisted space `X` contains the cylinder with holes**: the orientation and the spin
structure are those of `X`, and up to a homotopy the complex structure of `X` turns the direction of
the time to that of `v`. -/
structure HoledCylinder.IsIn (C : HoledCylinder) (v : C → ℍ[ℝ]) (X : TwistedSpace)
    (j : C.piece → X.toPiece) : Prop where
  isPart : Piece.IsPart j
  carriesField : Piece.CarriesField j (fun x => v (C.base x).2) X.complexField

end FurtherProofs.PropertyP
