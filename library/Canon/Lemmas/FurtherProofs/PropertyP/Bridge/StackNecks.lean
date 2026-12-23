/-
Slices of cylinders with holes, and necks which close up such cylinders.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PolarNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Number

/-!
# Necks and cylinders with holes

A twisted space contains a cylinder with holes over the product of a surface and a circle.  A neck
around the surface may be a slice after the holes, or it may close up the cylinder.

## Main definitions

* `FurtherProofs.PropertyP.SurfaceNeck.IsLateSlice`: a slice after the holes.
* `FurtherProofs.PropertyP.SurfaceNeck.IsClosing`: a neck which closes up the cylinder.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.SurfaceNeck

/-- The piece without the middle of a neck depends only on the middle. -/
theorem isConnected_cut_congr {K K' : SurfaceNeck} {W : Piece (Fin 2 → ℤˣ) pairTwist}
    {c : K.piece → W} {c' : K'.piece → W} (hc : Piece.IsPart c) (hc' : Piece.IsPart c')
    (h : c '' {x | ‖K.plane x‖ = 1} = c' '' {x | ‖K'.plane x‖ = 1})
    (hcc : (K.cut hc).IsConnected) : (K'.cut hc').IsConnected := by
  have h1 : K.outside hc = K'.outside hc' := Opens.ext (congrArg compl h)
  have h2 {U V : Opens W} (hUV : U = V) {hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U}
      {hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V} (h : (W.restrict U hU).IsConnected) :
      (W.restrict V hV).IsConnected := by
    subst hUV
    exact h
  exact h2 h1 hcc

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] (K : SurfaceNeck) (J : K × ℝ → N)
  {a b : N → ℂ} {L : List (ℝ × (N → ℂ))} {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (v : N → ℍ[ℝ])
  (H : IsStack a b L) {X : TwistedSpace} (j : (H.cylinder hf).piece → X.toPiece)
  (k : K.piece → (X.relabel swapSigns).toPiece)

/-- The neck `k` is the slice at the time `s` of a cylinder with earlier holes.  It does not
separate the space, and a number with copies of the surface in the neck is not zero. -/
structure IsLateSlice (s ε : ℝ) : Prop where
  isConnected : X.IsConnected
  isIn : (H.cylinder hf).IsIn v X j
  isIn_neck : K.IsIn (X.relabel swapSigns) k
  isConnected_cut : (K.cut isIn_neck.isPart).IsConnected
  isPolar : K.IsPolar J (H.cylinder hf).base j k univ s ε
  nonneg : 0 ≤ s
  pos : 0 < ε
  add_le : s + ε ≤ 1
  hole_le : ∀ h ∈ L, h.1 ≤ s - ε
  exists_number_ne_zero : ∃ m, number (X.relabel swapSigns) (K.places isIn_neck.isPart (m + 1)) ≠ 0

/-- The neck `k` closes up a cylinder with holes: its inner half is a slice after the holes, and its
outer half is a slice before them.  It does not separate the space, and a number with copies of the
surface in the neck is not zero. -/
structure IsClosing (c : ℝ) : Prop where
  isConnected : X.IsConnected
  isIn : (H.cylinder hf).IsIn v X j
  isIn_neck : K.IsIn (X.relabel swapSigns) k
  isConnected_cut : (K.cut isIn_neck.isPart).IsConnected
  isPolar_inner : K.IsPolar J (H.cylinder hf).base j k (Iio 1) 1 c
  isPolar_outer : K.IsPolar J (H.cylinder hf).base j k (Ioi 1) (-1) c
  notMem {x : K.piece} : ‖K.plane x‖ = 1 → k x ∉ range j
  mem_Ioc : c ∈ Ioc 0 1
  hole_le : ∀ h ∈ L, h.1 ≤ 1 - c
  exists_number_ne_zero : ∃ m, number (X.relabel swapSigns) (K.places isIn_neck.isPart (m + 1)) ≠ 0

end FurtherProofs.PropertyP.SurfaceNeck
