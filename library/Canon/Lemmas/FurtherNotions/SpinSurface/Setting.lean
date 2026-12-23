/-
The closed surface of a sublink in a 2-handlebody and the spin structures of its complement.
-/
import Canon.Kirby.SurgeryMeridian
import Canon.Kirby.TwoHandlebody
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Manifold.OrientedBoundary

/-!
# The surface of a sublink in a 2-handlebody

Let `W` be the 2-handlebody of a framed link `L` in the 3-sphere and `C` a sublink of `L`.  The
cores of the handles attached along `C`, capped off with a surface in the 4-ball bounded by `C`,
make a closed surface `F_C` in `W`.  When `C` is characteristic, the complement `W ∖ F_C` has
exactly one spin structure that extends across no component of `F_C`.  This file has the words for
this statement.

## Main definitions

* `FurtherNotions.SpinSurface.IsCappingSurface L C S`: the surface `S` in the ball is bounded by `C`.
* `FurtherNotions.SpinSurface.closedSurface g η C S`: the surface `F_C`.
* `FurtherNotions.SpinSurface.IsBoundaryMap o oW T g b j`: the map `j` identifies the result of surgery
  on `L` with the boundary of the 2-handlebody.
* `FurtherNotions.SpinSurface.ExtendsAcross s K`: a spin structure of an open set extends over `K`.
* `FurtherNotions.SpinSurface.IsSpinCharacterization s F`: the spin structure `s` of the complement of
  `F` extends across no component of `F`.
-/

open scoped Manifold ContDiff
open Metric Manifold TopologicalSpace

noncomputable section

namespace FurtherNotions.SpinSurface

variable {m : ℕ}

/-- The subset `S` of `ℝ⁴` is a compact smooth surface in the closed unit ball, properly embedded
and transverse to the sphere, which is bounded by the components of the link `L` in `C`. -/
structure IsCappingSurface (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (C : Finset (Fin m)) (S : Set (EuclideanSpace ℝ (Fin 4))) : Prop where
  /-- The surface is compact. -/
  isCompact : IsCompact S
  /-- Every point of the surface has a chart of `ℝ⁴` adapted to the ball and to the surface. -/
  exists_chart : ∀ p ∈ S,
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0}
  /-- The surface meets the sphere in the sublink. -/
  inter_sphere : S ∩ sphere 0 1 =
    ⋃ i ∈ C, Set.range fun t => (L i t : EuclideanSpace ℝ (Fin 4))

variable {W : Type} [TopologicalSpace W]

/-- The closed surface `F_C`: the cores `η i (D² × 0)` of the handles attached along `C`, capped
off with the surface `g S` in the image of the ball. -/
def closedSurface (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin m → ℂ × ℂ → W) (C : Finset (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin 4))) : Set W :=
  g '' S ∪ ⋃ i ∈ C, (fun w => η i (w, 0)) '' closedBall (0 : ℂ) 1

variable [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) 1 W]
  {oW : Manifold.Orientation (𝓡∂ 4) W}

/-- The map `j` identifies the manifold `(M, o)`, given by surgery on the link of the tube `T`, with
the oriented boundary of the 2-handlebody `(W, oW)`: on the 3-sphere, off the tubes of radius `2`,
the inclusion `g` of the exterior in `M` followed by `j` is the map `b` of the 0-handle. -/
structure IsBoundaryMap {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] (o : Manifold.Orientation (𝓡 3) M)
    (oW : Manifold.Orientation (𝓡∂ 4) W)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (b : EuclideanSpace ℝ (Fin 4) → W)
    (j : M → W) : Prop where
  /-- The manifold is the oriented boundary. -/
  isBoundary : o.IsBoundary j oW
  /-- On the exterior of the link the identification is the inclusion of the sphere. -/
  apply_eq : ∀ x, (∀ i, x ∉ T i '' Set.univ ×ˢ ball 0 2) → j (g x) = b x

/-- The spin structure `s` of the open set `U` **extends across** `K`: the union `U ∪ K` is open
and has a spin structure whose restriction to `U` is `s`. -/
def ExtendsAcross {U : Opens W} [ConnectedSpace U]
    {q : OrientedFrameBundle (oW.restrictOpens U)} (s : SpinStructureB (oW.restrictOpens U) q)
    (K : Set W) : Prop :=
  ∃ (V : Opens W) (_ : (V : Set W) = (U : Set W) ∪ K) (h : U ≤ V) (_ : ConnectedSpace V)
    (r : OrientedFrameBundle (oW.restrictOpens V)) (t : SpinStructureB (oW.restrictOpens V) r),
    GeneralisedSpinStructure.IsPullback (c := (-1 : ℤˣ)) s (fun x : U => (⟨x, h x.2⟩ : V)) t

/-- The spin structure `s` of the complement of the surface `F` is a **spin characterization** of
`F`: it extends across no component of `F`. -/
def IsSpinCharacterization {U : Opens W} [ConnectedSpace U]
    {q : OrientedFrameBundle (oW.restrictOpens U)} (s : SpinStructureB (oW.restrictOpens U) q)
    (F : Set W) : Prop :=
  (U : Set W) = Fᶜ ∧ ∀ x ∈ F, ¬ ExtendsAcross s (connectedComponentIn F x)

end FurtherNotions.SpinSurface

end
