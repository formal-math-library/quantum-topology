/-
Isotopy of stated tangles, for framed curves and for tangles of a surface.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.ClassEquiv
import Canon.Lemmas.Links2.Proofs.StatedTangle.EmptyTangle

/-!
# Isotopy of stated tangles

A smooth family of stated tangles of framed curves leads from one to another exactly when a smooth
isotopy of tangles of the surface leads between the bands which they represent. Hence the two
parts of the library have the same isotopy relation and the same isotopy classes, with the class of the empty
tangle on either side.

## Main results

* `Published2.Links.StatedTangle.Represents.isotopyStep_iff`: one smooth family.
* `Published2.Links.StatedTangle.Represents.isIsotopic_iff_isIsotopic`: isotopy.
* `Published2.Links.StatedTangle.surfaceClassEquiv`: the bijection of the isotopy classes.
-/

noncomputable section

open Set Canon Canon.Skein Skein Skein.MarkedBridge
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F)
  {α β : Canon.Skein.StatedTangle F} {T T' : SurfaceTangle (𝓡∂ 2) F ℤˣ}

include o

/-- **One step of isotopy** of stated tangles is a smooth isotopy of the bands. -/
theorem Represents.isotopyStep_iff (h : Represents α T) (h' : Represents β T') :
    α.IsotopyStep β ↔ SurfaceTangle.IsotopyStep T T' :=
  statedStep_equivalence.eqvGen_iff.symm.trans (h.isIsotopic_iff o h')

/-- **Isotopy** of stated tangles is isotopy of the bands. -/
theorem Represents.isIsotopic_iff_isIsotopic (h : Represents α T) (h' : Represents β T') :
    α.IsIsotopic β ↔ SurfaceTangle.IsIsotopic T T' :=
  (h.isIsotopic_iff o h').trans KRel.isotopicB_equivalence.eqvGen_iff.symm

/-- The setoid of isotopic stated tangles relates those with isotopic bands. -/
theorem Represents.isotopySetoid_iff (h : Represents α T) (h' : Represents β T') :
    (Canon.Skein.StatedTangle.isotopySetoid F) α β ↔ SurfaceTangle.IsIsotopic T T' :=
  h.isIsotopic_iff_isIsotopic o h'

/-- **The isotopy classes** of stated tangles of framed curves are those of the stated tangles of
the surface. -/
def surfaceClassEquiv : TangleClass F ≃ SurfaceTangle.IsotopyClass (𝓡∂ 2) F ℤˣ :=
  classEquiv o

/-- **The class of a stated tangle** corresponds to the class of the bands that it represents. -/
theorem surfaceClassEquiv_mk_eq_mk_iff :
    surfaceClassEquiv o (.mk α) = .mk T ↔ Represents α T :=
  classEquiv_mk_eq_iff o

/-- **The empty stated tangle** has the class of the empty tangle of the surface. -/
theorem surfaceClassEquiv_mk_empty :
    surfaceClassEquiv o (.mk (Canon.Skein.StatedTangle.empty F)) =
      .mk (SurfaceTangle.empty (𝓡∂ 2) F ℤˣ) :=
  (surfaceClassEquiv_mk_eq_mk_iff o).2
    ((isEmptyTangle_iff_represents_empty (Canon.Skein.StatedTangle.empty F)).1 ⟨rfl, rfl⟩)

end Published2.Links.StatedTangle
