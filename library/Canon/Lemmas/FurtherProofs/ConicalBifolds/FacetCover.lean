/-
Double covers which are branched along the facets of a foam.
-/
import Canon.InstantonFloer.Webs.Foam
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RootChange

/-!
# Double covers branched along facets

Away from its seams a foam is a smooth surface with local equations.  The charts of its bifold are
the double covers which are branched along the surface: the equations have smooth roots there.

## Main definitions

* `FoamBifolds.IsCoverAt`: such double covers.
* `FoamBifolds.IsSurfaceAt`: points near which a set is a smooth surface.

## Main result

* `FoamBifolds.isCoverAt_of_isRootAt`: a root of one equation is enough.
-/

open scoped ContDiff Topology Manifold
open Set Filter InstantonWeb Manifold FurtherProofs.Orbifold

namespace FoamBifolds

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {S : Set SpaceTime} {ι : Type}
  {U : ι → Set SpaceTime} {f : ι → SpaceTime → ℂ} {c : N → SpaceTime} {x : N}

/-- Near the point `x` over `S` the map `c` is the double cover which is branched along `S`: the
equations `f i` have smooth roots. -/
def IsCoverAt (S : Set SpaceTime) (U : ι → Set SpaceTime) (f : ι → SpaceTime → ℂ)
    (c : N → SpaceTime) (x : N) : Prop :=
  c x ∈ S → ∀ i, c x ∈ U i → ∃ w, IsRootAt 𝓘(ℝ, N) 𝓘(ℝ, SpaceTime) c (f i) w x

/-- The point `p` of `S` has a neighbourhood in which `S` is a smooth surface. -/
def IsSurfaceAt (S : Set SpaceTime) (p : SpaceTime) : Prop :=
  ∃ f : SpaceTime → ℂ, (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q ∧ (f q = 0 ↔ q ∈ S)) ∧
    Function.Surjective (fderiv ℝ f p)

/-- A map is the branched double cover if one of the equations has a root. -/
theorem isCoverAt_of_isRootAt (h : IsEquationSystem 𝓘(ℝ, SpaceTime) S U f) {i : ι}
    (hi : c x ∈ U i) {w : N → ℂ} (hw : IsRootAt 𝓘(ℝ, N) 𝓘(ℝ, SpaceTime) c (f i) w x) :
    IsCoverAt S U f c x := fun _ _ hj =>
  hw.exists_of_isConformalAt (h.isConformalAt hj hi)

end FoamBifolds
