/-
Flips as mutations: the step used for transformations of feeds is the official one.
-/
import Canon.Lemmas.FurtherTheory.PtolemyTransport
import Canon.Published3.Cluster.FlipMutation

/-!
# The steps of feeds along flips

`FurtherTheory.forwardStep` sends a flip or relabelling of an ideal triangulation to a formal
composite of moves of feeds with one letter. The letter is the move of feeds that the flip or
relabelling has under `Published3.flipMutation`.

## Main statements

* `Published3.Links.FlipMutation.forwardStep_eq`: the steps agree.
* `Published3.Links.FlipMutation.forwardPath_eq`: so do the composites of steps.
-/

noncomputable section

open CategoryTheory Cluster FareySet FareySet.IdealTriangulation

namespace Published3.Links.FlipMutation

universe u

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type u} [Finite ι]

/-- The step of feeds along a flip or relabelling is the composite with one letter, the mutation or
isomorphism of feeds given by the flip or relabelling. -/
theorem forwardStep_eq {T T' : FareySet.IdealTriangulation G p cusp ι} (e : PtolemyStep T T') :
    FurtherTheory.forwardStep e =
      (Paths.of IndexedFeed.{u}).map ((flipMutation p cusp).map (X := T) (Y := T') e) := by
  rcases e with k | σ <;> rfl

/-- The transformation of feeds along a composite of flips and relabellings is the image of this
composite. -/
theorem forwardPath_eq {T T' : FareySet.IdealTriangulation G p cusp ι} (c : Quiver.Path T T') :
    FurtherTheory.forwardPath c = (flipMutation p cusp).mapPath c := by
  induction c with
  | nil => rfl
  | cons c e ih =>
    rw [FurtherTheory.forwardPath, ih, forwardStep_eq]
    rfl

end Published3.Links.FlipMutation
