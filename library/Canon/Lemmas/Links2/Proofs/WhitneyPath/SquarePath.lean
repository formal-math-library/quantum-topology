/-
The path of arcs of a Whitney disk read through a map of the square to the disk.
-/
import Canon.Lemmas.FloerAnalysis.CPT.StripArcs
import Canon.Published2.WhitneyPath

/-!
# Whitney disks read through a map of the square

A map of the square to the disk with the right values on the edges turns a Whitney disk into a path
of arcs.  For the horizontal chords this is the Whitney disk viewed as a path, and for every other
map it is a path homotopic to it, but not the same one for all disks.

## Main results

* `Published2.Links.WhitneyPath.homotopic_ofDisk`: the two paths are homotopic.
* `Published2.Links.WhitneyPath.forall_squarePath_eq_iff`: they agree for all disks exactly when
  the map is that of the chords.
-/

open Metric HeegaardFloer FloerAnalysis.CPT
open scoped unitInterval

namespace Published2.Links.WhitneyPath

variable {F : C(I × I, closedBall (0 : ℂ) 1)}

/-- **The choice of the map of the square.**  A Whitney disk read through any map of the square is
a path of arcs homotopic to the disk viewed as a path. -/
theorem homotopic_ofDisk {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x y : X}
    {hx : x ∈ Tα ∩ Tβ} {hy : y ∈ Tα ∩ Tβ} (hF : IsSquareMap F)
    (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u}) :
    (squarePath (hx := hx) (hy := hy) hF u).Homotopic (Published2.WhitneyPath.ofDisk hx hy u) :=
  homotopic_squarePath hF isSquareMap_strip u

/-- **The map of the chords.**  A map of the square reads every Whitney disk as the disk viewed as
a path exactly when it is the map of the horizontal chords. -/
theorem forall_squarePath_eq_iff (hF : IsSquareMap F) :
    (∀ (X : Type) [TopologicalSpace X] (Tα Tβ : Set X) (x y : X) (hx : x ∈ Tα ∩ Tβ)
      (hy : y ∈ Tα ∩ Tβ) (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u}),
        squarePath hF u = Published2.WhitneyPath.ofDisk hx hy u) ↔ F = WhitneyPath.strip := by
  refine ⟨fun h => ?_, ?_⟩
  · have hi : (-Complex.I) ∈ closedBall (0 : ℂ) 1 := by simp
    have hi' : Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
    -- the disk itself, between the two halves of its boundary
    have hu : IsWhitneyDisk {z : closedBall (0 : ℂ) 1 | 0 ≤ (z : ℂ).re}
        {z : closedBall (0 : ℂ) 1 | (z : ℂ).re ≤ 0} ⟨_, hi⟩ ⟨_, hi'⟩ (ContinuousMap.id _) :=
      ⟨fun z hz => Subtype.ext hz, fun z hz => Subtype.ext hz, fun z _ hz => hz,
        fun z _ hz => hz⟩
    have key := h _ _ _ _ _ ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ ⟨_, hu⟩
    ext ⟨t, s⟩ : 1
    exact DFunLike.congr_fun (congrArg Subtype.val (DFunLike.congr_fun key t)) s
  · rintro rfl X _ Tα Tβ x y hx hy u
    rfl

end Published2.Links.WhitneyPath
