/-
Curls on the diagram of a knot of the sphere.
-/
import Canon.Knot.DoubleTwist
import Canon.Lemmas.Diagram.CurlDiagramOf
import Canon.Lemmas.LinkPoly.MortonCromwell.MirrorDiagram

/-!
# Curls on knot diagrams in the sphere

A code that erases at a curl to a diagram of a knot of the 3-sphere is, with some directions, a
diagram of that knot.  Together with the mirror code this gives diagrams of the mirror image with
any number of curls.

## Main results

* `Kirby.ExoticTrace.exists_isDiagramOfSphere_of_curl`: one curl.
* `Kirby.ExoticTrace.exists_isDiagramOfSphere_mirror_fiveTwo`: the five crossing diagram.
-/

open scoped Manifold ContDiff

namespace Kirby.ExoticTrace

open Diagram

/-- A code that erases at a curl to the code of a knot of the sphere is, with some directions, a
code of the same knot. -/
theorem exists_isDiagramOfSphere_of_curl {P Q : PD}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hP : ∃ o : P.Orientation, P.IsDiagramOfSphere o K) {d : Q.Dart} (hd : Q.edge d = Q.rot d)
    {f : P.Crossing → Q.Crossing} {r : P.Crossing → ZMod 4} (hE : Q.ErasesVia [d.1] P f r) :
    ∃ o' : Q.Orientation, Q.IsDiagramOfSphere o' K := by
  obtain ⟨o, hP⟩ := hP
  have h1 := hP.numComponents_eq
  obtain ⟨L, hKL, hL⟩ := hP
  obtain ⟨q⟩ := PD.nonempty_orientation Q
  obtain ⟨p, hp⟩ := hE.exists_orientation q
  rcases P.out_eq_or_ne_of_numComponents_eq_one h1 o p with e | e
  · exact ⟨q, L, hKL, hL.of_erasesCarrying_curl hd
      ⟨f, r, hE, fun x i => (hp x i).trans (e (x, i)).symm⟩⟩
  · obtain ⟨q', hq'⟩ := q.exists_reverse
    refine ⟨q', L, hKL, hL.of_erasesCarrying_curl hd ⟨f, r, hE, fun x i => ?_⟩⟩
    rw [hq', hp]
    have he := e (x, i)
    revert he
    cases o.out (x, i) <;> cases p.out (x, i) <;> simp

/-- The mirror of the code of `J(2, -3)` is, with some directions, a diagram of the mirror image
of every such knot. -/
theorem exists_isDiagramOfSphere_mirror_fiveTwo
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Knot.IsDoubleTwist 2 (-3) K) :
    ∃ o : (Knot.doubleTwistDiagram 2 (-3)).mirror.Orientation,
      (Knot.doubleTwistDiagram 2 (-3)).mirror.IsDiagramOfSphere o K.sphereMirror := by
  obtain ⟨o, ho⟩ := hK
  exact ⟨_, LinkPoly.MortonCromwell.isDiagramOfSphere_mirror ho⟩

end Kirby.ExoticTrace
