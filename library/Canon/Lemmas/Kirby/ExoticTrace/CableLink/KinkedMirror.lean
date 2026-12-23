/-
The mirror of the code of `J(2, -3)` with six positive curls.
-/
import Canon.Lemmas.Diagram.ConnectSumKink
import Canon.Lemmas.Kirby.ExoticTrace.CableLink.MirrorDiagram
import Canon.Lemmas.Knot.FiveTwoOrientation

/-!
# The kinked mirror diagram

The mirror of the diagram of `J(2, -3)` has five negative crossings.  With six positive curls on
one arc it has writhe `1` and is still a diagram of the mirror image.

## Main definitions and results

* `Kirby.ExoticTrace.kinkedMirror`: the code with a given number of curls.
* `Kirby.ExoticTrace.exists_isDiagramOfSphere_kinkedMirror`: it is a diagram of the mirror.
-/

open scoped Manifold ContDiff

namespace Kirby.ExoticTrace

open Diagram

/-- The mirror of the code of `J(2, -3)` with `j` positive curls on one arc, and an end of that
arc. -/
def kinkedMirror : ℕ → Σ P : PD, P.Dart
  | 0 => ⟨(twoBridge [2, 3]).mirror, ((0 : Fin 5), 0)⟩
  | j + 1 => ⟨(kinkedMirror j).1.connectSum (kinkedMirror j).2 (Example.kinkCode true)
      ((0 : Fin 1), 0),
      PD.sumInl (kinkedMirror j).2 ((0 : Fin 1), (0 : ZMod 4)) (kinkedMirror j).2⟩

/-- The writhe of a connected sum is the sum of the writhes. -/
theorem writhe_connectSum {D E : PD} {a : D.Dart} {b : E.Dart} (o : D.Orientation)
    (oE : E.Orientation) (h : o.out a = oE.out b) :
    (D.connectSum a E b).writhe (o.connectSum oE h) = D.writhe o + E.writhe oE := by
  show (∑ c : Fin (D.numCrossings + E.numCrossings),
    (D.connectSum a E b).sign (o.connectSum oE h) c) = _
  refine (Fin.sum_univ_add _).trans (congrArg₂ (· + ·) ?_ ?_) <;>
    refine Finset.sum_congr rfl fun c _ => ?_ <;>
      simp [PD.sign, PD.oddOver, PD.connectSum, PD.Orientation.connectSum, PD.sumDart]

/-- The kinked mirror code is, with some directions, a diagram of the mirror image of every knot
`J(2, -3)`, and every direction gives it writhe `j - 5`. -/
theorem exists_isDiagramOfSphere_kinkedMirror
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Knot.IsDoubleTwist 2 (-3) K) : ∀ j : ℕ,
    ∃ o : (kinkedMirror j).1.Orientation,
      (kinkedMirror j).1.IsDiagramOfSphere o K.sphereMirror ∧
        (kinkedMirror j).1.writhe o = (j : ℤ) - 5
  | 0 => by
    have e : Knot.doubleTwistDiagram 2 (-3) = twoBridge [2, 3] := rfl
    have hex := exists_isDiagramOfSphere_mirror_fiveTwo hK
    rw [e] at hex
    obtain ⟨o, ho⟩ := hex
    refine ⟨o, ho, ?_⟩
    have h1 := ho.numComponents_eq
    rw [show (kinkedMirror 0).1.writhe o =
      (twoBridge [2, 3]).mirror.writhe ⟨Knot.fiveTwoOrientation.out,
        Knot.fiveTwoOrientation.out_edge, Knot.fiveTwoOrientation.out_opp,
        Knot.fiveTwoOrientation.loopDir⟩ from
      Finset.sum_congr rfl fun c _ => PD.sign_eq_of_numComponents_eq_one _ h1 _ _ c]
    decide +kernel
  | j + 1 => by
    obtain ⟨o, ⟨L, hKL, hL⟩, hw⟩ := exists_isDiagramOfSphere_kinkedMirror hK j
    obtain ⟨oK, hoK, hwK⟩ : ∃ oK : (Example.kinkCode true).Orientation,
        o.out (kinkedMirror j).2 = oK.out ((0 : Fin 1), 0) ∧
          (Example.kinkCode true).writhe oK = 1 := by
      cases o.out (kinkedMirror j).2
      · exact ⟨Example.kinkCodeOrientation true, rfl, by decide⟩
      · exact ⟨⟨fun d => !(Example.kinkCodeOrientation true).out d, by decide, by decide,
          fun _ => true⟩, rfl, by decide⟩
    refine ⟨o.connectSum oK hoK, ⟨L, hKL, ?_⟩, ?_⟩
    · exact hL.of_erasesCarrying_curl (PD.edge_connectSum_kink (Or.inl rfl))
        (PD.erasesCarrying_connectSum_kink (Or.inl rfl) o oK hoK)
    · show ((kinkedMirror j).1.connectSum (kinkedMirror j).2 _ _).writhe _ = _
      rw [writhe_connectSum, hw, hwK]
      push_cast
      ring

end Kirby.ExoticTrace
