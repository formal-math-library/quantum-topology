import Canon.LinkPoly.FoamEvaluation.Homology

/-!
# The grading of the complex of a link diagram and the writhe

Morrison, Walker and Wedrich put the oriented resolution of a crossing in the degree `0` and the
resolution with a thick edge in the degree `1` or `-1`, the sign of the crossing. They remark that
the conventions of Khovanov and Rozansky, which the complex here follows, differ from this by
`(N - 1) w`, where `w` is the writhe.

## Main results

* `GlFoam.DrawnDiagram.complex_snd_add_writhe`: the two gradings of the complex.
-/

namespace GlFoam.DrawnDiagram

variable {D : DrawnDiagram} (N : ℕ)

/-- The power of `q` of a choice of resolutions of an uncoloured diagram: `(N - 1) w` and the signs
of the crossings with a thick edge. -/
theorem stateShift_eq_writhe (hD : D.IsUncoloured) (r : D.State) :
    D.stateShift N r = ((N : ℤ) - 1) * ∑ c, D.crossingSign c +
      ∑ c, D.crossingSign c * (r c : ℕ) := by
  have hb : ∀ c, D.baseShift N c = (N : ℤ) - 1 := fun c => by
    simp [baseShift, leftColour, rightColour, hD _]
  simp only [stateShift, hb, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

set_option maxSynthPendingDepth 3 in
/-- **The grading of Morrison, Walker and Wedrich**: the piece of degree `j + (N - 1) w` of the
complex of an uncoloured diagram of writhe `w` has, at each choice of resolutions, the foams of
degree `j` moved up by `1` for every thick edge at a positive crossing and down by `1` for every
thick edge at a negative one. -/
theorem complex_snd_add_writhe (k : Type) [CommRing k] (hD : D.IsUncoloured) (i j : ℤ) :
    (D.complex N k).2 i (j + ((N : ℤ) - 1) * ∑ c, D.crossingSign c) =
      Submodule.pi Set.univ fun r : {r : D.State // D.stateDegree r = i} =>
        StateSpace.part N k (D.resolution r.1) (j - ∑ c, D.crossingSign c * (r.1 c : ℕ)) := by
  refine congrArg (Submodule.pi Set.univ) (funext fun r => ?_)
  refine congrArg (StateSpace.part N k (D.resolution r.1)) ?_
  rw [stateShift_eq_writhe N hD]
  ring

end GlFoam.DrawnDiagram
