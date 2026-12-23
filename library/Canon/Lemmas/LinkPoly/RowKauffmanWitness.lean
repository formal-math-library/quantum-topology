/-
Row diagrams of the circle, of the curls and of the Hopf link, and the values that the rules of
Kauffman's invariant of regular isotopy force on their codes.
-/
import Canon.LinkPoly.Kauffman
import Canon.Lemmas.Diagram.SlicedPlanar
import Canon.Lemmas.LinkPoly.KauffmanPlanarForm

/-!
# Row diagrams for the Kauffman polynomial

Link diagrams cut into rows with one crossing, maximum or minimum in each row: the circle, the
circle with one curl of either sign, two circles, the Hopf link and the diagrams obtained from
these at one crossing.  Their codes `Diagram.Sliced.toPD` are computed, and the rules of
`LinkPoly.IsKauffmanLambda` are applied to them.

## Main results

* `LinkPoly.RowKauffmanWitness.codes`, `quadruple_curl`, `quadruple_hopf`: how the codes of
  these words are related.
* `LinkPoly.RowKauffmanWitness.lambda_values`: the values of a function with the rules of
  Kauffman's invariant of regular isotopy on these codes.
* `LinkPoly.RowKauffmanWitness.writhe_values`: the orientations of the words and their writhes.
-/

namespace LinkPoly

namespace RowKauffmanWitness

open Diagram Diagram.Sliced

/-- The circle: a maximum above a minimum. -/
def circle : List (List Elementary) := [[.max], [.min]]

/-- Two circles, one inside the other. -/
def nested : List (List Elementary) := [[.max], [.id, .max, .id], [.id, .min, .id], [.min]]

/-- The closure of one crossing `crossPos` of two strands: a circle with one curl. -/
def curlPos : List (List Elementary) :=
  [[.max], [.id, .max, .id], [.crossPos, .id, .id], [.id, .min, .id], [.min]]

/-- The closure of one crossing `crossNeg` of two strands. -/
def curlNeg : List (List Elementary) :=
  [[.max], [.id, .max, .id], [.crossNeg, .id, .id], [.id, .min, .id], [.min]]

/-- The word `curlPos` with the row of its crossing replaced by a minimum above a maximum: a
circle with two bends. -/
def capCup : List (List Elementary) :=
  [[.max], [.id, .max, .id], [.min, .id, .id], [.max, .id, .id], [.id, .min, .id], [.min]]

/-- A circle with a maximum and a minimum side by side, which cancel. -/
def zigzag : List (List Elementary) := [[.max], [.id, .id, .max], [.id, .min, .id], [.min]]

/-- The closure of two crossings `crossPos` of two strands: a diagram of the Hopf link. -/
def hopf : List (List Elementary) :=
  [[.max], [.id, .max, .id], [.crossPos, .id, .id], [.crossPos, .id, .id], [.id, .min, .id],
    [.min]]

/-- The word `hopf` with its first crossing changed. -/
def hopfMinus : List (List Elementary) :=
  [[.max], [.id, .max, .id], [.crossNeg, .id, .id], [.crossPos, .id, .id], [.id, .min, .id],
    [.min]]

/-- The word `hopf` with the row of its first crossing replaced by a minimum above a maximum. -/
def hopfInf : List (List Elementary) :=
  [[.max], [.id, .max, .id], [.min, .id, .id], [.max, .id, .id], [.crossPos, .id, .id],
    [.id, .min, .id], [.min]]

/-- An orientation of the circle. -/
def circleUp : List (List Bool) := [[], [true, false], []]

/-- The orientation of `curlPos` and of `curlNeg` in which both strands of the crossing point
upwards. -/
def curlUp : List (List Bool) :=
  [[], [true, false], [true, true, false, false], [true, true, false, false], [true, false], []]

/-- The orientation of `hopf` in which all strands of the crossings point upwards. -/
def hopfUp : List (List Bool) :=
  [[], [true, false], [true, true, false, false], [true, true, false, false],
    [true, true, false, false], [true, false], []]

/-- The orientation of `hopf` obtained from `hopfUp` by reversing the inner component. -/
def hopfMixed : List (List Bool) :=
  [[], [true, false], [true, false, true, false], [false, true, true, false],
    [true, false, true, false], [true, false], []]

/-- The codes of the words: the circle has no crossing and one component; `curlPos` is the circle
with a positive curl and `curlNeg`, `hopfInf` the circle with a negative curl; the codes of
`capCup` and of `zigzag` are that of the circle up to a relabelling; and `hopfMinus` is `nested`
after a second Reidemeister move. -/
theorem codes :
    (toPD circle).numCrossings = 0 ∧ (toPD circle).loops = 1 ∧
      PD.AddsCurl true (toPD circle) (toPD curlPos) ∧
      PD.AddsCurl false (toPD circle) (toPD curlNeg) ∧
      PD.AddsCurl false (toPD circle) (toPD hopfInf) ∧
      (toPD capCup).Iso (toPD circle) ∧ (toPD zigzag).Iso (toPD circle) ∧
      (toPD nested).IsOmega2 (toPD hopfMinus) := by
  rw [toPD_eq]
  decide

/-- The words `curlPos`, `curlNeg`, `nested` and `capCup` differ at one crossing as the two
crossings and the two smoothings: the row of the crossing is removed in `nested` and replaced by
a minimum above a maximum in `capCup`. -/
theorem quadruple_curl :
    ∃ c : (toPD curlPos).Crossing, (toPD curlNeg).Iso ((toPD curlPos).crossingChange c) ∧
      (toPD nested).Iso ((toPD curlPos).resolve c false) ∧
      (toPD capCup).Iso ((toPD curlPos).resolve c true) := by
  rw [toPD_eq]
  decide

/-- The words `hopf`, `hopfMinus`, `curlPos` and `hopfInf` differ at one crossing as the two
crossings and the two smoothings. -/
theorem quadruple_hopf :
    ∃ c : (toPD hopf).Crossing, (toPD hopfMinus).Iso ((toPD hopf).crossingChange c) ∧
      (toPD curlPos).Iso ((toPD hopf).resolve c false) ∧
      (toPD hopfInf).Iso ((toPD hopf).resolve c true) := by
  rw [toPD_eq]
  decide

/-- The values of a function with the rules of Kauffman's invariant of regular isotopy on the
codes of the words: `1` on the circle, also with two bends; `a` and `a⁻¹` on the curls; the
relation at the crossing of `curlPos` and at the first crossing of `hopf`; and the values of the
two diagrams that arise from `hopf` there. -/
theorem lambda_values {R : Type*} [CommRing R] {a : Rˣ} {z : R} {Λ : PD → R}
    (h : IsKauffmanLambda a z Λ) :
    Λ (toPD circle) = 1 ∧ Λ (toPD curlPos) = a ∧ Λ (toPD curlNeg) = ((a⁻¹ : Rˣ) : R) ∧
      Λ (toPD capCup) = 1 ∧ Λ (toPD zigzag) = 1 ∧
      Λ (toPD curlPos) + Λ (toPD curlNeg) = z * (Λ (toPD nested) + Λ (toPD capCup)) ∧
      Λ (toPD hopf) + Λ (toPD hopfMinus) = z * (Λ (toPD curlPos) + Λ (toPD hopfInf)) ∧
      Λ (toPD hopfMinus) = Λ (toPD nested) ∧ Λ (toPD hopfInf) = ((a⁻¹ : Rˣ) : R) := by
  obtain ⟨c0, c1, cp, cn, ci, ecc, ez, e2⟩ := codes
  have h := isKauffmanLambda_iff.1 h
  have hU : Λ (toPD circle) = 1 := h.2.1 _ c0 c1
  refine ⟨hU, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.2.2.1 _ _ cp, hU, mul_one]
  · rw [h.2.2.2.1 _ _ cn, hU, mul_one]
  · rw [h.1 _ _ (Or.inl ecc), hU]
  · rw [h.1 _ _ (Or.inl ez), hU]
  · obtain ⟨c, em, e0, ei⟩ := quadruple_curl
    rw [h.1 _ _ (Or.inl em), h.1 _ _ (Or.inl e0), h.1 _ _ (Or.inl ei)]
    exact h.2.2.2.2 _ _ _ _ ⟨c, rfl, rfl, rfl⟩
  · obtain ⟨c, em, e0, ei⟩ := quadruple_hopf
    rw [h.1 (toPD hopfMinus) _ (Or.inl em), h.1 (toPD curlPos) _ (Or.inl e0),
      h.1 (toPD hopfInf) _ (Or.inl ei)]
    exact h.2.2.2.2 _ _ _ _ ⟨c, rfl, rfl, rfl⟩
  · exact (h.1 _ _ (Or.inr (Or.inl e2))).symm
  · rw [h.2.2.2.1 _ _ ci, hU, mul_one]

/-- The lists `circleUp`, `curlUp`, `hopfUp` and `hopfMixed` are orientations of the words, and
the writhes are `0` for the circle, `1` and `-1` for the two curls, and `2` and `-2` for the
two orientations of the Hopf link diagram. -/
theorem writhe_values :
    IsOrientation circle circleUp ∧ IsOrientation curlPos curlUp ∧ IsOrientation curlNeg curlUp ∧
      IsOrientation hopf hopfUp ∧ IsOrientation hopf hopfMixed ∧
      writhe circle circleUp = 0 ∧ writhe curlPos curlUp = 1 ∧ writhe curlNeg curlUp = -1 ∧
      writhe hopf hopfUp = 2 ∧ writhe hopf hopfMixed = -2 := by
  decide

end RowKauffmanWitness

end LinkPoly
