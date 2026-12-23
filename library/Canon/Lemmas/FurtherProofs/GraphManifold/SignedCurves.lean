/-
Curves in the punctured torus with local systems and signed multiplicities.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Words
import Canon.Lemmas.BorderedFloer.CurvePairing.Invariance
import Canon.Lemmas.BorderedFloer.CurvePairing.Reflection
import Canon.Lemmas.FurtherProofs.GraphManifold.WordMultiplicity

/-!
# Signed curves

The type D structure of a bordered manifold is given by closed curves in the punctured torus with
local systems, here by reduced words in the four directions.  With the parity of the generators
every curve has a signed multiplicity, at most the rank of its local system.

## Main definitions

* `FurtherProofs.GraphManifold.SignedCurves`: the words with local systems and multiplicities.
* `FurtherProofs.GraphManifold.SignedCurves.reflect`: the curves seen from the other side.
* `FurtherProofs.GraphManifold.SignedCurves.intersection`: the dimension of the morphisms.
* `FurtherProofs.GraphManifold.SignedCurves.cross`: the signed number of intersections.

## Main results

* `FurtherProofs.GraphManifold.SignedCurves.finrank_homology_eq`: the morphisms of the structures.
-/

noncomputable section

namespace FurtherProofs.GraphManifold

open BorderedFloer BorderedFloer.CurveUniqueness BorderedFloer.CurvePairing

/-- **Curves with signed multiplicities**: reduced words in the four directions, none of them a
power, a rotation of another or of a reversed one, with local systems over the field of two elements
and multiplicities.  The classes of all of them are parallel. -/
structure SignedCurves where
  /-- The number of curves. -/
  card : ℕ
  /-- The numbers of letters of the words, less one. -/
  length : Fin card → ℕ
  /-- The words of the curves. -/
  word : ∀ c, Fin (length c + 1) → ZMod 4
  isReducedWord : ∀ c, IsReducedWord (word c)
  isSimpleFamily : IsSimpleFamily word
  /-- The ranks of the local systems. -/
  rank : Fin card → ℕ
  rank_pos : ∀ c, 0 < rank c
  /-- The local systems. -/
  system : ∀ c, GL (Fin (rank c)) (ZMod 2)
  /-- The signed multiplicities. -/
  mult : Fin card → ℤ
  abs_mult_le : ∀ c, |mult c| ≤ rank c
  exists_parallel : ∃ a : Fin 2 → ℚ, a ≠ 0 ∧
    ∀ c, a 0 * letterSum (word c) 1 + a 1 * letterSum (word c) 2 = 0

/-- The reflection exchanges the two numbers of letters of a word. -/
theorem letterSum_three_sub {k : ℕ} (w : Fin (k + 1) → ZMod 4) :
    letterSum (fun i => 3 - w i) 1 = letterSum w 2 ∧
      letterSum (fun i => 3 - w i) 2 = letterSum w 1 := by
  have h : ∀ a : ZMod 4, (3 - a = 1 ↔ a = 2) ∧ (3 - a = 1 + 2 ↔ a = 2 + 2) ∧
      (3 - a = 2 ↔ a = 1) ∧ (3 - a = 2 + 2 ↔ a = 1 + 2) := by decide
  simp only [letterSum, h, and_self]

namespace SignedCurves

/-- The type D structure of the curves. -/
abbrev typeD (W : SignedCurves) :
    TypeD ((c : Fin W.card) × (Fin (W.length c + 1) × Fin (W.rank c))) :=
  wordTypeD W.word W.isReducedWord W.system

/-- The curves seen from the other side of the torus, with the axes exchanged. -/
def reflect (W : SignedCurves) : SignedCurves where
  card := W.card
  length := W.length
  word c i := 3 - W.word c i
  isReducedWord c := isReducedWord_three_sub (W.isReducedWord c)
  isSimpleFamily := by
    have h : ∀ a b : ZMod 4, (3 - a = 3 - b ↔ a = b) ∧ (3 - a = 3 - b + 2 ↔ a = b + 2) := by decide
    simpa only [IsSimpleFamily, h] using W.isSimpleFamily
  rank := W.rank
  rank_pos := W.rank_pos
  system c := transposeUnit (W.system c)⁻¹
  mult := W.mult
  abs_mult_le := W.abs_mult_le
  exists_parallel := by
    obtain ⟨a, ha, h⟩ := W.exists_parallel
    refine ⟨![a 1, a 0], fun h0 => ha ?_, fun c => ?_⟩
    · ext i
      fin_cases i
      · exact congrFun h0 1
      · exact congrFun h0 0
    · rw [(letterSum_three_sub (W.word c)).1, (letterSum_three_sub (W.word c)).2]
      simpa [add_comm] using h c

/-- The number of intersections of two families of curves: the dimension of the homology of the
morphisms between their type D structures. -/
def intersection (W W' : SignedCurves) : ℕ :=
  ∑ c, ∑ d, Module.finrank (ZMod 2) (homology (morphismDiff
    (wordPiece (W.isReducedWord c) (W.system c)) (wordPiece (W'.isReducedWord d) (W'.system d))))

/-- The signed number of intersections of two families of curves. -/
def cross (W W' : SignedCurves) : ℤ :=
  ∑ c, ∑ d, W.mult c * W'.mult d * (letterSum (W.word c) 2 * letterSum (W'.word d) 1 -
    letterSum (W.word c) 1 * letterSum (W'.word d) 2)

/-- The morphisms between the type D structures of two families of curves. -/
theorem finrank_homology_eq (W W' : SignedCurves) :
    Module.finrank (ZMod 2) (homology (morphismDiff W.typeD W'.typeD)) = W.intersection W' :=
  (finrank_morphismHomology_blocks W.typeD (fun c => wordPiece (W.isReducedWord c) (W.system c))
    W'.typeD (fun d => wordPiece (W'.isReducedWord d) (W'.system d)) (fun _ => rfl) (fun _ => rfl)
    rfl rfl).trans (Fintype.sum_prod_type _)

end SignedCurves

end FurtherProofs.GraphManifold
