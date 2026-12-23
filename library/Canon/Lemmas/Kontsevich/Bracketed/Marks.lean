import Canon.FiniteTypeFoundations.QTangleIntegral.Integral
import Canon.Lemmas.Jacobi.Forest.StarDefs
import Canon.Lemmas.Kontsevich.Bracketed.GapSeries
import Canon.Lemmas.Kontsevich.Bracketed.RegionLabelling
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Marks on the short strands of a q-tangle diagram

A strand `*` runs beside a q-tangle diagram on the strings `Fin m`.  A word in the short strands
stands for the chords from the upper ends of these short strands to `*`, met along `*` in this
order; together with the chords of all levels it gives a Jacobi diagram on the strings and `*`.
Series of words are taken modulo the two-sided ideal of those that give combinations of diagrams
with a cycle or with a component with two legs on `*`, wherever they stand in a word.

## Main definitions

* `FiniteTypeFoundations.QTangleDecomposition.markValue`: the value of a series of words.
* `FiniteTypeFoundations.QTangleDecomposition.markIdeal`: the ideal.
* `FiniteTypeFoundations.QTangleDecomposition.MarkRing`: the ring of series of words modulo this ideal.
* `FiniteTypeFoundations.QTangleDecomposition.letter`: the short strand at a place of a cut.
-/

open StrandChord Jacobi Jacobi.Forest Kontsevich

noncomputable section

namespace FiniteTypeFoundations.QTangleDecomposition

/-- The bracketed word of the cut `j`. -/
def cutWord {X : Type} (D : QTangleDecomposition X) (j : ℕ) : NonAssocWord Unit :=
  Level.unsigned ((D.top :: D.levels.map Level.bottom).getD j 1)

variable {K : Type*} [CommRing K] [Algebra ℚ K] {m : ℕ} (D : QTangleDecomposition (Fin m))

/-- The places of the short strands along the strings, and the strand `*`. -/
def starPiece : D.Strand ⊕ Unit → (Fin m ⊕ Unit) × ℕ :=
  Sum.elim (fun s => (.inl (D.piece s).1, (D.piece s).2)) fun _ => (.inr (), 0)

/-- The strands that are turned over when the diagram is put together: those directed downwards,
`*` among them. -/
def starTurn : D.Strand ⊕ Unit → Bool := Sum.elim (fun s => !D.isUp s) fun _ => true

/-- A word in the short strands as a stack of chords to `*`, the first letter on top. -/
def starHom : FreeAlgebra K D.Strand →ₐ[K] ChordAlgebra K (D.Strand ⊕ Unit) :=
  FreeAlgebra.lift K fun s => .of K _ (Diagram.chord (.inl s) (.inr ()))

/-- The values of all levels, with the strand `*` beside them. -/
def starLevels (Φ : CompletedChordAlgebra K (Fin 3)) :
    PowerSeries (ChordAlgebra K (D.Strand ⊕ Unit)) :=
  (CompletedChordAlgebra.pull K (Sum.elim some fun _ => none) (List.ofFn (D.levelValue Φ)).prod :
    CompletedChordAlgebra K (D.Strand ⊕ Unit))

/-- Chord diagrams on the short strands and `*`, put together to Jacobi diagrams on the strings
and `*`. -/
def starGlue : ChordAlgebra K (D.Strand ⊕ Unit) →ₗ[K] TangleSpace K (starKinds m) :=
  chordsToJacobi K (fun _ => false) ∘ₗ ChordAlgebra.glue K D.starPiece D.starTurn

/-- The term of degree `d` of the value of a series of words in the short strands: the chords of
the words to `*`, above the chords of all levels. -/
def markValue (Φ : CompletedChordAlgebra K (Fin 3)) (f : PowerSeries (FreeAlgebra K D.Strand))
    (d : ℕ) : TangleSpace K (starKinds m) :=
  D.starGlue (PowerSeries.coeff d (PowerSeries.map D.starHom.toRingHom f * D.starLevels Φ))

/-- The series of words that have the value zero modulo `starPart` wherever they stand in a
series. -/
def markIdeal (Φ : CompletedChordAlgebra K (Fin 3)) :
    TwoSidedIdeal (PowerSeries (FreeAlgebra K D.Strand)) :=
  .mk' {r | ∀ p q d, D.markValue Φ (p * r * q) d ∈ starPart K (starKinds m)}
    (fun p q d => by simp [markValue])
    (fun hx hy p q d => by
      have := add_mem (hx p q d) (hy p q d)
      simpa [markValue, mul_add, add_mul] using this)
    (fun hx p q d => by
      have := neg_mem (hx p q d)
      simpa [markValue] using this)
    (fun {x y} hy p q d => by simpa [mul_assoc] using hy (p * x) q d)
    (fun {x y} hx p q d => by simpa [mul_assoc] using hx p (y * q) d)

/-- The ring of marks: series of words in the short strands modulo `markIdeal`. -/
abbrev MarkRing (Φ : CompletedChordAlgebra K (Fin 3)) : Type _ := (D.markIdeal Φ).ringCon.Quotient

/-- The class of a series of words in the ring of marks. -/
abbrev mark (Φ : CompletedChordAlgebra K (Fin 3)) :
    PowerSeries (FreeAlgebra K D.Strand) →+* D.MarkRing Φ := (D.markIdeal Φ).ringCon.mk'

/-- The short strand at the place `i` of the cut `j`, as a letter. -/
def letter (K : Type*) [CommRing K] (j i : ℕ) : FreeAlgebra K D.Strand :=
  if h : (j, i) ∈ QTangle.points D.top D.levels then .ι K ⟨(j, i), h⟩ else 0

end FiniteTypeFoundations.QTangleDecomposition
