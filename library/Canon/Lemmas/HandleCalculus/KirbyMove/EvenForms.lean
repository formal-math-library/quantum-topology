/-
A slide without dots; S² × S² against the sum of the projective plane and its reverse.
-/
import Canon.Lemmas.HandleCalculus.KirbyMove.DottedSlide
import Canon.Lemmas.HandleCalculus.KirbyMove.Examples
import Canon.Lemmas.HandleCalculus.KirbyMove.ParityValues

/-!
# Diagrams without dots: a slide, and forms of different parity

* `HandleCalculus.MoveWitness.isSlide_undottedHopf`: the second circle of the Hopf link with
  framings `(0, a)` slides over the first and gets the framing `a + 2`.
* `HandleCalculus.MoveWitness.not_moveEquivalent_undottedHopf_undottedPair`: the Hopf link with
  framings `(0, a)`, `a` even (`S² × S²` for `a = 0`), is not related to two circles far apart
  with framings `(1, -1)` (the sum of the projective plane and its reverse).
-/

open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.MoveWitness

open KirbyDiagram

/-- The complex Hopf link with framings `(0, a)` and no dot. -/
def undottedHopf (a : ℤ) : KirbyDiagram := ofUndotted ⟨Kirby.complexHopf, ![0, a]⟩

/-- The link after the slide of the second circle over the first, framings `(0, b)`, no dot. -/
def undottedHopfSlide (b : ℤ) : KirbyDiagram := ofUndotted ⟨Kirby.hopfSlide 0, ![0, b]⟩

/-- Two round circles that lie apart, with framings `(a, b)` and no dot. -/
def undottedPair (a b : ℤ) : KirbyDiagram :=
  ofUndotted ⟨SlideWitness.circles.sublink SlideWitness.lastTwo, ![a, b]⟩

/-- A framed circle slides over a framed circle and gets the sum of the framings and twice the
linking number. -/
theorem isSlide_undottedHopf (a : ℤ) : (undottedHopf a).IsSlide (undottedHopfSlide (a + 2)) :=
  ⟨Equiv.refl _, (1 : Fin 2), (0 : Fin 2), (Set.image_empty _).symm,
    Or.inl ⟨id, isHandleSlideAt_dotHopf a⟩⟩

/-- The Hopf link with even framings has even form. -/
theorem even_undottedHopf {a : ℤ} (ha : (a : ZMod 2) = 0) :
    ParityInvariant.Even (undottedHopf a) := fun y _ => by
  change ∑ k : Fin 2, (y k : ZMod 2) * ((![0, a] : Fin 2 → ℤ) k : ZMod 2) = 0
  simp [Fin.sum_univ_two, ha]

/-- A circle with odd framing that links no dot gives an odd form. -/
theorem not_even_undottedPair {a : ℤ} (ha : (a : ZMod 2) ≠ 0) (b : ℤ) :
    ¬ ParityInvariant.Even (undottedPair a b) := fun h => by
  let y : Fin 2 → ZMod 2 := ![1, 0]
  have h' : ∑ k : Fin 2, y k * ((![a, b] : Fin 2 → ℤ) k : ZMod 2) = 0 :=
    h y ⟨fun _ hd => hd.elim, fun _ hd => hd.elim⟩
  exact ha (by simpa [Fin.sum_univ_two, y] using h')

/-- `S² × S²` is not related to the sum of the projective plane and its reverse: the Hopf link
with framings `(0, a)`, `a` even, and the split pair with framings `(1, -1)` have the same numbers
of circles and of dots, and forms of different parity. -/
theorem not_moveEquivalent_undottedHopf_undottedPair {a : ℤ} (ha : (a : ZMod 2) = 0) :
    ¬ MoveEquivalent (undottedHopf a) (undottedPair 1 (-1)) := fun h =>
  not_even_undottedPair (by decide) (-1)
    ((ParityInvariant.even_iff_of_moveEquivalent h).1 (even_undottedHopf ha))

end HandleCalculus.MoveWitness

end
