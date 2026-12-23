/-
Diagrams and handle slides on which the slides of Kirby diagrams are tried.
-/
import Canon.Lemmas.HandleCalculus.KirbyMove.BandSlide
import Canon.Lemmas.HandleCalculus.KirbyMove.DottedSlide
import Canon.Lemmas.HandleCalculus.KirbyMove.Examples

/-!
# Diagrams for slides

* `HandleCalculus.MoveWitness.isHandleSlideAt_start`: the middle of three circles that lie apart
  slides over the last as a handle of the framed link, wherever the dots are.  With a dot on the
  middle one alone this is the slide of a dotted circle over a framed one that the Kirby
  calculus forbids.
* `HandleCalculus.MoveWitness.isHandleSlideAt_framedHopf`: the slide in the Hopf link without
  dots, with the framing `a + k + 2`.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace HandleCalculus.MoveWitness

open KirbyDiagram

/-- Three circles apart, dots on the last two and framing `f` on the first. -/
def dottedFramed (f : ℤ) : KirbyDiagram where
  numComponents := 3
  link := ⟨SlideWitness.circles, ![f, 0, 0]⟩
  dotted := {(1 : Fin 3), 2}
  framing_dotted := fun i hi => by rcases hi with rfl | rfl <;> rfl
  exists_discs := ⟨_, SlideWitness.isSpanningDiscFamily_circles _⟩

/-- The circles after the middle one has slid over the last, framing `g` on the first. -/
def dottedFramedSlide (g : ℤ) : KirbyDiagram where
  numComponents := 3
  link := ⟨SlideWitness.slid, ![g, 0, 0]⟩
  dotted := {(1 : Fin 3), 2}
  framing_dotted := fun i hi => by rcases hi with rfl | rfl <;> rfl
  exists_discs := ⟨_, SlideWitness.isSpanningDiscFamily_slid _⟩

/-- The complex Hopf link without dots, with framings `k` and `a`. -/
def framedHopf (k a : ℤ) : KirbyDiagram := ofUndotted ⟨Kirby.complexHopf, ![k, a]⟩

/-- The link after the slide of the second circle over the first, with framings `k` and `b`. -/
def framedHopfSlide (k b : ℤ) : KirbyDiagram := ofUndotted ⟨Kirby.hopfSlide k, ![k, b]⟩

/-- The second circle slides over the first and gets the framing `a + k + 2`. -/
theorem isHandleSlideAt_framedHopf (k a : ℤ) :
    Kirby.IsHandleSlideAt (Equiv.refl (Fin 2)) 1 0 (framedHopf k a).link
      (framedHopfSlide k (a + k + 2)).link := by
  refine ⟨by decide, fun l hl => ?_, fun _ => false, Kirby.hopfTube' k,
    Kirby.hopfBand k, Kirby.sphereLinkingNumber_corePair_hopfTube' k,
    fun p _ l hl => Kirby.hopfBand_notMem_range_of_ne k p l hl,
    fun p hp => Kirby.hopfBand_notMem_openTube k hp, Kirby.isBandSum_hopfSlide k,
    Kirby.hopfSlide_codirected_left k, Kirby.hopfSlide_codirected_right k, ?_⟩
  · obtain rfl : l = (0 : Fin 2) := by omega
    exact ⟨Kirby.hopfSlide_zero k, rfl⟩
  · show a + k + 2 = a + k + 2 * (Kirby.complexHopf.reorient fun _ => false).sphereLinkingNumber 1 0
    rw [Kirby.sphereLinkingNumber_reorient_false_complexHopf]
    ring

/-- Where the dots are does not matter to the framed link: the middle circle slides over the
last one as a handle, also when it alone carries a dot. -/
theorem isHandleSlideAt_start (s : Set (Fin 3)) :
    Kirby.IsHandleSlideAt (Equiv.refl (Fin 3)) 1 2 (SlideWitness.start s).link
      (SlideWitness.finish s).link := by
  obtain ⟨h1, h2, -, h4, h5, -, -, h8⟩ := SlideWitness.slide_data Set.univ
  exact isHandleSlideAt_of_isBandSum (D := SlideWitness.start Set.univ)
    (D' := SlideWitness.finish Set.univ) (e := Equiv.refl _) (i := (1 : Fin 3)) (j := (2 : Fin 3))
    (Set.image_id _).symm (fun h : (1 : Fin 3) = 2 => absurd h (by decide)) trivial trivial
    (fun k hk => ⟨h1 k hk, rfl⟩) SlideWitness.tube SlideWitness.band h2 h4 h5 h8

end HandleCalculus.MoveWitness

end
