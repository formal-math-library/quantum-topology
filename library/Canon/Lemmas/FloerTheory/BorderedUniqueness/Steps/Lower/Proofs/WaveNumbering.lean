/-
The numbering of the middle generators of a slide of lower circles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.MapData

/-!
# Numbered middle generators

The pairs of a chosen left generator and a right generator with the same idempotent number
generators of the middle family of a slide, each near its points and split into a tuple of the
capped piece of the arc and one of the piece left to it.

## Main definitions

* `FloerTheory.BorderedUniqueness.Lower.IsWaveNumbering`: such numberings.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open FarFloer.Based
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_upper)
open FloerTheory.BorderedUniqueness.Cap

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- **A numbering of the generators of a middle family** `M` within the sets `U` round the
crossings: the pairs number generators one to one, the right tuple on the capped piece of the
occupied arc and the left one beside it, each point in a set of one of the points of the pair. -/
structure IsWaveNumbering (U : GluedSurface L H → Set (GluedSurface L H))
    {M : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
    {hM : IsDiagramFamily (gluedBased L H) M}
    {hMu : CurveFamily.Crosses M (gluedBased L H).upper} {A : Type} (eL : A → L.Generator)
    (r : MatchedGenerator L H eL → Fin 2 × SymmetricProductSpace (GluedSurface L H) H.genus)
    (e : {p : A × MatchedGenerator L H eL // chosenIdem L eL p.1 = matchedIdem L H p.2} →
      (withCircles hM (isDiagramFamily_upper (gluedBased L H)) hMu).Generator) : Prop where
  /-- The numbered generators are told apart. -/
  injective : Injective e
  /-- The right tuple is on the capped piece of the occupied arc, near the points of the right
  generator. -/
  right_spec : ∀ y, (r y).1 ∈ H.occupied y.1 ∧
    (r y).2 ∈ torus (range ∘ cappedSelect M (r y).1) ∩
      torus (range ∘ (cappedBased L H (r y).1).upper) ∧
    ∃ t, SymmetricProductSpace.mk t = (r y).2 ∧
      (∀ k, t k ∈ interior (rightCore L H) ∧ ∃ p ∈ right L H '' y.1.1, t k ∈ U p) ∧
      ∀ p ∈ right L H '' y.1.1, ∃ k, t k ∈ U p
  /-- The left tuple is beside it, near the points of the left generator. -/
  left_spec : ∀ p, ∃ gL : Fin L.genus → GluedSurface L H,
    (∀ l, gL l ∈ range (leftSelect M (r p.1.2).1 l)) ∧
    SymmetricProductSpace.mk gL ∈ torus (range ∘ leftUpper L H) ∧
    (∀ l, gL l ∈ interior (leftCore L H) ∧ ∃ q ∈ left L H '' (eL p.1.1).1, gL l ∈ U q) ∧
    (∀ q ∈ left L H '' (eL p.1.1).1, ∃ l, gL l ∈ U q) ∧
    (e p).1 = pieceGlue (r p.1.2).2 (SymmetricProductSpace.mk gL)

/-- Numberings keep when the sets grow. -/
theorem IsWaveNumbering.mono {U U' : GluedSurface L H → Set (GluedSurface L H)}
    {M : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
    {hM : IsDiagramFamily (gluedBased L H) M}
    {hMu : CurveFamily.Crosses M (gluedBased L H).upper} {A : Type} {eL : A → L.Generator}
    {r : MatchedGenerator L H eL → Fin 2 × SymmetricProductSpace (GluedSurface L H) H.genus}
    {e : {p : A × MatchedGenerator L H eL // chosenIdem L eL p.1 = matchedIdem L H p.2} →
      (withCircles hM (isDiagramFamily_upper (gluedBased L H)) hMu).Generator}
    (h : IsWaveNumbering U eL r e) (hUU' : ∀ p, U p ⊆ U' p) : IsWaveNumbering U' eL r e := by
  refine ⟨h.injective, fun y => ?_, fun p => ?_⟩
  · obtain ⟨h₁, h₂, t, ht, ht₁, ht₂⟩ := h.right_spec y
    exact ⟨h₁, h₂, t, ht, fun k => ⟨(ht₁ k).1, (ht₁ k).2.imp fun q hq => ⟨hq.1, hUU' q hq.2⟩⟩,
      fun q hq => (ht₂ q hq).imp fun k hk => hUU' q hk⟩
  · obtain ⟨gL, h₁, h₂, h₃, h₄, h₅⟩ := h.left_spec p
    exact ⟨gL, h₁, h₂, fun l => ⟨(h₃ l).1, (h₃ l).2.imp fun q hq => ⟨hq.1, hUU' q hq.2⟩⟩,
      fun q hq => (h₄ q hq).imp fun l hl => hUU' q hl, h₅⟩

end FloerTheory.BorderedUniqueness.Lower

end
