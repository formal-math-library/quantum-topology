import Canon.Geometry.Manifold.Bordism.SymmetryPresentation
import Canon.Lemmas.Bicategory.ZigzagCoherence

/-!
# The zig-zag with both elbows turned

Turning both elbows of the first zig-zag by the symmetry of two points gives the second zig-zag, up
to coherence. So the turned zig-zag on one point can be exchanged for the first zig-zag on the other
point under a cap and after a cup, and for loops between two cups or two caps. In the sentences
below the elbows are those of `Bord₂`; the generating 2-morphisms are arbitrary.

## Main results

* `FurtherNotions.UnorientedBordism.homMk_zigzagOneTwisted`: the class of the turned zig-zag is that of
  the second zig-zag.
* `FurtherNotions.UnorientedBordism.exists_isCoherence_swallowtail`: the coherence paragraphs of the
  swallowtail relations.
* `FurtherNotions.UnorientedBordism.exists_isCoherence_cuspFlipCup`,
  `FurtherNotions.UnorientedBordism.exists_isCoherence_cuspFlipCap`: those of the cusp flip relations.
-/

open CategoryTheory CategoryTheory.Bicategory Bordism Bordism.BordTwo

namespace FurtherNotions.UnorientedBordism

variable {G₂ : ∀ {a b : FreeMonoidalCategory PUnit.{2}},
  BinarySentence BordTwoGen₁ a b → BinarySentence BordTwoGen₁ a b → Type 1}

/-- The class of the turned zig-zag is that of the second zig-zag. -/
theorem homMk_zigzagOneTwisted :
    (CoherenceQuotient.homMk zigzagOneTwisted :
        (⟨pt⟩ : CoherenceQuotient G₂) ⟶ ⟨pt⟩) =
      MonoidalCategory.zigzagTwo (x := ⟨pt⟩) (y := ⟨pt⟩) (CoherenceQuotient.homMk leftElbow)
        (CoherenceQuotient.homMk rightElbow) := by
  refine (CoherenceQuotient.homMk_zigzagOne (leftElbow.comp swap) (swap.comp rightElbow)).trans ?_
  rw [CoherenceQuotient.homMk_comp, CoherenceQuotient.homMk_comp, CoherenceQuotient.homMk_braid]
  exact CategoryTheory.MonoidalCategory.zigzagOne_braiding _ _

/-- Under the left elbow and after the right elbow, the turned zig-zag on one point can be exchanged
for the first zig-zag on the other point by structure 2-morphisms alone. -/
theorem exists_isCoherence_swallowtail :
    (∃ φ : Paragraph G₂ (leftElbow.comp ((BinarySentence.id pt).tensor zigzagOneTwisted))
        (leftElbow.comp (zigzagOne.tensor (.id pt))), φ.IsCoherence) ∧
      ∃ φ : Paragraph G₂ ((zigzagOneTwisted.tensor (.id pt)).comp rightElbow)
        (((BinarySentence.id pt).tensor zigzagOne).comp rightElbow), φ.IsCoherence :=
  ⟨CoherenceQuotient.exists_isCoherence_cap leftElbow rightElbow _ homMk_zigzagOneTwisted,
    CoherenceQuotient.exists_isCoherence_cup leftElbow rightElbow _ homMk_zigzagOneTwisted⟩

/-- The loop `R ∘ L` on the first two points after a cup on the last two can be exchanged for the
first zig-zag before a cup on the first two, and the turned zig-zag before a cup on the last two for
the loop `R ∘ L` on the last two points after a cup on the first two. -/
theorem exists_isCoherence_cuspFlipCup :
    (∃ φ : Paragraph G₂
        ((((rightElbow.comp leftElbow).tensor (.id pt)).comp lowerCup).comp (.id pt))
        (((lastSlot (.id (pt.tensor pt))).comp upperCup).comp zigzagOne), φ.IsCoherence) ∧
      ∃ ψ : Paragraph G₂
        ((((BinarySentence.id (pt.tensor pt)).tensor (.id pt)).comp lowerCup).comp zigzagOneTwisted)
        (((lastSlot (rightElbow.comp leftElbow)).comp upperCup).comp (.id pt)), ψ.IsCoherence :=
  ⟨CoherenceQuotient.exists_isCoherence_cupLast_loop leftElbow rightElbow rightElbow
      (rightElbow.comp leftElbow) (CoherenceQuotient.homMk_comp _ _),
    CoherenceQuotient.exists_isCoherence_cupLast_zigzag rightElbow rightElbow zigzagOneTwisted
      (rightElbow.comp leftElbow) (CoherenceQuotient.homMk leftElbow)
      homMk_zigzagOneTwisted (CoherenceQuotient.homMk_comp _ _)⟩

/-- The loop `R ∘ L` on the first two points before a cap on the last two can be exchanged for the
turned zig-zag after a cap on the first two, and the first zig-zag after a cap on the last two for
the loop `R ∘ L` on the last two points before a cap on the first two. -/
theorem exists_isCoherence_cuspFlipCap :
    (∃ φ : Paragraph G₂
        ((BinarySentence.id pt).comp (upperCap.comp ((rightElbow.comp leftElbow).tensor (.id pt))))
        (zigzagOneTwisted.comp (lowerCap.comp (onLast (.id (pt.tensor pt))))), φ.IsCoherence) ∧
      ∃ ψ : Paragraph G₂
        (zigzagOne.comp (upperCap.comp ((BinarySentence.id (pt.tensor pt)).tensor (.id pt))))
        ((BinarySentence.id pt).comp (lowerCap.comp (onLast (rightElbow.comp leftElbow)))),
        ψ.IsCoherence :=
  ⟨CoherenceQuotient.exists_isCoherence_capLast_loop leftElbow leftElbow rightElbow
      (rightElbow.comp leftElbow) zigzagOneTwisted (CoherenceQuotient.homMk_comp _ _)
      homMk_zigzagOneTwisted,
    CoherenceQuotient.exists_isCoherence_capLast_zigzag leftElbow rightElbow leftElbow
      (rightElbow.comp leftElbow) (CoherenceQuotient.homMk_comp _ _)⟩

end FurtherNotions.UnorientedBordism
