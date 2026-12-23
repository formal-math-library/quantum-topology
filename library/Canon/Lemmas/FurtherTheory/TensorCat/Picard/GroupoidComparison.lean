/-
The Picard categorical group and the braided autoequivalences.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.GroupoidPresentation
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.PresentationTransport
import Canon.Lemmas.TensorCat.Picard.PicardComparison
import Canon.Lemmas.TensorCat.Picard.PresentationUnique

/-!
# Comparison of the Picard categorical group with the braided autoequivalences

* `FurtherTheory.nonempty_presentation_iff`: the monoidal categories with a presentation by
  invertible module categories are those equivalent to the Picard categorical group.
* `FurtherTheory.exists_picardGroupoid_equivalence`: for a non-degenerate braided fusion category
  the Picard categorical group is monoidally equivalent to that of the braided autoequivalences.
-/

noncomputable section

namespace FurtherTheory

open TensorCat CategoryTheory MonoidalCategory

universe w

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier]

/-- **Whatever products are chosen, the Picard categorical group is the same up to monoidal
equivalence.** -/
theorem nonempty_presentation_iff {P : Type*} [Category P] [MonoidalCategory P] :
    Nonempty ((Published5.picardTwoGroup k C).GroupPresentation P) ↔
      ∃ e : P ≌ PicardGroupoid k C, Nonempty e.functor.Monoidal :=
  ⟨fun ⟨d⟩ => BimodClass.GroupPresentation.exists_monoidalEquivalence d picardGroupoidPresentation,
    fun ⟨e, ⟨_⟩⟩ => ⟨PresentationTransport.transport picardGroupoidPresentation e.functor⟩⟩

/-- **The Picard categorical group of a non-degenerate braided fusion category is that of its
braided autoequivalences.** The comparison is made for one presentation and carried to
`PicardGroupoid`. -/
theorem exists_picardGroupoid_equivalence (hC : HasTrivialMugerCenter C.carrier) :
    ∃ e : PicardGroupoid k C ≌ BraidedAutGroupoid k C.carrier, Nonempty e.functor.Monoidal := by
  obtain ⟨e, ⟨_⟩⟩ := BimodClass.GroupPresentation.exists_monoidalEquivalence
    (S := picardClass k C hC) picardGroupoidPresentation (picardModelPresentation hC)
  obtain ⟨_⟩ := exists_picardComparison_monoidal hC (picardModelPresentation hC)
  have := isEquivalence_picardComparison hC (picardModelPresentation hC)
  exact ⟨(e.functor ⋙ picardComparison hC (picardModelPresentation hC)).asEquivalence,
    ⟨inferInstanceAs (e.functor ⋙ picardComparison hC (picardModelPresentation hC)).Monoidal⟩⟩

end FurtherTheory

end
