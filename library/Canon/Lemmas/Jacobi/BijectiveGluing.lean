/-
The gluing pairing of two Jacobi diagrams as a sum over bijections of labelled legs.
-/
import Canon.Jacobi.GluingPairing

/-!
# The gluing pairing as a sum over bijections

The pairing `⟨C, D⟩` of a mixed Jacobi diagram `C` with an open diagram `D` is defined in the
library as a projection: the legs of `D` are joined to labelled legs of `C` in all ways, and the
results that keep a labelled leg are dropped.  Here it is read as in the book of Chmutov, Duzhin
and Mostovoy: the sum runs over the ways of joining all labelled legs.

## Main results

* `Jacobi.gluingPairing_eq_sum_bijections`: the pairing of two diagrams is the sum of the diagrams
  that arise when the labelled legs of `C` are joined bijectively, label by label, to the legs of
  `D`.
-/

noncomputable section

namespace Jacobi

open TangleDiagram

variable (k : Type*) [CommRing k] [Invertible (2 : k)] {S Y : Type} (κ : S ⊕ Y → SiteKind)
  (hy : ∀ y, κ (Sum.inr y) = SiteKind.asterisk ∨
    (κ (Sum.inr y) = SiteKind.circledAsterisk ∧ Subsingleton Y))

open Classical in
/-- **The gluing pairing of two diagrams** is the sum, over the ways `φ` of joining the legs of `D`
bijectively to the labelled legs of `C`, label by label, of the diagram on the skeleton obtained by
`φ`; a way that closes a circle or leaves a component without legs contributes zero. -/
theorem gluingPairing_eq_sum_bijections (C : TangleDiagram (S ⊕ Y)) (D : TangleDiagram Y) :
    gluingPairing k κ hy (TangleSpace.of k κ C) (TangleSpace.of k _ D) =
      ∑ φ : D.L ↪ C.L with ∀ y c, c ∈ C.legs (Sum.inr y) ↔ ∃ l ∈ D.legs y, φ l = c,
        if h : D.forgetColours.GlueAdmissible C φ then
          (D.forgetColours.glueInto C φ h).skeletonClass k κ else 0 := by
  rw [gluingPairing_of_of, TangleDiagram.joinSum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun φ _ => ?_
  by_cases hφ : ∀ y c, c ∈ C.legs (Sum.inr y) ↔ ∃ l ∈ D.legs y, φ l = c
  · rw [if_pos hφ]
    by_cases h : D.forgetColours.GlueAdmissible C φ
    · rw [dif_pos h, dif_pos ⟨fun y l hl => (hφ y _).2 ⟨l, hl, rfl⟩, h⟩,
        TangleSpace.skeletonPart_of]
      rfl
    · rw [dif_neg h, dif_neg fun h' => h h'.2, map_zero]
  · rw [if_neg hφ]
    by_cases h : D.IsJoining C φ
    · rw [dif_pos h, TangleSpace.skeletonPart_of]
      refine dif_neg fun h0 => hφ fun y c => ⟨fun hc => ?_, ?_⟩
      · by_contra hun
        have hno : ¬ ∃ l, φ l = c := by
          rintro ⟨l, rfl⟩
          obtain ⟨y', hl⟩ := D.legs_cover l
          have e : (Sum.inr y' : S ⊕ Y) = Sum.inr y := by
            by_contra hne
            exact C.legs_disjoint _ _ hne (h.1 y' l hl) hc
          exact hun ⟨l, Sum.inr_injective e ▸ hl, rfl⟩
        have hmem : (⟨Sum.inr c, Diagram.matching_inr_of_not_exists φ hno⟩ :
            {x : D.L ⊕ C.L // Diagram.matching φ x = x}) ∈
              (D.forgetColours.glueInto C φ h.2).legs (Sum.inr y) :=
          (mem_glueInto_legs (C := D.forgetColours) (D := C) φ h.2 (Sum.inr y) _).2 hc
        rw [List.length_eq_zero_iff.1 (h0 y)] at hmem
        exact List.not_mem_nil hmem
      · rintro ⟨l, hl, rfl⟩
        exact h.1 y l hl
    · rw [dif_neg h, map_zero]

end Jacobi
