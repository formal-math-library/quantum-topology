/-
Pairs of classes of markings.
-/
import Canon.Surface.GraphMarking.Support
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Sym2

/-!
# Pairs of classes of markings

Isotopic markings have cuts which correspond under the isotopy.  So the number of cuts, and whether
the isotopy matches the cuts of two markings, can be read off the unordered pair of their classes.

## Main results

* `FurtherTheorems.MaximalMarkings.false_of_removed_cut`
* `FurtherTheorems.MaximalMarkings.curves_ne_of_mk_eq`
-/

open scoped Manifold ContDiff
open Set FurtherTheory
open Surface (ESurface)

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {M N P Q : Marking X}

/-- Markings with the same pair of classes are isotopic in one order or the other. -/
theorem equiv_of_mk_eq (e : s((⟦M⟧ : MarkingClass X), ⟦N⟧) = s(⟦P⟧, ⟦Q⟧)) :
    M ≈ P ∧ N ≈ Q ∨ M ≈ Q ∧ N ≈ P :=
  (Sym2.eq_iff.1 e).imp (fun h => ⟨Quotient.exact h.1, Quotient.exact h.2⟩)
    fun h => ⟨Quotient.exact h.1, Quotient.exact h.2⟩

/-- Isotopic markings have equally many cuts. -/
theorem ncard_curves_of_equiv (h : M ≈ P) : P.curves.ncard = M.curves.ncard := by
  obtain ⟨g, -, hc, -⟩ := h
  rw [hc, ncard_image_of_injective _ (image_injective.2 (g : S ≃ₜ S).injective)]

/-- **The numbers of cuts** are those of the classes. -/
theorem ncard_curves_of_mk_eq (e : s((⟦M⟧ : MarkingClass X), ⟦N⟧) = s(⟦P⟧, ⟦Q⟧)) :
    s(P.curves.ncard, Q.curves.ncard) = s(M.curves.ncard, N.curves.ncard) := by
  rcases equiv_of_mk_eq e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [ncard_curves_of_equiv h₁, ncard_curves_of_equiv h₂]
  · rw [ncard_curves_of_equiv h₁, ncard_curves_of_equiv h₂, Sym2.eq_swap]

/-- Markings with equally many cuts do not become markings one of which has one more cut than the
other. -/
theorem false_of_removed_cut (e : s((⟦M⟧ : MarkingClass X), ⟦N⟧) = s(⟦P⟧, ⟦Q⟧))
    (h : M.curves.ncard = N.curves.ncard) {U c : Set S} (hU : Marking.AgreeOutside U P Q)
    (hP : {d ∈ P.curves | d ⊆ U} = {c}) (hQ : {d ∈ Q.curves | d ⊆ U} = ∅) : False := by
  have hn := ncard_curves_of_mk_eq e
  rw [h, Sym2.eq_iff] at hn
  have hlt : Q.curves.ncard < P.curves.ncard := by
    refine ncard_lt_ncard ⟨fun d hd => ?_, fun h => ?_⟩ P.finite_curves
    · exact (hU.2.2.1.symm.subset ⟨hd, fun h => (hQ.subset ⟨hd, h⟩).elim⟩).1
    · exact (hQ.subset ⟨h (hP.symm.subset rfl).1, (hP.symm.subset rfl).2⟩).elim
  omega

/-- **Cuts which no isotopy matches** are different in all markings of these classes. -/
theorem curves_ne_of_mk_eq (e : s((⟦M⟧ : MarkingClass X), ⟦N⟧) = s(⟦P⟧, ⟦Q⟧))
    (hMN : ∀ h : Homeomorph.fixing (I.boundary S),
      (fun c => (h : S ≃ₜ S) '' c) '' M.curves ≠ N.curves) : P.curves ≠ Q.curves := by
  have key : ∀ {P Q : Marking X}, M ≈ P → N ≈ Q → P.curves ≠ Q.curves := by
    intro P Q hM hN h
    obtain ⟨g, -, hg, -⟩ := hM
    obtain ⟨k, -, hk, -⟩ := Setoid.symm hN
    refine hMN (k * g) ?_
    rw [hk, ← h, hg, image_image]
    exact image_congr fun c _ => image_comp (k : S ≃ₜ S) (g : S ≃ₜ S) c
  rcases equiv_of_mk_eq e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  exacts [key h₁ h₂, (key h₁ h₂).symm]

end FurtherTheorems.MaximalMarkings
