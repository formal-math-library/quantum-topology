import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.ClosedBraid.Dimension
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.ClosedBraid.WebInverse
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.Perverse
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.DiagramSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebSmooth
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DiagramSmooth

/-!
# The sheaf of the diagram of a closed braid, on the quotient stack of its web

The diagram of a closed braid and its web have equivalent quotient stacks. On that of the web, the
sheaf of the diagram is a twisted extension of the constant sheaf from the open cells of the
letters. So both have the same weight filtrations, and the same chromatographic spectral sequences.

## Main definitions

* `FurtherNotions.WebsterWilliamson.webCell i k s`: the open cells of the letters.
* `FurtherNotions.WebsterWilliamson.letterTwist i`: the twist of the sheaf of the diagram.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_isPerverse_closedBraid`: the weight filtrations.
* `FurtherNotions.WebsterWilliamson.exists_page_closedBraid_iso`: the pages.
-/

open CategoryTheory WebsterWilliamson WebsterWilliamson.SpectralObject QuotientStack
open Supplements.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}
  (i : Quotient (Equiv.Perm.SameCycle.setoid (nextEdge w)) → ℕ) (k : Type)

section

variable [CommRing k]

instance : Fact (closedBraidWebMap i k).IsEquivalence := ⟨isEquivalence_closedBraidWebMap i k⟩

instance : Fact (webClosedBraidMap i k).IsEquivalence := ⟨isEquivalence_webClosedBraidMap i k⟩

/-- The open substack of the quotient stack of the web of a closed braid whose points lie in the
open cells of the letters in the set `s`. -/
def webCell (s : Set (Fin w.length)) : OpenPart ((colouredWeb (levelLabels i 0) w).stack k) :=
  openPreimage (webClosedBraidMap i k) (crossingCells (closedBraid w i) k s)

theorem mem_webCell {s : Set (Fin w.length)} {A : Type} [CommRing A] [Algebra k A]
    {y : ((colouredWeb (levelLabels i 0) w).stack k).Points A} :
    y ∈ (webCell i k s).1 A ↔ ∀ c ∈ s,
      y ∈ (_root_.WebsterWilliamson.letterCell (levelLabels i 0) w c k).1 A :=
  mem_crossingCells_iff.trans (onPoints_mem_bigCell_iff i)

theorem openPreimage_webCell (s : Set (Fin w.length)) :
    openPreimage (closedBraidWebMap i k) (webCell i k s) = crossingCells (closedBraid w i) k s :=
  Subtype.ext (funext fun A ↦ funext fun _ ↦ funext fun _ ↦ SetLike.ext fun x ↦
    iff_of_eq (congrArg (· ∈ (crossingCells (closedBraid w i) k s).1 A)
      (webClosedBraidMap_onPoints i x)))

end

variable {i k} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ}
  [Fact ℓ.Prime] [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E]

variable (i) in
/-- The twist of the sheaf of the diagram of a closed braid: each letter counts with the product of
the labels of its two strands. -/
def letterTwist : ℕ :=
  ∑ c : Fin w.length, levelLabels i c.castSucc (letterEdge w (c, 0)).2 *
    levelLabels i c.castSucc (letterEdge w (c, 1)).2

variable (r : SquareRoot E k) (h : Adic.constructibleComplex _ F E (Adic.openExtension F E
    (webCell i k {c | (w.get c).2}) (webCell i k {c | ¬ (w.get c).2})))

include h

/-- The sheaf of the diagram of a closed braid is a twisted extension. -/
theorem exists_diagramSheaf_closedBraid_eq :
    ∃ h' : Adic.constructibleComplex _ F E (Adic.openExtension F E
      (crossingCells (closedBraid w i) k {c | (w.get c).2})
        (crossingCells (closedBraid w i) k {c | ¬ (w.get c).2})),
    Adic.diagramSheaf F (closedBraid w i) r = twistedExtension r (letterTwist i) h' := by
  have hφ : (closedBraidWebMap i k).IsSmooth := (isEquivalence_closedBraidWebMap i k).isSmooth
  have h' := constructibleComplex_openPreimage hφ h
  rw [openPreimage_webCell, openPreimage_webCell] at h'
  exact ⟨h', (dif_pos h').trans (congrArg (fun d : ℕ ↦ twistedExtension r d h')
    (finsum_eq_sum_of_fintype (α := Fin w.length) _))⟩

/-- On the quotient stack of the web, the sheaf of the diagram is a twisted extension. -/
theorem nonempty_inverseImage_diagramSheaf_closedBraid_iso
    (hψ : (webClosedBraidMap i k).IsSmooth) :
    Nonempty ((complexInverseImage F hψ E).obj (Adic.diagramSheaf F (closedBraid w i) r) ≅
      twistedExtension r (letterTwist i) h) := by
  obtain ⟨h', e⟩ := exists_diagramSheaf_closedBraid_eq r h
  rw [e]
  exact nonempty_twistedExtension_map_iso _ r _ rfl rfl h' h

/-- On the quotient stack of the diagram, the twisted extension is the sheaf of the diagram. -/
theorem nonempty_inverseImage_webCell_iso (hφ : (closedBraidWebMap i k).IsSmooth) :
    Nonempty ((complexInverseImage F hφ E).obj (twistedExtension r (letterTwist i) h) ≅
      Adic.diagramSheaf F (closedBraid w i) r) := by
  obtain ⟨h', e⟩ := exists_diagramSheaf_closedBraid_eq r h
  rw [e]
  exact nonempty_twistedExtension_map_iso hφ r _ (openPreimage_webCell ..)
    (openPreimage_webCell ..) h h'

/-- The sheaf of the diagram has the weight filtration of a perverse sheaf if the twisted extension
has one. -/
theorem exists_isPerverse_closedBraid
    (H : ∃ V : Adic.PureFiltration (twistedExtension r (letterTwist i) h), V.IsPerverse) :
    ∃ W : Adic.PureFiltration (Adic.diagramSheaf F (closedBraid w i) r), W.IsPerverse := by
  obtain ⟨V, hV⟩ := H
  have hφ : (closedBraidWebMap i k).IsSmooth := (isEquivalence_closedBraidWebMap i k).isSmooth
  obtain ⟨e⟩ := nonempty_inverseImage_webCell_iso r h hφ
  obtain ⟨c, hc⟩ := exists_hasRelativeDim_toWeb (isEquivalence_closedBraidWebMap i k)
    fun _ _ _ ↦ webClosedBraidMap_onGroup i
  obtain ⟨h₁, h₂, h₃, h₄⟩ := isFiltration_inverseImage hφ
    (fun _ ↦ isPerverse_inverseImage hφ (fun _ _ _ ↦ webClosedBraidMap_onGroup i) hc) e
      ⟨⟨V.iso⟩, V.finite, (isPerverse_iff_forall_graded V).1 hV, V.isPure⟩
  exact ⟨⟨_, h₁.some, h₂, h₄⟩, (isPerverse_iff_forall_graded _).2 h₃⟩

/-- The pages of such a weight filtration are those of one of the twisted extension. -/
theorem exists_page_closedBraid_iso
    {W : Adic.PureFiltration (Adic.diagramSheaf F (closedBraid w i) r)} (hW : W.IsPerverse) :
    ∃ V : Adic.PureFiltration (twistedExtension r (letterTwist i) h), HasQuotientDegrees V ∧
      ∀ (m : ℤ) (hm : 1 ≤ m) (j a l : ℤ), Nonempty (W.page m j a l hm ≅ V.page m j a l hm) := by
  have hψ : (webClosedBraidMap i k).IsSmooth := (isEquivalence_webClosedBraidMap i k).isSmooth
  obtain ⟨e⟩ := nonempty_inverseImage_diagramSheaf_closedBraid_iso r h hψ
  obtain ⟨c, hc⟩ := exists_hasRelativeDim_ofWeb (isEquivalence_webClosedBraidMap i k)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := isFiltration_inverseImage hψ
    (fun _ ↦ hasLattice_degrees_inverseImage hψ hc) e (hasQuotientDegrees_of_isPerverse hW)
  obtain ⟨H⟩ := nonempty_hypercohomology_map_iso hψ F E 0
  exact ⟨⟨_, h₁.some, h₂, h₄⟩, ⟨h₁, h₂, h₃, h₄⟩, fun m hm j a l ↦
    (nonempty_page_iso (complexInverseImage F hψ E) W.toSpectralObject H m (-l, j)).map
      (weightFunctor (Nat.card k) (j - a)).mapIso⟩

end FurtherNotions.WebsterWilliamson
