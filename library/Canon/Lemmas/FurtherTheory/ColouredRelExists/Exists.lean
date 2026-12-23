/-
Coloured banded graphs with coloured points have elements in relative skein modules.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelExists.CellCurves
import Canon.Lemmas.FurtherTheory.ColouredRelExists.Germ

/-!
# The element of a coloured banded graph with coloured points exists

In an oriented surface a banded graph whose colours are admissible at the vertices which are no
coloured points has, for suitable directions of the framed points, an element in the relative
skein module: every choice of diagrams has a tangle state and a flat framing of it.

## Main results

* `FurtherTheory.ColouredRelExists.exists_isColouredRelSkein`: the existence of the element.
-/

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace FurtherTheory.ColouredRelExists

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE : ℕ} (G : StripGraph F nV nE) {colour : Fin nE → ℕ}

/-- **The element exists.**  A banded graph in an oriented surface whose colours are admissible at
every vertex other than the univalent ones has, with the intervals of the strands at the univalent
ends run in suitable directions, an element in the relative skein module. -/
theorem exists_isColouredRelSkein (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ)
    (heven : ∀ v, (G.halfEdges v).card ≠ 1 → Even (∑ h ∈ G.halfEdges v, colour h.1))
    (hadm : ∀ v, (G.halfEdges v).card ≠ 1 → ∀ h ∈ G.halfEdges v,
      2 * colour h.1 ≤ ∑ h' ∈ G.halfEdges v, colour h'.1) :
    ∃ (k : ℕ) (ξ : Fin k → ℝ → F × ℝ)
      (x : RelSkeinModule (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A),
      G.IsColouredRelSkein o A colour ξ x := by
  choose ε hε1 hεpos using exists_sign G o
  let φ := (Fintype.equivFin (Σ h : G.pointEnds, Fin (colour h.1.1))).symm
  let ξ : Fin (Fintype.card (Σ h : G.pointEnds, Fin (colour h.1.1))) → ℝ → F × ℝ := fun i t =>
    (endStrip G (φ i).1.1.1 (φ i).1.1.2 (0, cableCentre _ (φ i).2 +
      -(ε (φ i).1.1.1 (φ i).1.1.2 / (2 * colour (φ i).1.1.1)) * t), 0)
  have hcable : G.IsPointCable colour ξ :=
    ⟨φ, fun i => ⟨-ε (φ i).1.1.1 (φ i).1.1.2, by
      rcases hε1 (φ i).1.1.1 (φ i).1.1.2 with h | h <;> rw [h] <;> simp,
      fun t _ => Prod.ext (by
        simp only [ξ, endStrip, endCoord_zero, cableStrand]
        congr 2
        ring) rfl⟩⟩
  choose E₀ hE₀ hE₀' hE₀z hE₀p hE₀side using fun i : Σ h : Fin nE × Bool, Fin (colour h.1) =>
    exists_tipChart G i.1.1 i.1.2 (cableCentre_mem_Ioo i.2)
  have hpoint : ∀ i : Σ h : G.pointEnds, Fin (colour h.1.1),
      (E₀ ⟨i.1.1, i.2⟩).symm 0 = endStrip G i.1.1.1 i.1.1.2 (0, cableCentre _ i.2) := fun i =>
    (hE₀p _).trans (by rw [endStrip, endCoord_zero])
  have hstate : ∀ D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e),
      ∃ L, L ⊆ univ ×ˢ {0} ∧ ∃ C, G.IsTangleState colour D C ∧
        IsRelFramingOf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ L
          (C ×ˢ {0}) := by
    intro D
    obtain ⟨C, hCc, hCsub, hCend, hCstrip, hCdisc, hCarc, hCaxis⟩ :=
      exists_cellCurves G {v | (G.halfEdges v).card ≠ 1} hadm heven D (E₀ := E₀) fun i _ =>
        ⟨hE₀ i, hE₀' i, hE₀z i, hE₀p i, fun z hz => (hE₀side i z hz).1⟩
    have htip : ∀ y, (∀ i : Σ h : G.pointEnds, Fin (colour h.1.1),
        y ≠ (E₀ ⟨i.1.1, i.2⟩).symm 0) → ∀ i : Σ h : Fin nE × Bool, Fin (colour h.1),
        G.ends i.1.1 i.1.2 ∉ {v | (G.halfEdges v).card ≠ 1} →
          y ≠ G.endPoint colour i.1.1 i.1.2 i.2 := fun y hy i hi => by
      have h1 : i.1 ∈ G.pointEnds :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, not_not.1 hi⟩
      exact fun he => hy ⟨⟨i.1, h1⟩, i.2⟩ (he.trans (hE₀p i).symm)
    have hcard : ∀ h : G.pointEnds, G.ends h.1.1 h.1.2 ∉ {v | (G.halfEdges v).card ≠ 1} :=
      fun h hv => hv (Finset.mem_filter.1 h.2).2
    have hsys : IsArcSystem C fun i : Σ h : G.pointEnds, Fin (colour h.1.1) =>
        E₀ ⟨i.1.1, i.2⟩ :=
      { isCompact := hCc
        contMDiffOn := fun i => hE₀ _
        contMDiffOn_symm := fun i => hE₀' _
        zero_mem := fun i => hE₀z _
        injective := by
          rintro ⟨h, k⟩ ⟨h', k'⟩ he
          obtain ⟨h1, h2⟩ := (G.endPoint_eq_iff colour).1
            (((hE₀p ⟨h.1, k⟩).symm.trans he).trans (hE₀p ⟨h'.1, k'⟩))
          obtain rfl : h = h' := Subtype.ext h1
          exact congrArg (Sigma.mk h) (Fin.ext h2)
        axis := fun i => hCaxis ⟨i.1.1, i.2⟩ (hcard i.1)
        arc := fun y hy h => (hCarc y hy (htip y h)).1 }
    obtain ⟨L, hL, hframe⟩ := exists_flatFraming G o hsys hpoint
      (fun i z hz hre => (hE₀side _ z hz).2.2 hre)
      (fun y hy h => (hCarc y hy (htip y h)).2)
      (fun h y hy hyC => by
        rw [endStrip, endCoord_zero] at hyC
        obtain ⟨k, hk⟩ := (hCend h.1.1 h.1.2).subset ⟨hyC, y, hy, rfl⟩
        exact ⟨k, (congrArg Prod.snd (G.strip_injective _ _ _
          ⟨by cases h.1.2 <;> simp, Ioo_subset_Icc_self (cableCentre_mem_Ioo k)⟩ _
          ⟨by cases h.1.2 <;> simp, hy⟩ hk).2).symm⟩)
      hε1 hεpos φ fun i t => rfl
    exact ⟨L, hL, C, ⟨hCsub, hCend, hCstrip, hCdisc⟩, hframe⟩
  choose L hL hC using hstate
  exact ⟨_, ξ, _, hcable, L, fun D => ⟨hL D, hC D⟩, rfl⟩

end FurtherTheory.ColouredRelExists
