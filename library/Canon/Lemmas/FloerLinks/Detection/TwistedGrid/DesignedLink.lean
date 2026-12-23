/-
Designed grids of links: mirror images and a cell for the twist.
-/
import Canon.Lemmas.Dowlin.DesignedModel
import Canon.Lemmas.Dowlin.DesignedPresents
import Canon.Lemmas.Khovanov.BatsonSeedSplitting
import Canon.Lemmas.Lee.MovieStep

/-!
# Designed grids for the twist

Every link has a braid word whose designed grid presents the mirror image while the closure
diagram of the word with all signs changed is a diagram of the link.  Every component of such a
closure diagram runs around the closure, so for two of them there are a closing row on the one
and a column at a closing end on the other, and their common cell lies outside all blocks and
carries no mark.

## Main results

* `FloerLinks.Detection.presents_of_markovEquiv`: a grid with Markov equivalent braid.
* `FloerLinks.Detection.exists_designed_mirror_link`: the designed grid of a link.
* `FloerLinks.Detection.exists_twistCell`: the cell of the twist.
-/

open scoped Manifold
open Metric Diagram Grid Grid.BraidGrid

namespace FloerLinks.Detection

variable {l : ℕ}

/-- A grid diagram whose braid is Markov equivalent to that of a diagram of a link is a diagram of
the link. -/
theorem presents_of_markovEquiv {n k : ℕ} {G : Grid.Diagram n} {G' : Grid.Diagram k}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} (h : G.Presents K)
    (hM : Braid.MarkovEquiv
      ⟨G.braidStrands, Braid.BraidGroup.mk _ (FreeGroup.mk G.braidWord)⟩
      ⟨G'.braidStrands, Braid.BraidGroup.mk _ (FreeGroup.mk G'.braidWord)⟩) :
    G'.Presents K := by
  obtain ⟨start, L, hL, hiso⟩ := h
  obtain ⟨K', start', L', hL', -⟩ := G'.exists_link_presents
  obtain ⟨C, hC, hLC⟩ := G.exists_isClosedBraid_isotopic L _ hL
  obtain ⟨C', hC', hLC'⟩ := G'.exists_isClosedBraid_isotopic L' _ hL'
  obtain ⟨hk, heq⟩ := hM.exists_equivalent ⟨G.braidWord, C, rfl, hC, hLC.symm⟩
    ⟨G'.braidWord, C', rfl, hC', hLC'.symm⟩
  subst hk
  exact (show G'.Presents L'.toSphere from ⟨start', L', hL', Knot.Link.IsotopicB.refl _⟩)
    |>.of_equivalent ((Knot.Link.equivalent_toSphere_iff.2 heq).symm.trans hiso.equivalent)

/-- **A designed grid for the mirror image of every link.**  Every link has a braid word whose
designed grid, every block showing its crossing, presents the mirror image, while the closure
diagram of the word with all signs changed is a numbered diagram of the link. -/
theorem exists_designed_mirror_link (hl : 1 ≤ l)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) :
    ∃ (m : ℕ) (w : List (Fin (m - 1) × Bool))
      (e : (Braid.closureDiagram (flipWord w)).Component ≃ Fin l),
      0 < m ∧ (Braid.closureDiagram (flipWord w)).IsNumberedDiagramOfSphere
          (Braid.closureOrientation (flipWord w)) L e ∧
        (diagram w (crossings w)).Presents L.sphereMirror := by
  obtain ⟨n, G, hn, hG⟩ := Grid.Diagram.exists_presents_of_smooth hl L.sphereMirror
  have hw : (diagram G.braidWord (crossings G.braidWord)).Presents L.sphereMirror :=
    presents_of_markovEquiv hG (markovEquiv_diagram _)
  obtain ⟨start, L₀, hL₀, hiso⟩ := hG
  obtain ⟨C, hC, hLC⟩ := G.exists_isClosedBraid_isotopic L₀ start hL₀
  have h := LinkPoly.MortonCromwell.isotopic_sphereMirror
    (hiso.symm.trans (Knot.Link.isotopic_toSphere_iff.2 hLC))
  rw [LinkPoly.MortonCromwell.sphereMirror_sphereMirror_eq,
    ← LinkPoly.MortonCromwell.toSphere_mirror] at h
  have hD : (Braid.closureDiagram (flipWord G.braidWord)).IsDiagramOfSphere
      (Braid.closureOrientation (flipWord G.braidWord)) L := ⟨C.mirror, h, hC.mirror.isDiagramOf⟩
  obtain ⟨e, he⟩ := hD.exists_numbering
  exact ⟨_, G.braidWord, e, G.braidStrands_pos (by omega), he, hw⟩

variable {m : ℕ} (v : List (Fin (m - 1) × Bool))

/-- Every component of a closure diagram runs around the closure. -/
theorem exists_closingArc (C : (Braid.closureDiagram v).Component) :
    ∃ k : Fin m, (Braid.closureDiagram v).edgeComponent (Braid.arcAt v k 0) = C := by
  obtain ⟨a, rfl⟩ := (Braid.closureDiagram v).edgeComponent_surjective C
  obtain ⟨p, t, ht, rfl⟩ := Braid.exists_eq_arcAt v a
  induction t generalizing p with
  | zero => exact ⟨p, rfl⟩
  | succ t ih =>
    by_cases hp : (⟨t, ht⟩ : Fin v.length) ∈ Braid.lettersAt v p
    swap
    · rw [← Braid.arcAt_succ_of_not_touches v (t := ⟨t, ht⟩) hp]
      exact ih p (by omega)
    have hT := (Braid.mem_lettersAt v p _).1 hp
    obtain ⟨q, hq, hqp⟩ : ∃ q : Fin m, (⟨t, ht⟩ : Fin v.length) ∈ Braid.lettersAt v q ∧
        Braid.dartAt v ⟨t, ht⟩ q false + 2 = Braid.dartAt v ⟨t, ht⟩ p true := by
      rcases hT with hT | hT
      · refine ⟨⟨(v.get ⟨t, ht⟩).1.val + 1, by have := (v.get ⟨t, ht⟩).1.isLt; omega⟩,
          (Braid.mem_lettersAt v _ _).2 (Or.inr rfl), ?_⟩
        rw [Braid.dartAt, Braid.dartAt, if_pos hT, if_neg (show ¬ _ = _ from Nat.succ_ne_self _)]
        rfl
      · refine ⟨⟨(v.get ⟨t, ht⟩).1.val, by have := (v.get ⟨t, ht⟩).1.isLt; omega⟩,
          (Braid.mem_lettersAt v _ _).2 (Or.inl rfl), ?_⟩
        rw [Braid.dartAt, Braid.dartAt, if_neg (show ¬ (p : ℕ) = _ by omega), if_pos rfl]
        rfl
    obtain ⟨k, hk⟩ := ih q (by omega)
    refine ⟨k, hk.trans ?_⟩
    rw [Braid.arcAt_eq_edgeOf_above v (t := ⟨t, ht⟩) hq,
      Braid.arcAt_eq_edgeOf_below v (t := ⟨t, ht⟩) hp, ← hqp]
    exact ((Braid.closureDiagram v).componentOf_opp
      ((⟨t, ht⟩ : Fin v.length), Braid.dartAt v ⟨t, ht⟩ q false)).symm

variable (w : List (Fin (m - 1) × Bool))

/-- **The cell of the twist**: for two components of the closure diagram a row outside the blocks
whose `O` lies on the one and a column outside the blocks on the other, off the marks of the
row. -/
theorem exists_twistCell (hv : v.length = w.length)
    {e : (Braid.closureDiagram v).Component ≃ Fin l} {i j : Fin l} (hij : i ≠ j) :
    ∃ R c : Fin (size w), (∀ t, R ≠ rowS w t ∧ R ≠ rowN w t) ∧
      (∀ t, c ≠ colW w t ∧ c ≠ colE w t) ∧
      c ≠ (diagram w (crossings w)).O.symm R ∧ c ≠ (diagram w (crossings w)).X.symm R ∧
      e ((Braid.closureDiagram v).edgeComponent (colArc w v c)) = i ∧
      e ((Braid.closureDiagram v).edgeComponent
        (colArc w v ((diagram w (crossings w)).O.symm R))) = j := by
  obtain ⟨a, ha⟩ := exists_closingArc v (e.symm i)
  obtain ⟨b, hb⟩ := exists_closingArc v (e.symm j)
  have hO : (diagram w (crossings w)).O.symm (rowIdx w (.top b)) = colIdx w (.right b) := by
    rw [Equiv.symm_apply_eq, diagram_O]
    rfl
  have hX : (diagram w (crossings w)).X.symm (rowIdx w (.top b)) = colIdx w (.left b) := by
    rw [Equiv.symm_apply_eq, diagram_X]
    rfl
  have hi : e ((Braid.closureDiagram v).edgeComponent (colArc w v (colIdx w (.left a)))) = i := by
    simp [colArc, position, height, ha]
  have hj : e ((Braid.closureDiagram v).edgeComponent (colArc w v (colIdx w (.right b)))) = j := by
    simp only [colArc, OrderIso.symm_apply_apply, position, height]
    rw [← hv, Braid.arcAt_length, hb, Equiv.apply_symm_apply]
  have hj' : e ((Braid.closureDiagram v).edgeComponent (colArc w v (colIdx w (.left b)))) = j := by
    simp [colArc, position, height, hb]
  refine ⟨rowIdx w (.top b), colIdx w (.left a), fun t => ⟨?_, ?_⟩, fun t => ⟨?_, ?_⟩, ?_, ?_, hi,
    hO ▸ hj⟩
  · simp [rowS]
  · simp [rowN]
  · simp [colW]
  · simp [colE]
  · rw [hO]
    simp
  · rw [hX]
    intro h
    rw [h] at hi
    exact hij (hi.symm.trans hj')

end FloerLinks.Detection
