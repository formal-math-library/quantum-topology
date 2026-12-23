/-
A diagram of a link and the plat of its events.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DrawsMarks
import Canon.Lemmas.Kontsevich.Combinatorial.PlatIsotopy
import Canon.Lemmas.Kontsevich.Combinatorial.TwistedPlat
import Canon.Lemmas.Kontsevich.Plat.HierParameters

/-!
# A diagram presents the link of its plat

The link presented by a decomposed parenthesised diagram is isotopic, component by component, to
every Morse link presented by a small hierarchical plat of the word of the events of the diagram,
when the components of the plat are those of the maxima of the diagram.

## Main statements

* `Kontsevich.ParenthesizedDiagram.Draws.isotopicB_plat`.
* `Kontsevich.ParenthesizedDiagram.Presents.isotopicB_plat`.
-/

open scoped Manifold
open Braid StrandChord.Plat StrandChord.SlicedPlat Kontsevich.LinkInvariance Autonomous.WordCat
open TangleB

noncomputable section

namespace Kontsevich

namespace ParenthesizedDiagram

variable {k : ℕ} {D : ParenthesizedDiagram k}

/-- The plat word of the events of a diagram. -/
abbrev platWord (D : ParenthesizedDiagram k) :
    List (Fin (2 * Plat.numCaps D.slabWord - 1) × Bool) :=
  eventsWord (2 * Plat.numCaps D.slabWord) (Plat.slabEvents D.slabWord) 0 0

/-- **The picture of a diagram and its plat.** -/
theorem Draws.isotopicB_plat {T : TangleB 0 k} (hT : D.Draws T)
    (hw : IsPath (S := RibbonCat.sig) [] D.slabWord [])
    {f : Fin k → Fin (Plat.numCaps D.slabWord)} {g : Fin (Plat.numCaps D.slabWord) → Fin k}
    (hg : ∀ i, g (f i) = i) (comp : ℕ → Fin k)
    (hcomp : ∀ (j : ℕ) (hj : j < D.levels.length) (t : FreeMagma Unit) (i : ℕ)
      {hi : i < t.length}, D.levels[j] = .cap t i (hi := hi) → (j + 1,
          i) ∈ D.walk (comp (D.capsAbove j)))
    (hplat : ∀ j : Fin (Plat.numCaps D.slabWord), comp j =
      g (slot ((BraidGroup.toPerm _ (BraidGroup.mk _ (FreeGroup.mk D.platWord))).symm
        (StrandChord.Plat.even j))))
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) {L : Link3 k} (hL : L.IsMorse)
    (hP : ((Plat.hierDatum D.platWord ε).picture f g).Presents L) :
    (circleLink3 T).IsotopicB L := by
  have hW := Plat.isPlatWord_eventsWord hw
  refine Plat.isotopicB_circleLink3_of_twistedSlabs (Plat.isAdmissible_hier hε hε2) hW hP hL hw
    comp hplat (fun κ => ?_) (hT.exists_marks comp hcomp) fun N =>
      Plat.ofWord_twistedSlabs_eq_platSlabs hw N _ _
  set τ := BraidGroup.toPerm (2 * Plat.numCaps D.slabWord)
    (BraidGroup.mk _ (FreeGroup.mk D.platWord)) with hτdef
  have heven : StrandChord.Plat.even (slot (τ (StrandChord.Plat.even (f κ)))) =
      τ (StrandChord.Plat.even (f κ)) :=
    even_slot (by rw [hτdef, hW]; simp)
  refine ⟨slot (τ (StrandChord.Plat.even (f κ))), Fin.is_lt _, ?_⟩
  rw [hplat, heven, Equiv.symm_apply_apply, slot_even, hg]

/-- **A presented link and the plat.** The link underlying a framed link that a diagram presents
is isotopic, component by component, to every Morse link presented by a small hierarchical plat
of the word of the events of the diagram. -/
theorem Presents.isotopicB_plat {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    (hD : D.Presents L) (hw : IsPath (S := RibbonCat.sig) [] D.slabWord [])
    {f : Fin k → Fin (Plat.numCaps D.slabWord)} {g : Fin (Plat.numCaps D.slabWord) → Fin k}
    (hg : ∀ i, g (f i) = i) (comp : ℕ → Fin k)
    (hcomp : ∀ (j : ℕ) (hj : j < D.levels.length) (t : FreeMagma Unit) (i : ℕ)
      {hi : i < t.length}, D.levels[j] = .cap t i (hi := hi) → (j + 1,
          i) ∈ D.walk (comp (D.capsAbove j)))
    (hplat : ∀ j : Fin (Plat.numCaps D.slabWord), comp j =
      g (slot ((BraidGroup.toPerm _ (BraidGroup.mk _ (FreeGroup.mk D.platWord))).symm
        (StrandChord.Plat.even j))))
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) {L₁ : Link3 k} (hL : L₁.IsMorse)
    (hP : ((Plat.hierDatum D.platWord ε).picture f g).Presents L₁) :
    L.toLink.IsotopicB L₁ := by
  obtain ⟨-, T, L', hT, hL', hiso⟩ := hD
  have h : L' = circleLink3 T := Knot.Link.ext fun c t => by
    rw [hL', circleLink3_apply, ofBoxSpace_apply]
    rfl
  exact hiso.trans ((Knot.Link.IsotopicB.of_eq h).trans
    (hT.isotopicB_plat hw hg comp hcomp hplat hε hε2 hL hP))

end ParenthesizedDiagram

end Kontsevich
