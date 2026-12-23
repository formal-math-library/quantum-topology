/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.Alternating
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsUnique

/-!
# Alternating knots by their projections

A link is alternating when it has an alternating code. A code of a plane diagram is alternating
exactly if over- and undercrossings of the diagram alternate as one travels along its curves, and
every plane diagram has a code; so a link is alternating exactly if it has a regular projection on
which over- and undercrossings alternate.

## Main results

* `Diagram.PD.Presents.isAlternating_iff`: the condition on the code, read on the plane diagram.
* `Knot.Link.isAlternating_iff_exists_planeDiagram`: alternating links by their projections.
-/

open scoped Manifold

namespace Diagram.PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k}

/-- A code of a plane diagram is alternating exactly if, of two successive crossings along any of
its curves, one is passed over and the other one under. -/
theorem Presents.isAlternating_iff (h : P.Presents o D) :
    P.IsAlternating ↔ ∀ (i : Fin k) (s t : ℝ), s < t → D i s ∈ D.crossings →
      D i t ∈ D.crossings → (∀ u ∈ Set.Ioo s t, D i u ∉ D.crossings) →
        (D.IsOver i t ↔ ¬ D.IsOver i s) := by
  obtain ⟨comp, par, hm⟩ := h
  have hover (d : P.Dart) {i : Fin k} {s : ℝ} (h : SameParam (comp d) i (par d) s) :
      P.isOver d = true ↔ D.IsOver i s := by
    obtain ⟨rfl, m, hm'⟩ := h
    rw [marking_isOver_iff hm.1 hm.2.1 hm.2.2.1 d, show par d = s + m * (2 * Real.pi) by linarith]
    exact iff_of_eq ((show Function.Periodic (D.IsOver (comp d)) (2 * Real.pi) from fun s ↦
      propext (D.isOver_periodic _ s)).int_mul m s)
  constructor
  · intro hP i s t hst hs ht hfree
    -- the dart along which the curve leaves the first of the two crossings
    obtain ⟨d, hd, hds⟩ : ∃ d, o.out d = true ∧ SameParam (comp d) i (par d) s := by
      obtain ⟨c, -, hc⟩ := hm.2.2.2.2.1.surjOn hs
      obtain ⟨d, h⟩ : ∃ d, SameParam i (comp d) s (par d) :=
        (D.sameParam_or_sameParam (hm.2.1 c).1 hc.symm (hm.2.1 c).2).elim (⟨_, ·⟩) (⟨_, ·⟩)
      cases hd : o.out d
      · exact ⟨P.opp d, by rw [o.out_opp, hd]; rfl, by rw [(hm.1 d).1, (hm.1 d).2]; exact h.symm⟩
      · exact ⟨d, hd, h.symm⟩
    obtain ⟨δ, hδ, he, hfree'⟩ := hm.2.2.2.2.2.1 d hd
    have hshift (θ : ℝ) : D (comp d) (par d + θ) = D i (s + θ) :=
      D.apply_eq_of_sameParam ⟨hds.1, hds.2.imp fun m h ↦ by linarith⟩
    have hedge : SameParam (comp (P.edge d)) i (par (P.edge d)) (s + δ) :=
      he.trans ⟨hds.1, hds.2.imp fun m h ↦ by linarith⟩
    -- it runs to the second one
    obtain rfl : t = s + δ := by
      refine le_antisymm (not_lt.1 fun h ↦ ?_) (not_lt.1 fun h ↦ ?_)
      · exact hfree _ ⟨by linarith, h⟩ (D.apply_eq_of_sameParam hedge ▸ hm.mem_crossings _)
      · refine hfree' (t - s) ⟨by linarith, by linarith⟩ ?_
        rwa [hshift, add_sub_cancel]
    rw [← hover _ hedge, ← hover d hds, hP d]
    cases P.isOver d <;> simp
  · intro hD
    have main (d : P.Dart) (hd : o.out d = true) : P.isOver (P.edge d) = !P.isOver d := by
      obtain ⟨δ, hδ, he, hfree⟩ := hm.2.2.2.2.2.1 d hd
      have h := hD (comp d) (par d) (par d + δ) (by linarith) (hm.mem_crossings d)
        (D.apply_eq_of_sameParam he ▸ hm.mem_crossings _) fun u hu ↦ by
          simpa using hfree (u - par d) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [← hover _ he, ← hover d (.refl _ _)] at h
      revert h
      cases P.isOver d <;> cases P.isOver (P.edge d) <;> simp
    intro d
    cases hd : o.out d
    · have h := main (P.edge d) (by rw [o.out_edge, hd]; rfl)
      rw [P.edge_edge] at h
      rw [h, Bool.not_not]
    · exact main d hd

end Diagram.PD

namespace Knot

/-- A link in `ℝ³` is alternating exactly if it has a plane diagram, the vertical projection of an
isotopic link, on which overcrossings and undercrossings alternate as one travels along it. -/
theorem Link.isAlternating_iff_exists_planeDiagram {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    L.IsAlternating ↔ ∃ D : Diagram.PlaneDiagram n, D.IsDiagramOf L ∧
      ∀ (i : Fin n) (s t : ℝ), s < t → D i s ∈ D.crossings → D i t ∈ D.crossings →
        (∀ u ∈ Set.Ioo s t, D i u ∉ D.crossings) → (D.IsOver i t ↔ ¬ D.IsOver i s) := by
  constructor
  · rintro ⟨P, o, ⟨D, hPD, hD⟩, hP⟩
    exact ⟨D, hD, hPD.isAlternating_iff.1 hP⟩
  · rintro ⟨D, hD, h⟩
    obtain ⟨P, o, hPD⟩ := Diagram.PD.exists_presents D
    exact ⟨P, o, ⟨D, hPD, hD⟩, hPD.isAlternating_iff.2 h⟩

end Knot
