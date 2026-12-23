import Canon.Bridge.Proofs.Knot.Movie.PlaneMove
import Canon.Bridge.Proofs.Lasagna.CableBraid.Sweep.LinksFamily
import Canon.Lemmas.Diagram.MoveLink
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Links over two plane diagrams that agree outside a disc

Two plane diagrams that agree outside an open disc are the projections of two links that agree over
the outside of the disc.

## Main results

* `Published3.Links.DiscMove.exists_links`.
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff
open Diagram (PlaneDiagram coordPairL)
open Diagram.PlaneDiagram (ChangedInDisc)

namespace Published3.Links.DiscMove

variable {n : ℕ} {E E' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
  {C O : Fin n → ℝ → Prop}

/-- Heights that are one at the overcrossings and zero at the undercrossings tell the two
apart. -/
theorem isOver_iff_lt {h : Fin n → ℝ → ℝ} {i j : Fin n} {s t : ℝ} (he : E i s = E j t)
    (hne : ¬ Diagram.SameParam i j s t)
    (hi : (E.IsOver i s → h i s = 1) ∧ (¬ E.IsOver i s → h i s = 0))
    (hj : (E.IsOver j t → h j t = 1) ∧ (¬ E.IsOver j t → h j t = 0)) :
    E.IsOver i s ↔ h j t < h i s := by
  have hx := E.isOver_xor he hne
  by_cases ho : E.IsOver i s
  · simp [ho, hi.1 ho, hj.2 (hx.1 ho)]
  · have ho' : E.IsOver j t := not_not.1 fun h => ho (hx.2 h)
    simp [ho, hi.2 ho, hj.1 ho']

/-- Two diagrams that agree outside an open disc are the projections of two links that agree over
the outside. -/
theorem exists_links (hr : 0 < r) (h : ChangedInDisc E E' c r C O) :
    ∃ L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, E.IsProjectionOf L ∧
      E'.IsProjectionOf L' ∧ ∀ j u, ¬ O j u → L' j u = L j u := by
  obtain ⟨z, hz, hzp, hzo⟩ := E.exists_height
  obtain ⟨w, hw, hwp, hwo⟩ := E'.exists_height
  obtain ⟨ρ, hρ, hsub⟩ := exists_pos_lt_subset_ball hr
    ((E'.finite_crossings.inter_of_left (Metric.ball c r)).isClosed) inter_subset_right
  let f : ContDiffBump c := ⟨ρ, r, hρ.1, hρ.2⟩
  have hf1 : ∀ p ∈ E'.crossings, p ∈ Metric.ball c r → f p = 1 := fun p hp hp' =>
    f.one_of_mem_closedBall (Metric.ball_subset_closedBall (hsub ⟨hp, hp'⟩))
  have hf0 : ∀ p, p ∉ Metric.ball c r → f p = 0 := fun p hp => f.zero_of_le_dist (not_lt.1 hp)
  let z' : Fin n → ℝ → ℝ := fun i u => (1 - f (E' i u)) * z i u + f (E' i u) * w i u
  have hz' : ∀ i, ContDiff ℝ ∞ (z' i) := fun i =>
    ((contDiff_const.sub (f.contDiff.comp (E'.contDiff i))).mul (hz i)).add
      ((f.contDiff.comp (E'.contDiff i)).mul (hw i))
  have hzp' : ∀ i, Function.Periodic (z' i) (2 * π) := fun i u => by
    simp only [z', E'.periodic i u, hzp i u, hwp i u]
  have hsymm : ∀ {i j : Fin n} {s t : ℝ}, ¬ Diagram.SameParam i j s t →
      ¬ Diagram.SameParam j i t s := fun hne hs => hne hs.symm
  obtain ⟨L, hL, hLz⟩ := E.exists_isProjectionOf_of_height z hz hzp fun i j s t he hne =>
    isOver_iff_lt he hne (hzo i s ⟨j, t, he, hne⟩) (hzo j t ⟨i, s, he.symm, hsymm hne⟩)
  obtain ⟨L', hL', hLz'⟩ := E'.exists_isProjectionOf_of_height z' hz' hzp' fun i j s t he hne => by
    by_cases hb : E' i s ∈ Metric.ball c r
    · have h1 : f (E' i s) = 1 := hf1 _ ⟨i, j, s, t, rfl, he.symm, hne⟩ hb
      have h1' : f (E' j t) = 1 := he ▸ h1
      simp only [z', h1, h1', sub_self, zero_mul, one_mul, zero_add]
      exact isOver_iff_lt he hne (hwo i s ⟨j, t, he, hne⟩) (hwo j t ⟨i, s, he.symm, hsymm hne⟩)
    · have h0 : f (E' i s) = 0 := hf0 _ hb
      have h0' : f (E' j t) = 0 := he ▸ h0
      simp only [z', h0, h0', sub_zero, zero_mul, one_mul, add_zero]
      have hi := h.1 i s fun hO => hb ((h.2.2.2 i s).2 hO)
      have hj := h.1 j t fun hO => hb (he ▸ (h.2.2.2 j t).2 hO)
      have he' : E i s = E j t := hi.1.symm.trans (he.trans hj.1)
      rw [hi.2]
      exact isOver_iff_lt he' hne (hzo i s ⟨j, t, he', hne⟩)
        (hzo j t ⟨i, s, he'.symm, hsymm hne⟩)
  refine ⟨L, L', hL, hL', fun j u hO => Diagram.eq_of_vertProj_eq_of_height_eq ?_ ?_⟩
  · rw [← hL.1, ← hL'.1, (h.1 j u hO).1]
  · rw [hLz, hLz']
    simp [z', hf0 _ fun hb => hO ((h.2.2.2 j u).1 hb)]

end Published3.Links.DiscMove
