/-
Lemmas only: the Euler sum of the diagrams with tubes of a link.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Proofs.LinkPushforward
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Proofs.TorusPieces
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Proofs.TubedSum
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.LinkDiagramSum
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.LinkReference

/-!
# The Euler sum of a link with tubes

Every link in the three-sphere has an admissible diagram with the following property.  When tubes
join its basepoints until one is left, the signed count of the generators, with gradings counted
from the greatest degree, is the Euler characteristic of the hat homology of a grid diagram of the
link.

## Main results

* `FurtherNotions.KnotFloer.exists_linkPointed_hasEulerSum`.
-/

open Set Metric Module HeegaardFloer FloerAnalysis FloerAnalysis.Link FurtherNotions.LinkKnotFloer
open _root_.Grid (Diagram)
open scoped Manifold ContDiff

namespace FurtherNotions.KnotFloer

variable {l : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} {n : ℕ}
  {G : Diagram n} {start : Fin l → Fin n}

/-- A diagram with one basepoint has no tube. -/
private theorem eq_of_isTubedChain {P Q : (D : PointedDiagram) × Set D.Surface}
    (h : IsTubedChain P Q) (hwz : Disjoint (range P.1.w) P.2) (hk : P.1.k = 1) : P = Q := by
  obtain h | ⟨R, ⟨f, b, ν, hf, hw, hz, -, -, -, hR, -⟩, -⟩ := h.cases_head
  · exact h
  · have := k_add_one_of_range_eq hw (hf.sdiff_subset_source hw hz hwz).1 hR
    have := DomainDetermines.one_le_k R.1
    omega

/-- **The Euler sum of a link with tubes.** -/
theorem exists_linkPointed_hasEulerSum (hl : 1 ≤ l) (hG : G.PresentsAt start L)
    (T : Grid.SignAssignment n) (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})
    (hu : ∀ c, u.1 c ∈ range start) :
    ∃ P : LinkPointed l, P.IsDiagramOfLink (Manifold.sphereOrientation 3) L id ∧ P.D.IsAdmissible ∧
      ∀ (E : PointedDiagram) (y : Set E.Surface), E.k = 1 →
        IsTubedChain ⟨P.D, range P.z⟩ ⟨E, y⟩ → HasEulerSum E y
          ((((l : ℤ) - 1).negOnePow : ℤ) • gradedEulerChar ℤ fun e i : ℤ =>
            _root_.KnotFloer.hatHomology G T u ((e : ℚ) - ((l : ℚ) - 1) / 2) i) := by
  obtain ⟨P, ε, F, hP, hA, hε, hε', hF, hd⟩ := exists_linkPointed_isTorusPiece L hl
  refine ⟨P, hP, hA, fun E y hk hE => ?_⟩
  have hwz := disjoint_range_w_of_isDiagramOfLink hP
  obtain rfl | hl := hl.eq_or_lt
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj (eq_of_isTubedChain hE hwz P.k_eq)
    exact eq_of_heq h ▸ hasEulerSum_of_isDiagramOfLink hP hA hG T u hu
  refine hasEulerSum_of_isTubedChain hl hε hε' hF hd hwz hA (vanishAt_of_isDiagramOfLink hP)
    (fun S _ _ _ _ h hh 𝒜 => ?_) hk hE
  obtain ⟨U, hU, hUd, hUP⟩ := holdsForGenericPath_linkPointed (isDiagramOfLink_pushforward hP h hh)
    (P.D.isAdmissible_pushforward h hh hA) 𝒜 hG T u hu
  refine ⟨U, hU, hUd, fun J hJ => ?_⟩
  obtain ⟨M, A, hMA, htop, k, hk⟩ := hUP J hJ
  exact ⟨M, A, range_comp h P.z ▸ hMA, htop, k, by
    rw [hk, smul_smul, Int.units_coe_mul_self, one_smul]⟩

end FurtherNotions.KnotFloer
