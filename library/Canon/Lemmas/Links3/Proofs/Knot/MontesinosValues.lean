import Canon.Knot.MontesinosLink
import Canon.Lemmas.Links3.Proofs.Knot.MontesinosLength

/-!
# Montesinos links and the choice of continued fractions

The standard diagram of the Montesinos link `M(e; r₁, …, rₘ)` is a closed row of the rational
tangles of the fractions `rᵢ`, each of them built from the continued fraction with entries of one
sign.  A rational tangle depends on its fraction alone.  So every other choice of continued
fractions of the same values gives diagrams of the same links.

## Main results

* `Published3.Links.MontesinosLength.exists_isDiagramOfSphere_closedRow_iff`: closed rows of
  rational tangles of the same fractions are diagrams of the same links in the 3-sphere.
* `Published3.Links.MontesinosLength.isMontesinosLink_iff_closedRow`
-/

open Canon Canon.UnorientedWord
open scoped Manifold

namespace Published3.Links.MontesinosLength

variable {n : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- Closed rows of rational tangles of the same fractions are diagrams of the same links in the
3-sphere. -/
theorem exists_isDiagramOfSphere_closedRow_iff {r : List ℚ} {ls ls' : List (List ℤ)}
    (h : List.Forall₂ HasValue r ls) (h' : List.Forall₂ HasValue r ls') :
    (∃ o, (Diagram.closedRow ls).IsDiagramOfSphere o L) ↔
      ∃ o, (Diagram.closedRow ls').IsDiagramOfSphere o L := by
  suffices key : ∀ {ls ls' : List (List ℤ)}, List.Forall₂ HasValue r ls →
      List.Forall₂ HasValue r ls' → (∃ o, (Diagram.closedRow ls).IsDiagramOfSphere o L) →
      ∃ o, (Diagram.closedRow ls').IsDiagramOfSphere o L from ⟨key h h', key h' h⟩
  rintro ls ls' h h' ⟨o, L₀, h₀, ho⟩
  obtain ⟨-, A, hA, -⟩ := exists_drawsTangle_row h
  obtain ⟨o', ho'⟩ := Diagram.PD.exists_isDiagramOf_iff_represents.2
    ((represents_closedRow_iff h' hA _).2 ((represents_closedRow_iff h hA _).1
      (Diagram.PD.exists_isDiagramOf_iff_represents.1 ⟨o, ho⟩)))
  exact ⟨o', L₀, h₀, ho'⟩

/-- **A Montesinos link does not depend on the continued fractions.**  A link in the 3-sphere is
the Montesinos link `M(e; r₁, …, rₘ)` exactly when it is drawn by the closed row of the rational
tangles of any given continued fractions with the values `rᵢ`, followed by a band of `e` half
twists. -/
theorem isMontesinosLink_iff_closedRow {e : ℤ} {r : List ℚ} {ls : List (List ℤ)}
    (h : List.Forall₂ HasValue r ls) :
    _root_.Knot.IsMontesinosLink e r L ↔ r ≠ [] ∧ (∀ x ∈ r, 2 ≤ x.den) ∧
      ∃ o, (Diagram.closedRow (ls ++ [[e]])).IsDiagramOfSphere o L := by
  have hband {ls : List (List ℤ)} (h : List.Forall₂ HasValue r ls) :
      List.Forall₂ HasValue (r ++ [(e : ℚ)]) (ls ++ [[e]]) :=
    List.rel_append h (.cons (Or.inl (by simp [Diagram.fraction])) .nil)
  have hcf : List.Forall₂ HasValue r (r.map Diagram.continuedFraction) :=
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun x _ => hasValue_continuedFraction x)
  exact and_congr_right fun _ => and_congr_right fun _ =>
    exists_isDiagramOfSphere_closedRow_iff (hband hcf) (hband h)

end Published3.Links.MontesinosLength
