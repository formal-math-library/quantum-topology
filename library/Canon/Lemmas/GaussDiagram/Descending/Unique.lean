/-
A signed chord diagram underlies at most one singular long knot with a descending diagram.
-/
import Canon.Lemmas.GaussDiagram.Descending.TreeMatch
import Canon.Lemmas.GaussDiagram.Descending.FreeArcs
import Canon.Lemmas.GaussDiagram.Descending.Reparam

/-!
# Uniqueness of descending singular long knots

Chmutov, Duzhin and Mostovoy, Introduction to Vassiliev Knot Invariants, Lemma 13.1.5, uniqueness:
two singular long knots with descending diagrams on the same signed chord diagram are isotopic as
singular long knots.  The proof changes the parameter, matches the prohibited trees by isotopies
of the plane, moves the free arcs in the complement of the tree, and interpolates heights.

## Main result

* `Descending.isotopic_of_descending`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Descending

variable {k : ℕ} {τ τ' : ChordTimes k} {ε : Fin k → ℝ} {p q : ℝ → ℝ × ℝ} {z z' : ℝ → ℝ}

/-- Curves of descending diagrams with the same chord ends and signs are connected. -/
theorem connected_of_sameTimes {M M' η η' : ℝ} (hp : IsDescPlane τ ε M η p)
    (hq : IsDescPlane τ ε M' η' q) : Connected τ ε p q := by
  obtain ⟨N, δ, e, ρ, p₁, q₁, hgap, heδ, hρ, hρe, hp₁, hq₁, hc, hd, h⟩ := exists_treeMatch hp hq
  exact (hc.trans _ _ _ (connected_of_eqOn_thick hp₁ hq₁ hgap heδ hρ hρe h)).trans _ _ _
    (hd.symm _ _)

/-- **Uniqueness of descending singular long knots.**  Two descending lifts, over curves of
descending diagrams, whose chord ends come in the same order and whose double points have the same
signs are isotopic as singular long knots. -/
theorem isotopic_of_descending {M M' η η' : ℝ} (hp : IsDescPlane τ ε M η p)
    (hq : IsDescPlane τ' ε M' η' q) (hz : IsDescendingLift τ ε M p z)
    (hz' : IsDescendingLift τ' ε M' q z') (h : τ.SameOrder τ') :
    Isotopic ε ⟨τ, p, z⟩ ⟨τ', q, z'⟩ := by
  set N := max M M'
  have hpN := hp.mono (le_max_left M M') le_rfl hp.pos
  have hzN := hz.mono (le_max_left M M')
  obtain ⟨θ, ψ, hψ, hθ, hθd, hθψ, hψθ, hfix, hτ⟩ :=
    exists_changeOfParameter hzN.within (hz'.mono (le_max_right M M')).within h
  obtain ⟨e, hpe⟩ := hpN.comp hθ hθd hψ hθψ hψθ hfix
  have hiso := isotopic_comp hzN hθ hθd hψ hθψ hfix
  have hze := hzN.comp hθ hθd hψ hθψ hψθ le_rfl hfix
  rw [hτ] at hpe hiso hze
  exact hiso.trans _ _ _
    ((isotopic_of_connected (connected_of_sameTimes hpe hq)).2 _ _ _ _ hze hz')

end Descending
