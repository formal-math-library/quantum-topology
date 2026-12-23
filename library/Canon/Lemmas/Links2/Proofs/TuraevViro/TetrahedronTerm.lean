import Canon.Lemmas.Links2.Proofs.QuantumGroup.SixJ
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.StellarShapes
import Canon.Topology.ThreeManifold.TuraevViro.Coloring

/-!
# The tetrahedra of the Turaev–Viro state sum

The proof of Roberts' theorem attaches to six colours their tetrahedral coefficient, or `0` when
they are not admissible. For the colours of the edges of a tetrahedron this is the official weight
of an admissible colouring.

## Main results

* `Published2.Links.TuraevViro.isAdmissibleTetrahedronColoring_iff`: admissible colours agree at all
  levels from `2` on.
* `Published2.Links.TuraevViro.tetrahedronTerm_eq`: the weights agree.
-/

universe u

namespace Published2.Links.TuraevViro

open Canon _root_.TuraevViro

/-- The colours of the six edges of a tetrahedron are admissible at the level `r` in the official
sense exactly when `2 ≤ r` and they are admissible in the sense of `Canon.IsAdmissibleSextuple`. At
the levels `0` and `1` there are no official colours, while the proofs admit the colour `0`. -/
theorem isAdmissibleTetrahedronColoring_iff (r : ℕ) (c : TetrahedronEdge → ℕ) :
    IsAdmissibleTetrahedronColoring r c ↔
      2 ≤ r ∧ IsAdmissibleSextuple r (c (tetrahedronEdge 0 1)) (c (tetrahedronEdge 0 2))
        (c (tetrahedronEdge 1 2)) (c (tetrahedronEdge 2 3)) (c (tetrahedronEdge 1 3))
        (c (tetrahedronEdge 0 3)) := by
  have h : IsAdmissibleTetrahedronColoring r c ↔
      QuantumGroup.IsAdmissibleColorTriple r (c (tetrahedronEdge 1 2)) (c (tetrahedronEdge 2 3))
        (c (tetrahedronEdge 1 3)) ∧
      QuantumGroup.IsAdmissibleColorTriple r (c (tetrahedronEdge 0 2)) (c (tetrahedronEdge 2 3))
        (c (tetrahedronEdge 0 3)) ∧
      QuantumGroup.IsAdmissibleColorTriple r (c (tetrahedronEdge 0 1)) (c (tetrahedronEdge 1 3))
        (c (tetrahedronEdge 0 3)) ∧
      QuantumGroup.IsAdmissibleColorTriple r (c (tetrahedronEdge 0 1)) (c (tetrahedronEdge 1 2))
        (c (tetrahedronEdge 0 2)) :=
    ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ a => by
      fin_cases a
      exacts [h0, h1, h2, h3]⟩
  rw [h]
  simp only [QuantumGroup.IsAdmissibleColorTriple, QuantumGroup.levelColors, Finset.mem_range,
    IsAdmissibleSextuple, IsAdmissibleTriple, Nat.even_iff]
  omega

open Classical in
/-- Let `c` be a colouring of the edges of glued tetrahedra and let `2 ≤ r`. The term
`Canon.RobertsDouble.tetrahedronTerm` of the colours of the edges of a tetrahedron `t` is the
official weight of `t` if these colours are admissible at the level `r`, and `0` otherwise. -/
theorem tetrahedronTerm_eq {τ : Type u} (g : TetrahedralGluing τ) {r : ℕ} (hr : 2 ≤ r) (q : ℂˣ)
    (c : g.Edge → ℕ) (t : τ) :
    RobertsDouble.tetrahedronTerm r q (c (g.edge t 0 1)) (c (g.edge t 0 2)) (c (g.edge t 1 2))
        (c (g.edge t 2 3)) (c (g.edge t 1 3)) (c (g.edge t 0 3)) =
      if IsAdmissibleTetrahedronColoring r (g.tetrahedronColoring c t) then
        g.tetrahedronWeight q c t else 0 := by
  rw [RobertsDouble.tetrahedronTerm, Published2.Links.QuantumGroup.tetrahedralCoefficient_eq]
  exact if_congr ((isAdmissibleTetrahedronColoring_iff r (g.tetrahedronColoring c t)).trans
    (and_iff_right hr)).symm rfl rfl

end Published2.Links.TuraevViro
