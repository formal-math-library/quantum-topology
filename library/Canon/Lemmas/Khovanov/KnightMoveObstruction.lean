/-
An obstruction to knight-move decompositions on every diagram of a knot.
-/
import Canon.Diagram.Presents
import Canon.Khovanov.Homology
import Canon.Khovanov.KnightMove
import Canon.Lemmas.Khovanov.ChainHomology
import Canon.Lemmas.Khovanov.Odd.ChainOfDiagrams

/-!
# An obstruction to knight-move decompositions

A line in bidegree `(1, 1)` is neither half of a pawn move, and as half of a knight move its
partner lies in `(2, 5)` or in `(0, -3)`.

* `KhovanovB.not_isKnightMoveDecomposable_of_isDiagramOfSphere`: the obstruction, on every diagram
  of a knot of the 3-sphere.
-/

open scoped Manifold

namespace KhovanovB

/-- **The obstruction.**  A knot with a diagram whose rational homology is nonzero in bidegree
`(1, 1)` and zero in `(0, -3)` and `(2, 5)` is not knight-move decomposable on any diagram. -/
theorem not_isKnightMoveDecomposable_of_isDiagramOfSphere
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {D : Diagram.PD} {o : D.Orientation} (hD : D.IsDiagramOfSphere o K)
    (h0 : Subsingleton (homology ℚ D o 0 (-3))) (h2 : Subsingleton (homology ℚ D o 2 5))
    (h1 : Nontrivial (homology ℚ D o 1 1)) (D' : Diagram.PD) (o' : D'.Orientation)
    (hD' : D'.IsDiagramOfSphere o' K) (s : ℤ) :
    ¬ IsKnightMoveDecomposable ℚ s (fun i j => homology ℚ D' o' i j) := by
  rintro ⟨n, a, hV⟩
  -- the same lines describe the homology of `D`
  have hW : ∀ i j, Nonempty (homology ℚ D o i j ≃ₗ[ℚ]
      ({x // knightMoveBidegree s a x = (i, j)} → ℚ)) := fun i j => by
    obtain ⟨e⟩ := nonempty_homologyEquiv_of_planarChain ℚ
      (hD.planarChain_of_isotopic (Knot.Link.IsotopicB.refl _) hD') i j
    obtain ⟨e'⟩ := hV i j
    exact ⟨e.trans e'⟩
  have hline : ∀ {i j : ℤ} (x : Fin 2 ⊕ Fin n × Fin 2), knightMoveBidegree s a x = (i, j) →
      ¬ Subsingleton (homology ℚ D o i j) := fun {i j} x hx hsub => by
    obtain ⟨e⟩ := hW i j
    have := congrFun (e.symm.toEquiv.subsingleton.elim
      (0 : {x // knightMoveBidegree s a x = (i, j)} → ℚ) 1) ⟨x, hx⟩
    simp at this
  obtain ⟨e⟩ := hW 1 1
  obtain ⟨x, hx⟩ : ∃ x, knightMoveBidegree s a x = (1, 1) := by
    by_contra hne
    have : IsEmpty {x // knightMoveBidegree s a x = ((1 : ℤ), (1 : ℤ))} :=
      ⟨fun x => hne ⟨x.1, x.2⟩⟩
    exact not_subsingleton (homology ℚ D o 1 1) e.toEquiv.subsingleton
  rcases x with i | ⟨k, i⟩
  · fin_cases i <;> simp [knightMoveBidegree] at hx
  · fin_cases i
    · refine hline (Sum.inr (k, 1)) ?_ h2
      simp only [knightMoveBidegree, Sum.elim_inr] at hx ⊢
      simp_all [Prod.ext_iff]
    · refine hline (Sum.inr (k, 0)) ?_ h0
      simp only [knightMoveBidegree, Sum.elim_inr] at hx ⊢
      simp [Prod.ext_iff] at hx ⊢
      omega

end KhovanovB
