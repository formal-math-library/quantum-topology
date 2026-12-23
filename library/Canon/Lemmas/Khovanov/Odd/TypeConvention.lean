/-
The names X and Y of the two ladybug faces may be exchanged without changing odd Khovanov homology.
-/
import Canon.Lemmas.Khovanov.Odd.AnticommutingHomology
import Canon.Lemmas.Khovanov.Odd.PointIndependence
import Canon.Lemmas.Khovanov.Odd.TypeAssignments

/-!
# The names of the two ladybug faces

A picture tells the faces of type `X` from those of type `Y`.  Signs for which the faces of types
`A` and `X` are even and signs for which those of types `A` and `Y` are even give the same odd
Khovanov homology, so it does not matter which of the two pictures is called `X`.
-/

namespace OddKhovanov

open Diagram

/-- **Which of the two ladybug faces is called `X` changes no homology.**  Signs with the faces of
types `A` and `X` even and signs with those of types `A` and `Y` even, for any arrows, have
isomorphic odd Khovanov homology in every bidegree. -/
theorem nonempty_homology_equiv_of_exchange {D : PD} (o : D.Orientation) {a a' : Arrows D}
    {ε ε' : Edge D → ℤˣ}
    (h : ∀ f : Face D, (IsTypeA a f ∨ IsTypeX a f → f.sign ε = 1) ∧
      (IsTypeC a f ∨ IsTypeY a f → f.sign ε = -1))
    (h' : ∀ f : Face D, (IsTypeA a' f ∨ IsTypeY a' f → f.sign ε' = 1) ∧
      (IsTypeC a' f ∨ IsTypeX a' f → f.sign ε' = -1)) (i j : ℤ) :
    Nonempty (homology ℤ D o a ε i j ≃ₗ[ℤ] homology ℤ D o a' ε' i j) := by
  obtain ⟨k, η, u, hk, e⟩ := exists_pointHomology_of_isAnticommuting ℤ o a ε
    (isAnticommuting_of_isTypeXAssignment_or_isTypeYAssignment (Or.inl h))
  obtain ⟨k', η', u', hk', e'⟩ := exists_pointHomology_of_isAnticommuting ℤ o a' ε'
    (isAnticommuting_of_isTypeXAssignment_or_isTypeYAssignment (Or.inr h'))
  obtain ⟨e⟩ := e i j
  obtain ⟨e'⟩ := e' i j
  obtain ⟨m⟩ := KhovanovOdd.nonempty_pointHomology_equiv ℤ hk hk' u u' _ _
  exact ⟨(e.trans m).trans e'.symm⟩

end OddKhovanov
