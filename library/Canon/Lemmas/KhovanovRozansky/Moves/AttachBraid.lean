import Canon.Lemmas.KhovanovRozansky.Moves.AttachModel
import Canon.Lemmas.KhovanovRozansky.Moves.BraidMixed
import Canon.Lemmas.KhovanovRozansky.Moves.Calculus
import Canon.Lemmas.KhovanovRozansky.Moves.StrandArcs

/-!
# Move III for three upward strands and move II for parallel strands

The complexes of three arcs with three crossings of one sign attached in the positions
`(1, 2)`, `(2, 3)`, `(1, 2)` and in the positions `(2, 3)`, `(1, 2)`, `(2, 3)` are modelled by
the cubes of the words `a b a` and `b a b`, and the complex of two arcs with two crossings of
opposite signs attached by the cube of a word `a b`; the arcs themselves are modelled by the
cube of the empty word.  The cubes are related by the matrices of homotopy equivalences, which
come from the braid relation and the invertibility of the complexes of Rouquier.  This gives
move III for crossings of one sign and move II for two strands of the same direction, and with
them move III for all signs that do not alternate.

## Main results

* `KhovanovRozansky.wiringBraid`: move III for three upward strands and crossings of one sign.
* `KhovanovRozansky.wiringBigonParallel`: move II for two strands of the same direction.
* `KhovanovRozansky.wiringBraidMixed`: move III for three upward strands in three layers.
-/

open CategoryTheory MatrixFactorization MvPolynomial

namespace KhovanovRozansky

/-- **The braid relation for attached crossings.**  Attaching to three arcs three crossings of
one sign in the positions `(1, 2)`, `(2, 3)`, `(1, 2)` or in the positions `(2, 3)`, `(1, 2)`,
`(2, 3)` gives equivalent complexes. -/
theorem complexEquiv_attach_braid (n : ℕ) (s : Bool) :
    ComplexEquiv
      (attach n s 3 4 (strandPotential_three_attach_left n)
        (attach n s 4 5 (strandPotential_three_attach_right n)
          (attach n s 3 4 (strandPotential_three_attach_left n) (strandArcs₃ n))))
      (attach n s 4 5 (strandPotential_three_attach_right n)
        (attach n s 3 4 (strandPotential_three_attach_left n)
          (attach n s 4 5 (strandPotential_three_attach_right n) (strandArcs₃ n)))) := by
  obtain ⟨X₀, hX₀⟩ := exists_complexEquiv_strandArcs₃ n
  have h34 : (3 : Fin (3 + 3)) ≠ 4 := by decide
  have h45 : (4 : Fin (3 + 3)) ≠ 5 := by decide
  have eL := ((hX₀.attach s 3 4 (strandPotential_three_attach_left n)).attach s 4 5
    (strandPotential_three_attach_right n)).attach s 3 4 (strandPotential_three_attach_left n)
  have eR := ((hX₀.attach s 4 5 (strandPotential_three_attach_right n)).attach s 3 4
    (strandPotential_three_attach_left n)).attach s 4 5 (strandPotential_three_attach_right n)
  have ML := (((TowerModel.nil X₀).cons s h34 (rename_swap_strandPotential n 3 0 1)
    (strandPotential_three_attach_left n)).cons s h45 (rename_swap_strandPotential n 3 1 2)
    (strandPotential_three_attach_right n)).cons s h34 (rename_swap_strandPotential n 3 0 1)
    (strandPotential_three_attach_left n)
  have MR := (((TowerModel.nil X₀).cons s h45 (rename_swap_strandPotential n 3 1 2)
    (strandPotential_three_attach_right n)).cons s h34 (rename_swap_strandPotential n 3 0 1)
    (strandPotential_three_attach_left n)).cons s h45 (rename_swap_strandPotential n 3 1 2)
    (strandPotential_three_attach_right n)
  exact eL.trans ((ML.complexEquiv MR
    (Soergel.nonempty_familyHtpy_braid _ _ (by simp only [attachLetter])
      (by simp only [attachLetter]) rfl rfl rfl)).trans eR.symm)

/-- **Move III for crossings of one sign.**  The two sides of the braid relation for three
upward strands and three crossings of one sign have equivalent complexes. -/
theorem wiringBraid (n : ℕ) : WiringBraid n :=
  (wiringCalculus n).wiringBraid_of_attach (complexEquiv_attach_braid n)

/-- **The cancellation of attached crossings.**  Attaching to two arcs two crossings of opposite
signs gives a complex equivalent to that of the two arcs. -/
theorem complexEquiv_attach_bigon (n : ℕ) (s : Bool) :
    ComplexEquiv
      (attach n (!s) 2 3 (strandPotential_two_attach n)
        (attach n s 2 3 (strandPotential_two_attach n) (strandArcs₂ n)))
      (strandArcs₂ n) := by
  obtain ⟨X₀, hX₀⟩ := exists_complexEquiv_strandArcs₂ n
  have h23 : (2 : Fin (2 + 2)) ≠ 3 := by decide
  have e := (hX₀.attach s 2 3 (strandPotential_two_attach n)).attach (!s) 2 3
    (strandPotential_two_attach n)
  have M := ((TowerModel.nil X₀).cons s h23 (rename_swap_strandPotential n 2 0 1)
    (strandPotential_two_attach n)).cons (!s) h23 (rename_swap_strandPotential n 2 0 1)
    (strandPotential_two_attach n)
  exact e.trans ((M.complexEquiv (TowerModel.nil X₀)
    (Soergel.nonempty_familyHtpy_cancel _ _ rfl rfl (by cases s <;> simp [attachLetter])
      (by cases s <;> simp [attachLetter] <;> ring))).trans hX₀.symm)

/-- **Move II for two strands of the same direction.**  Two upward strands that cross twice,
with opposite signs, have the complex of two arcs. -/
theorem wiringBigonParallel (n : ℕ) : WiringBigonParallel n :=
  (wiringCalculus n).wiringBigonParallel_of_attach (complexEquiv_attach_bigon n)

/-- **Move III for three upward strands in three layers.**  The two sides of the braid relation
for three upward strands have equivalent complexes, for all signs of the three crossings that do
not alternate. -/
theorem wiringBraidMixed (n : ℕ) : WiringBraidMixed n :=
  (wiringCalculus n).wiringBraidMixed (wiringLocality n) (wiringBigonParallel n) (wiringBraid n)

end KhovanovRozansky
