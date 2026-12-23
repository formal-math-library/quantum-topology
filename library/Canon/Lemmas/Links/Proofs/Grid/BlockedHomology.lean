import Canon.Grid.Homology.Witnesses.UnknotTwo
import Canon.Lemmas.Grid.SignedHatTau

/-!
# The homology of the signed count of rectangles

`Grid.Diagram.blockedHomology` is the homology, in one bidegree, of the signed count of rectangles
of a grid diagram, for arbitrary signs. The signed count is the differential of a complex when the
signs come from a sign assignment or play no role, and then this is the grid homology
`Grid.Diagram.gridHomology`. For other signs `Grid.Diagram.gridHomology` is made with the
differential zero, and the two may differ.

## Main results

* `Published.Links.BlockedHomology.blockedHomology_eq`: the equality for the signs of the grid
  complex.
* `Published.Links.BlockedHomology.isEmpty_linearEquiv`: an example for other signs in which the two
  are not isomorphic.
-/

open Grid Grid.Diagram

namespace Published.Links.BlockedHomology

/-- **The homology of the signed count of rectangles is grid homology**: for all signs that the grid
complex over `k` admits (`Grid.IsSignFunction`), `Grid.Diagram.blockedHomology` is equal to
`Grid.Diagram.gridHomology`, in every bidegree and whichever variables are set to zero. -/
theorem blockedHomology_eq {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k]
    {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S) (Z : Finset (Fin n)) (d : ℤ)
    (s : G.Component → ℚ) : G.blockedHomology k S Z d s = G.gridHomology k S Z d s :=
  (G.gridHomology_eq k S Z hS d s).symm

/-- For signs that the grid complex does not admit, `Grid.Diagram.blockedHomology` and
`Grid.Diagram.gridHomology` may differ: over the integers, with the sign `1` for every rectangle,
they are not isomorphic in the bidegree `(-1, -1)` of the diagram of the unknot of grid number two,
when the variable of the first column is set to zero. -/
theorem isEmpty_linearEquiv :
    IsEmpty (unknotTwo.blockedHomology ℤ (fun _ => 1) {0} (-1) (fun _ => -1) ≃ₗ[ℤ]
      unknotTwo.gridHomology ℤ (fun _ => 1) {0} (-1) (fun _ => -1)) := by
  have h0 := unknotTwo_blockedHomology_hat_subsingleton ℤ (fun _ => 1) (-1) (fun _ => -1)
    fun h => by simp at h
  obtain ⟨e⟩ := unknotTwo.nonempty_gridHomology_linearEquiv_gradedPiece ℤ (fun _ => 1) {0}
    not_isSignFunction_int_one_fin_two (-1) (fun _ => -1)
  refine ⟨fun f => ?_⟩
  have hmem : Finsupp.single ((1 : Equiv.Perm (Fin 2)), (0 : Fin 2 → ℕ)) (1 : ℤ) ∈
      unknotTwo.gradedPiece ℤ {0} (-1) (fun _ => -1) :=
    Finsupp.single_mem_supported _ _ ⟨fun _ _ => rfl, by simp [unknotTwo_generatorDegree_one]⟩
  have h1 := (f.trans e).symm.injective.subsingleton.elim ⟨_, hmem⟩ 0
  simp at h1

end Published.Links.BlockedHomology
