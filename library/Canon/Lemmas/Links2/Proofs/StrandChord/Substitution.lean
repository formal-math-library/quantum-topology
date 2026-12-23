/-
Substitution of strands and the official cabling of chord diagrams.
-/
import Canon.Lemmas.Links2.Proofs.StrandChord.StrandMaps
import Canon.Lemmas.StrandChord.PullComp
import Canon.Other.Proofs.Lemmas.FiniteType.Associator.Substitution

/-!
# Substitution of strands

`Canon.FiniteType.FramedChordSpace.substStrands σ` makes the new strand `j` out of copies of the old
strands in the list `σ j`, joined from the bottom, and sums over the choices of copies for the end
points of the chords.  The official cabling map `StrandChord.ChordAlgebra.pull R f` is the case in
which every new strand is a copy of at most one old strand.

## Main results

* `Published2.Links.StrandWords.ofFramed_substStrands`: the two maps agree in this case.
-/

noncomputable section

open Canon.FiniteType

namespace Published2.Links.StrandWords

variable (R : Type*) [CommRing R] {m m' n : ℕ}

/-- **Substitution of strands and cabling agree** when every new strand is a copy of at most one old
strand: for every map `f` from the new strands to the old strands or to `none`, the substitution of
the lists with the one entry `f j`, or with none, is the official cabling map of `f`. -/
theorem ofFramed_substStrands (f : Fin m' → Option (Fin m))
    (x : FramedChordSpace R (Skeleton.strands m) n) :
    ofFramed R m' n (FramedChordSpace.substStrands (fun j => (f j).toList) x) =
      StrandChord.ChordAlgebra.pull R f (ofFramed R m n x) := by
  -- the new strands over an old one, and the old ones below them
  let s : Finset (Fin m') := Finset.univ.filter fun j => (f j).isSome
  let e : Fin s.card ↪ Fin m' := (s.orderEmbOfFin rfl).toEmbedding
  have he (i : Fin s.card) : (f (e i)).isSome :=
    (Finset.mem_filter.1 (s.orderEmbOfFin_mem rfl i)).2
  have he' {j : Fin m'} (hj : ∀ i, e i ≠ j) : f j = none := by
    by_contra h
    have hs : j ∈ Set.range (s.orderEmbOfFin rfl) := by
      rw [s.range_orderEmbOfFin rfl]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ j, Option.isSome_iff_ne_none.2 h⟩
    exact hj _ hs.choose_spec
  let g (i : Fin s.card) : Fin m := (f (e i)).get (he i)
  let h := Function.partialInv e
  have h1 (i : Fin s.card) : h (e i) = some i := Function.partialInv_left e.injective i
  have h2 (j : Fin m') (i : Fin s.card) (hj : h j = some i) : e i = j :=
    (e.injective.isPartialInv i j).1 hj
  have h3 {j : Fin m'} (hj : ∀ i, e i ≠ j) : h j = none := dif_neg (not_exists.2 hj)
  have key : FramedChordSpace.substStrands (fun j => (f j).toList) x =
      FramedChordSpace.extendStrands e (FramedChordSpace.pullStrands g x) := by
    rw [FramedChordSpace.extendStrands_eq_subst e (fun j => (h j).toList) (fun i => by rw [h1]; rfl)
      fun j hj => by rw [h3 hj]; rfl, FramedChordSpace.pullStrands_eq_subst,
      FramedChordSpace.substStrands_comp]
    refine congrArg (fun σ => FramedChordSpace.substStrands σ x) (funext fun j => ?_)
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      simp [h1, g]
    · rw [h3 (not_exists.1 hj), he' (not_exists.1 hj)]
      rfl
  rw [key, ofFramed_extendStrands R e h1 h2, ofFramed_pullStrands,
    StrandChord.ChordAlgebra.pull_pull]
  refine congrArg (fun f => StrandChord.ChordAlgebra.pull R f _) (funext fun j => ?_)
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    simp [h1, g]
  · rw [h3 (not_exists.1 hj), he' (not_exists.1 hj)]
    rfl

end Published2.Links.StrandWords
