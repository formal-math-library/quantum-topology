import Canon.Lemmas.Jacobi.TwoChords

/-!
# Two chords on a strand

The twenty-four orderings of the four legs of two struts along an oriented interval give each of
the three chord diagrams with two chords on a strand eight times: two chords side by side, two
nested chords and two crossing chords.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram SmallDiagram

variable {k : Type*} [CommRing k] {κ' : Unit → SiteKind}

/-- On an interval, a diagram with two chords whose legs are listed in the order `l` is the chord
diagram `chords τ` as soon as a bijection `g` of the legs carries the chords to the chords of `τ`
and the list `l` to the standard list. -/
theorem of_setLegs_chords_of_interval (hκ : κ' () = SiteKind.interval)
    (σ τ : Equiv.Perm (Fin 4)) (hσ : ∀ l, σ (σ l) = l) (hσ' : ∀ l, σ l ≠ l)
    (hτ : ∀ l, τ (τ l) = l) (hτ' : ∀ l, τ l ≠ l) (l : List (Fin 4)) (g : Equiv.Perm (Fin 4))
    (hl : l.Perm [0, 1, 2, 3]) (hg : ∀ x, τ (g x) = g (σ x)) (hr : [0, 1, 2, 3] = l.map g) :
    of k κ' ((chords σ hσ hσ').setLegs () l) = of k κ' (chords τ hτ hτ') := by
  refine (of_iso (show Iso κ' ((chords σ hσ hσ').setLegs () l) (chords τ hτ hτ') from
    ⟨Equiv.refl Empty, g, ?_, fun s => ?_⟩)).symm
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, _⟩ | x
    · exact v.elim
    · have h : ∀ y : Fin 4, τ y = g (σ (g.symm y)) := fun y => by
        have h' := hg (g.symm y)
        rwa [Equiv.apply_symm_apply] at h'
      exact congrArg Sum.inr (h x)
  · have h : ((chords σ hσ hσ').setLegs () l).legs () = l :=
      setLegs_legs_self (chords σ hσ hσ') hl
    cases s
    rw [hκ]
    exact (congrArg (fun m : List (Fin 4) => [0, 1, 2, 3] = m.map g) h).mpr hr

/-- An ordering `l` of the legs of two struts on an interval gives two chords side by side, as
soon as a bijection of the legs that keeps the two struts carries `l` to the standard list. -/
theorem of_setLegs_parallelChords_of_interval (hκ : κ' () = SiteKind.interval)
    (l : List (Fin 4)) (g : Equiv.Perm (Fin 4)) (hl : l.Perm [0, 1, 2, 3] := by decide)
    (hg : ∀ x, (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) (g x) =
      g ((Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) x) := by decide)
    (hr : [0, 1, 2, 3] = l.map g := by decide) :
    of k κ' (parallelChords.setLegs () l) = of k κ' parallelChords :=
  of_setLegs_chords_of_interval hκ _ _ _ _ _ _ l g hl hg hr

/-- An ordering `l` of the legs of two struts on an interval gives two nested chords, as soon as
a bijection of the legs that carries the two struts to the two nested chords carries `l` to the
standard list. -/
theorem of_setLegs_parallelChords_eq_nestedChords_of_interval (hκ : κ' () = SiteKind.interval)
    (l : List (Fin 4)) (g : Equiv.Perm (Fin 4)) (hl : l.Perm [0, 1, 2, 3] := by decide)
    (hg : ∀ x, (Equiv.swap 0 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) (g x) =
      g ((Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) x) := by decide)
    (hr : [0, 1, 2, 3] = l.map g := by decide) :
    of k κ' (parallelChords.setLegs () l) = of k κ' nestedChords :=
  of_setLegs_chords_of_interval hκ _ _ _ _ _ _ l g hl hg hr

/-- An ordering `l` of the legs of two struts on an interval gives two crossing chords, as soon
as a bijection of the legs that carries the two struts to the two crossing chords carries `l` to
the standard list. -/
theorem of_setLegs_parallelChords_eq_crossedChords_of_interval (hκ : κ' () = SiteKind.interval)
    (l : List (Fin 4)) (g : Equiv.Perm (Fin 4)) (hl : l.Perm [0, 1, 2, 3] := by decide)
    (hg : ∀ x, (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) (g x) =
      g ((Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) x) := by decide)
    (hr : [0, 1, 2, 3] = l.map g := by decide) :
    of k κ' (parallelChords.setLegs () l) = of k κ' crossedChords :=
  of_setLegs_chords_of_interval hκ _ _ _ _ _ _ l g hl hg hr

/-- The twenty-four orderings of the legs of two struts on an interval: eight give two chords
side by side, eight give two nested chords and eight give two crossing chords. -/
theorem sum_of_setLegs_parallelChords_of_interval (hκ : κ' () = SiteKind.interval) :
    ((([0, 1, 2, 3] : List (Fin 4)).permutations.map fun l : List (Fin 4) =>
      of k κ' (parallelChords.setLegs () l)).sum) =
      8 • of k κ' parallelChords + 8 • of k κ' nestedChords + 8 • of k κ' crossedChords := by
  rw [permutations_four]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [
    of_setLegs_parallelChords_of_interval hκ [0, 1, 2, 3] (perm4 0 1 2 3 0 1 2 3),
    of_setLegs_parallelChords_of_interval hκ [1, 0, 2, 3] (perm4 1 0 2 3 1 0 2 3),
    of_setLegs_parallelChords_eq_nestedChords_of_interval hκ [2, 1, 0, 3] (perm4 2 1 0 3 2 1 0 3),
    of_setLegs_parallelChords_eq_crossedChords_of_interval hκ [1, 2, 0, 3] (perm4 2 0 1 3 1 2 0 3),
    of_setLegs_parallelChords_eq_nestedChords_of_interval hκ [2, 0, 1, 3] (perm4 1 2 0 3 2 0 1 3),
    of_setLegs_parallelChords_eq_crossedChords_of_interval hκ [0, 2, 1, 3] (perm4 0 2 1 3 0 2 1 3),
    of_setLegs_parallelChords_of_interval hκ [3, 2, 1, 0] (perm4 3 2 1 0 3 2 1 0),
    of_setLegs_parallelChords_of_interval hκ [2, 3, 1, 0] (perm4 3 2 0 1 2 3 1 0),
    of_setLegs_parallelChords_eq_crossedChords_of_interval hκ [2, 1, 3, 0] (perm4 3 1 0 2 2 1 3 0),
    of_setLegs_parallelChords_eq_crossedChords_of_interval hκ [3, 1, 2, 0] (perm4 3 1 2 0 3 1 2 0),
    of_setLegs_parallelChords_eq_nestedChords_of_interval hκ [1, 3, 2, 0] (perm4 3 0 2 1 1 3 2 0),
    of_setLegs_parallelChords_eq_nestedChords_of_interval hκ [1, 2, 3, 0] (perm4 3 0 1 2 1 2 3 0),
    of_setLegs_parallelChords_eq_nestedChords_of_interval hκ [3, 0, 1, 2] (perm4 1 2 3 0 3 0 1 2),
    of_setLegs_parallelChords_eq_crossedChords_of_interval hκ [0, 3, 1, 2] (perm4 0 2 3 1 0 3 1 2),
    of_setLegs_parallelChords_of_interval hκ [0, 1, 3, 2] (perm4 0 1 3 2 0 1 3 2),
    of_setLegs_parallelChords_eq_nestedChords_of_interval hκ [3, 1, 0, 2] (perm4 2 1 3 0 3 1 0 2),
    of_setLegs_parallelChords_eq_crossedChords_of_interval hκ [1, 3, 0, 2] (perm4 2 0 3 1 1 3 0 2),
    of_setLegs_parallelChords_of_interval hκ [1, 0, 3, 2] (perm4 1 0 3 2 1 0 3 2),
    of_setLegs_parallelChords_eq_crossedChords_of_interval hκ [3, 0, 2, 1] (perm4 1 3 2 0 3 0 2 1),
    of_setLegs_parallelChords_eq_nestedChords_of_interval hκ [0, 3, 2, 1] (perm4 0 3 2 1 0 3 2 1),
    of_setLegs_parallelChords_eq_nestedChords_of_interval hκ [0, 2, 3, 1] (perm4 0 3 1 2 0 2 3 1),
    of_setLegs_parallelChords_of_interval hκ [3, 2, 0, 1] (perm4 2 3 1 0 3 2 0 1),
    of_setLegs_parallelChords_of_interval hκ [2, 3, 0, 1] (perm4 2 3 0 1 2 3 0 1),
    of_setLegs_parallelChords_eq_crossedChords_of_interval hκ [2, 0, 3, 1] (perm4 1 3 0 2 2 0 3 1)]
  abel

/-- The sum over the orderings of the legs of two struts, placed on an interval. -/
theorem orderingSum_parallelChords_of_interval (hκ : κ' () = SiteKind.interval) (c : ℕ → k) :
    orderingSum κ' () c parallelChords =
      c 4 • (8 • of k κ' parallelChords + 8 • of k κ' nestedChords +
        8 • of k κ' crossedChords) :=
  congrArg (c 4 • ·) (sum_of_setLegs_parallelChords_of_interval hκ)

/-- On an interval, the strut with its two legs in the other order is the strut: the exchange of
the two legs is a symmetry of the strut. -/
theorem of_setLegs_strut_of_interval (hκ : κ' () = SiteKind.interval) :
    of k κ' (strut.setLegs () ([1, 0] : List (Fin 2))) = of k κ' strut := by
  refine (of_iso (show Iso κ' (strut.setLegs () ([1, 0] : List (Fin 2))) strut from
    ⟨Equiv.refl Empty, (Equiv.swap 0 1 : Equiv.Perm (Fin 2)), ?_, fun s => ?_⟩)).symm
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, _⟩ | x
    · exact v.elim
    · have h : ∀ y : Fin 2, (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) y =
          (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) ((Equiv.swap 0 1 : Equiv.Perm (Fin 2))
            ((Equiv.swap 0 1 : Equiv.Perm (Fin 2)).symm y)) := by decide
      exact congrArg Sum.inr (h x)
  · have h : (strut.setLegs () ([1, 0] : List (Fin 2))).legs () = ([1, 0] : List (Fin 2)) :=
      setLegs_legs_self strut (show ([1, 0] : List (Fin 2)).Perm [0, 1] by decide)
    cases s
    rw [hκ]
    exact (congrArg (fun m : List (Fin 2) =>
      ([0, 1] : List (Fin 2)) = m.map (Equiv.swap 0 1 : Equiv.Perm (Fin 2))) h).mpr (by decide)

end TangleSpace

end Jacobi

end
