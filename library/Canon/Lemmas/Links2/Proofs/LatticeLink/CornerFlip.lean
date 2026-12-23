/-
Flipping a corner of a lattice link: the notion of the proofs and the official one.
-/
import Canon.Lemmas.FloerLinks.Detection.Tongue.CornerMove
import Canon.Lemmas.Links2.Proofs.LatticeLink.Basic

/-!
# Flipping a corner of a lattice link

A corner of a lattice link is flipped across a unit square whose fourth vertex is off the link.  The
proofs say this for lists of vertices, `Grid.Cubical.IsCornerFlip`, and the official notion
`Published2.LatticeLink.IsCornerFlip` for the cyclic lists of the points of `ℤ³`.

## Main results

* `Published2.Links.LatticeLink.isSquareCycle_corner_iff`: the squares at a corner.
* `Published2.Links.LatticeLink.isCornerFlip_iff`: the flips are the same.
-/

open Grid.Cubical

namespace Published2.Links.LatticeLink

variable {n : ℕ}

/-- The square at a corner with the vertex `c` and the neighbours `a` and `b`: the edges at `c` are
orthogonal, and the fourth vertex is `a + b - c`. -/
theorem isSquareCycle_corner_iff {a b c d : Vertex} (hac : Adjacent a c) (hcb : Adjacent c b) :
    IsSquareCycle c a b d ↔
      ∑ k, (pointEquiv c k - pointEquiv a k) * (pointEquiv b k - pointEquiv c k) = 0 ∧
        pointEquiv d = pointEquiv a + pointEquiv b - pointEquiv c := by
  have h : ∀ x y z : Fin 3 → ℤ,
      ∑ k, (y - z) k * (x k - z k) = -∑ k, (z k - x k) * (y k - z k) := fun x y z => by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [Pi.sub_apply]; ring
  rw [isSquareCycle_iff hac.symm]
  constructor
  · rintro ⟨e, -, h2, hb, hd⟩
    obtain rfl : e = pointEquiv b - pointEquiv c := by rw [hb]; simp
    exact ⟨neg_eq_zero.1 ((h _ _ _).symm.trans h2), by rw [hd]; abel⟩
  · rintro ⟨h2, hd⟩
    exact ⟨pointEquiv b - pointEquiv c, (adjacent_iff c b).1 hcb, by rw [h, h2, neg_zero], by simp,
      by rw [hd]; abel⟩

/-- **Flipping a corner of a lattice link is the same move in the two versions**: the official flips
of the lattice link of `P` are the cyclic lists of the flips of `P` in the sense of the proofs. -/
theorem isCornerFlip_iff {P : Fin n → List Vertex} (hP : Grid.Cubical.IsLatticeLink P)
    (c : Fin n → Cycle (Fin 3 → ℤ)) :
    Published2.LatticeLink.IsCornerFlip (cycles P) c ↔
      ∃ P', Grid.Cubical.IsCornerFlip P P' ∧ cycles P' = c := by
  have hmem : ∀ i v, pointEquiv v ∈ cycles P i ↔ v ∈ P i := fun i v => by simp [cycles]
  have hadj : ∀ {i a p l}, (P i : Cycle Vertex) = (a :: p :: l : List Vertex) → Adjacent a p :=
    fun {i a p l} h => hP.adjacent i _ ((mem_zip_rotate_iff (by have := hP.three_le i; omega)).2
      ⟨l, h⟩)
  have hadj' : ∀ {i a p b l}, (P i : Cycle Vertex) = (a :: p :: b :: l : List Vertex) →
      Adjacent p b := fun {i a p b l} h => hadj (i := i) (l := l ++ [a]) <| h.trans <|
    Cycle.coe_eq_coe.2 ⟨1, by simp [List.rotate_cons_succ]⟩
  constructor
  · rintro ⟨i, a, p, b, l, h1, h2, h3, h4, h5⟩
    obtain ⟨a, rfl⟩ := pointEquiv.surjective a
    obtain ⟨p, rfl⟩ := pointEquiv.surjective p
    obtain ⟨b, rfl⟩ := pointEquiv.surjective b
    obtain ⟨l, rfl⟩ := List.map_surjective_iff.2 pointEquiv.surjective l
    obtain ⟨d, hd⟩ := pointEquiv.surjective (pointEquiv a + pointEquiv b - pointEquiv p)
    have h7 := cycles_eq_iff (l := a :: p :: b :: l).1 h3
    refine ⟨Function.update P i (a :: d :: b :: l), ⟨i, a, p, b, d, l, Cycle.coe_eq_coe.1 h7,
      (isSquareCycle_corner_iff (hadj h7) (hadj' h7)).2 ⟨h1, hd⟩, fun j => ?_, rfl⟩,
      funext fun j => ?_⟩
    · rw [← hmem, hd]
      exact h2 j
    · rcases eq_or_ne j i with rfl | hj
      · rw [h4, ← hd]
        exact cycles_eq_iff (l := a :: d :: b :: l).2 (by rw [Function.update_self])
      · rw [h5 j hj, cycles, cycles, Function.update_of_ne hj]
  · rintro ⟨P', ⟨i, a, p, b, d, l, h1, h2, h3, rfl⟩, rfl⟩
    have h7 : (P i : Cycle Vertex) = (a :: p :: b :: l : List Vertex) := Cycle.coe_eq_coe.2 h1
    obtain ⟨h4, hd⟩ := (isSquareCycle_corner_iff (hadj h7) (hadj' h7)).1 h2
    refine ⟨i, pointEquiv a, pointEquiv p, pointEquiv b, l.map pointEquiv, h4, fun j => ?_,
      cycles_eq_iff (l := a :: p :: b :: l).2 h7, ?_, fun j hj => ?_⟩
    · rw [← hd, hmem]
      exact h3 j
    · rw [← hd]
      exact cycles_eq_iff (l := a :: d :: b :: l).2 (by rw [Function.update_self])
    · rw [cycles, cycles, Function.update_of_ne hj]

end Published2.Links.LatticeLink
