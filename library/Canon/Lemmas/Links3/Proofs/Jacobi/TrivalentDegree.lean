import Canon.Lemmas.BarNatan.Through
import Canon.Lemmas.Jacobi.VogelDegree
import Canon.Published3.Jacobi.VogelGrading

/-!
# Connected Jacobi diagrams by trivalent vertices and by degree

The proofs about Vogel's algebra sort the connected diagrams with given legs by the number of their
trivalent vertices; the official degree is half the number of all vertices.

## Main results

* `Published3.Links.TrivalentDegree.connTrivalentPart_eq`: the two spans agree.
* `Published3.Links.TrivalentDegree.connTrivalentPart_eq_bot`: an odd number of vertices does not
  occur.
-/

open Jacobi

namespace Published3.Links.TrivalentDegree

variable (R : Type*) [CommRing R] (L : Type*) [DecidableEq L] {d : ℕ}

/-- The connected diagrams with `d` trivalent vertices are those of degree `n`, when `d` and the
number of legs add up to `2 n`. -/
theorem connTrivalentPart_eq {n : ℕ} (h : d + Nat.card L = 2 * n) :
    Space.connTrivalentPart R L d = Published3.Jacobi.connDegreePart R L n := by
  refine congrArg (Submodule.span R) (Set.ext fun x => ⟨fun ⟨D, hD, hx⟩ => ⟨d, D, hD, h, hx⟩, ?_⟩)
  rintro ⟨m, D, hD, hm, rfl⟩
  obtain rfl : m = d := by omega
  exact ⟨D, hD, rfl⟩

/-- There is no diagram with `d` trivalent vertices when `d` and the number of legs add up to an odd
number. -/
theorem connTrivalentPart_eq_bot (h : Odd (d + Nat.card L)) :
    Space.connTrivalentPart R L d = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro x ⟨D, -, -⟩
  have := D.finite_legs
  have := Fintype.ofFinite L
  have he := BarNatan.even_card_of_involutive D.pair D.pair_pair D.pair_ne
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at he
  rw [Nat.card_eq_fintype_card] at h
  obtain ⟨a, ha⟩ := he
  obtain ⟨b, hb⟩ := h
  omega

end Published3.Links.TrivalentDegree
