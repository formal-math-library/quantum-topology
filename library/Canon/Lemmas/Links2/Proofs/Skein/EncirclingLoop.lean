import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.SplitFamily
import Canon.Published2.BlackboardFraming
import Canon.Published2.KauffmanBracket.Encircling

/-!
# Circles around strands and the blackboard framing

The proofs about skeins in a box place planar figures in the plane `z = 0` with vertical framing
vectors, and put loops round a row of straight strands. The framed points over a planar set are the
official blackboard framed lift, and the scalar of a loop round `k` strands is the official
eigenvalue of the encircling circle.

## Main results

* `planarLift_eq`, `loopEigen_eq_encirclingValue`.
-/

namespace Published2.Links.EncirclingLoop

/-- For every set of points of the plane, given by pairs of coordinates, the framed points over it
that the proofs use are the official blackboard framed lift. -/
theorem planarLift_eq (T : Set (ℝ × ℝ)) :
    Canon.Skein.Encircling.planarLift T =
      BlackboardFraming.planarLift {x : EuclideanSpace ℝ (Fin 2) | (x 0, x 1) ∈ T} := by
  ext ⟨p, v⟩
  constructor
  · rintro ⟨hp, h0, hv⟩
    refine ⟨!₂[p 0, p 1], by simpa using hp, Prod.ext ?_ hv.symm⟩
    ext j
    fin_cases j
    · simp
    · simp
    · simpa using h0.symm
  · rintro ⟨x, hx, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨by simpa using hx, by simp, rfl⟩

/-- In every commutative ring, for every unit `A` and every `k`, the scalar of a loop round `k`
strands that the proofs use is the official eigenvalue. -/
theorem loopEigen_eq_encirclingValue {R : Type*} [CommRing R] (A : Rˣ) (k : ℕ) :
    Canon.Skein.Encircling.loopEigen A k = KauffmanBracket.encirclingValue A k := by
  rw [Canon.Skein.Encircling.loopEigen, KauffmanBracket.encirclingValue, neg_add']

end Published2.Links.EncirclingLoop
