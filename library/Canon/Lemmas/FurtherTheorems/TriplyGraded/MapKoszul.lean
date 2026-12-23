import Canon.Lemmas.KhovanovRozansky.Rasmussen.Differentials
import Canon.Lemmas.KhovanovRozansky.Rasmussen.OuterProjection

/-!
# Ring homomorphisms and Koszul pairs

The second entries of the Koszul pairs of a closed braid only depend on the differences of the
values of the marks. So a homomorphism of rings that is compatible with these differences carries
the second entries over one ring to those over the other, and it commutes with the contractions.

## Main results

* `FurtherTheorems.TriplyGraded.map_rowPair_snd`
* `FurtherTheorems.TriplyGraded.map_contract`
-/

open KhovanovRozansky KhovanovRozansky.Rasmussen

namespace FurtherTheorems.TriplyGraded

variable {A B F : Type*} [CommRing A] [CommRing B] [FunLike F A B] [RingHomClass F A B] {f : F}

section Marks

variable (n : ℕ) {m : ℕ} {w : List (Fin (m - 1) × Bool)} {x : Mark w → A} {y : Mark w → B}

/-- The second entry of a Koszul pair only depends on the differences of the values of the marks. -/
theorem map_rowPair_snd (h : ∀ r r', f (x r) - f (x r') = y r - y r') (ε : Fin w.length → Bool)
    (r : Mark w) : f (rowPair n w x ε r).2 = (rowPair n w y ε r).2 := by
  by_cases h0 : (ofLex r).1 = 0
  · have hr : r = toLex (0, (ofLex r).2) := by
      apply ofLex.injective
      exact Prod.ext h0 rfl
    rw [hr, rowPair_zero, rowPair_zero]
    exact (map_sub f _ _).trans (h _ _)
  · obtain ⟨j, s, rfl⟩ := exists_eq_below_of_ne_zero w h0
    rw [rowPair_below_snd, rowPair_below_snd]
    split_ifs
    · simp only [map_sub, map_add]
      linear_combination h (below w j (leftPos (w.get j).1)) (above w j (rightPos (w.get j).1)) +
        h (below w j (rightPos (w.get j).1)) (above w j (leftPos (w.get j).1))
    · rw [map_mul, map_sub, map_sub, h, h]
    · rw [map_sub, h]
    · rw [map_sub, h]

end Marks

/-- A ring homomorphism commutes with the contractions. -/
theorem map_contract {ι : Type*} [LinearOrder ι] [Fintype ι] (f : F) (b : ι → A)
    (z : Finset ι → A) (I : Finset ι) :
    f (contract b z I) = contract (fun r => f (b r)) (fun J => f (z J)) I := by
  rw [contract_coeff, contract_coeff, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_mul, koszulSign, koszulSign, map_pow, map_neg, map_one]

end FurtherTheorems.TriplyGraded
