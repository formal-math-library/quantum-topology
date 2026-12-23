import Canon.Lemmas.FockGoncharov.Atlas.TripleNormalForm

/-!
# The vertex functions of a triple of flags

The vertex functions of a generic triple are not zero, and those of a rotated triple are those of
the triple at the rotated weights.

## Main statements

* `GarsideBaxter.DonaldsonThomas.vertexCoordinate_rotate`: rotations.
* `GarsideBaxter.DonaldsonThomas.vertexCoordinate_ne_zero`: non-vanishing.
-/

open FockGoncharov
open scoped MatrixGroups

namespace GarsideBaxter.DonaldsonThomas

variable {K : Type*} [Field K] {m : ℕ}

/-- The vertex functions of a rotated triple. -/
theorem vertexCoordinate_rotate (G : Fin 3 → Flag K m) (k : Fin 3) {a : Fin 3 → ℕ}
    (hsum : a 0 + a 1 + a 2 = m) (hpos : ∀ i, a i ≠ 0) :
    vertexCoordinate (fun i => G (k + i)) a = vertexCoordinate G fun i => a (i - k) := by
  have key : ∀ (G : Fin 3 → Flag K m) (a : Fin 3 → ℕ), a 0 + a 1 + a 2 = m → (∀ i, a i ≠ 0) →
      vertexCoordinate (fun i => G (1 + i)) a = vertexCoordinate G fun i => a (i - 1) := by
    intro G a hsum hpos
    choose g hg using fun i => QuotientGroup.mk_surjective (G i)
    obtain rfl : G = fun i => (g i : Flag K m) := funext fun i => (hg i).symm
    have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2
    rw [vertexCoordinate_eq_frameVertexRatio (fun i => g (1 + i)) a hsum hpos,
      vertexCoordinate_eq_frameVertexRatio g _ ?_ fun i => hpos _]
    · have e : (fun i => (g (1 + i) : Matrix (Fin m) (Fin m) K)) =
          rotateFrames fun i => (g i : Matrix (Fin m) (Fin m) K) :=
        funext fun i => by simp only [rotateFrames, add_comm]
      rw [e, show a 2 = a ((0 : Fin 3) - 1) from rfl]
      exact frameVertexRatio_rotateFrames _ (Nat.pos_of_ne_zero (hpos _))
        (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero h1)
        (show a 2 + a 0 + a 1 = m by omega)
    · show a 2 + a 0 + a 1 = m
      omega
  fin_cases k
  · simp
  · exact key G a hsum hpos
  · have h := key (fun i => G (1 + i)) a hsum hpos
    rw [key G (fun i => a (i - 1)) ?_ fun i => hpos _] at h
    · convert h using 2
      · funext i
        exact congrArg G (by fin_cases i <;> rfl)
      · funext i
        exact congrArg a (by fin_cases i <;> rfl)
    · show a 2 + a 0 + a 1 = m
      omega

/-- The vertex functions of a generic triple do not vanish. -/
theorem vertexCoordinate_ne_zero {S : Fin 3 → Flag K m} (hS : IsGenericTriple S)
    (a : TripleIndex m) : vertexCoordinate S a.1 ≠ 0 := by
  choose g hg using fun i => QuotientGroup.mk_surjective (S i)
  obtain rfl : S = fun i => (g i : Flag K m) := funext fun i => (hg i).symm
  obtain ⟨hs, hpos⟩ := Finset.mem_filter.1 a.2
  rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at hs
  have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2
  rw [vertexCoordinate_eq_frameVertexRatio g _ hs hpos]
  have := frameVertexRatio_ne_zero ((isGenericFrames_iff g).2 hS) (a.1 0 - 1) (a.1 1 - 1)
    (a.1 2 - 1) (by omega)
  rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega),
    Nat.sub_add_cancel (by omega)] at this

end GarsideBaxter.DonaldsonThomas
