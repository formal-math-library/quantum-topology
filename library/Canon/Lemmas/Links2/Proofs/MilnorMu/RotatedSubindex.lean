/-
The sequences over which the indeterminacy of Milnor's numbers is formed.
-/
import Canon.Lemmas.Knot.MilnorMuDivisibility

/-!
# Rotated subsequences and the indeterminacy of Milnor's numbers

The number `Δ(I)` of a family of words is the greatest common divisor of the numbers `μ(J)` over a
list of sequences `J`.  The rotated proper subsequences of `I` that the proofs speak of are exactly
the members of this list, so an integer divides the numbers of all of them exactly when it divides
`Δ(I)`.

## Main results

* `Published2.Links.MilnorMu.isRotatedSubindex_iff_mem`
* `Published2.Links.MilnorMu.dvd_milnorDelta_iff_forall_isRotatedSubindex`
* `Published2.Links.MilnorMu.dvdSubindices_iff_dvd_milnorDelta`
-/

namespace Published2.Links.MilnorMu

open FreeGroup Knot

variable {ι : Type*}

/-- The rotated proper subsequences of `I` with at least two entries are the members of the list
over which `Δ(I)` is formed: the cyclic permutations of the proper sublists with at least two
entries. -/
theorem isRotatedSubindex_iff_mem {I J : List ι} :
    IsRotatedSubindex I J ↔
      J ∈ (I.sublists.filter fun J => 2 ≤ J.length ∧ J.length < I.length).flatMap
        List.cyclicPermutations := by
  simp only [List.mem_flatMap, List.mem_filter, List.mem_sublists, decide_eq_true_eq,
    List.mem_cyclicPermutations_iff]
  exact ⟨fun ⟨h2, K, hK, hKI, hKJ⟩ => ⟨K, ⟨hK, hKJ.perm.length_eq ▸ h2, hKI⟩, hKJ.symm⟩,
    fun ⟨K, ⟨hK, h2, hKI⟩, hJK⟩ => ⟨hJK.perm.length_eq ▸ h2, K, hK, hKI, hJK.symm⟩⟩

/-- For every family of words, `Δ(I)` is the greatest common divisor of the numbers `μ(J)` of the
rotated proper subsequences `J` of `I`. -/
theorem dvd_milnorDelta_iff_forall_isRotatedSubindex (w : ι → FreeGroup ι) (I : List ι) (d : ℕ) :
    d ∣ milnorDelta w I ↔ ∀ J, IsRotatedSubindex I J → (d : ℤ) ∣ milnorMu w J := by
  simp only [milnorDelta, dvd_foldr_gcd_iff, List.forall_mem_map, ← isRotatedSubindex_iff_mem,
    Int.natCast_dvd]

/-- An integer divides the coefficients that belong to the rotated proper subsequences of `I`
exactly when it divides `Δ(I)`. -/
theorem dvdSubindices_iff_dvd_milnorDelta (w : ι → FreeGroup ι) (I : List ι) (d : ℤ) :
    DvdSubindices d w I ↔ d ∣ milnorDelta w I := by
  rw [← Int.natAbs_dvd, Int.natCast_dvd_natCast, intCast_dvd_milnorDelta_iff]
  simp only [DvdSubindices, Int.natAbs_dvd]

end Published2.Links.MilnorMu
