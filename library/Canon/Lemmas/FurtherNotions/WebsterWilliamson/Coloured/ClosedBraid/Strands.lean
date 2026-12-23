import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.ClosedBraid.Blocks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.CrossingCell
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LevelMove

/-!
# The strands of a coloured braid as blocks

The partition into intervals, whose lengths are the colours of the strands, has the strands as
blocks. At a letter the two strands merge in one block.

## Main results

* `WebsterWilliamson.isBlocks_strand`: the strands are the blocks.
* `WebsterWilliamson.submatrix_strand_hi`: the block of the two strands of a letter, for a matrix
  that is block diagonal for the single strands.
-/

open Matrix Soergel Braid.BraidGroup

noncomputable section

namespace WebsterWilliamson

variable {N n : ℕ} {κ : Fin n → ℕ}

theorem InStrand.eq {s s' : Fin n} {p : ℕ} (h : InStrand κ s p) (h' : InStrand κ s' p) :
    s = s' := by
  by_contra hs
  wlog hlt : s < s' generalizing s s'
  · exact this h' h (Ne.symm hs) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hs))
  have := Finset.sum_le_sum_of_subset (f := κ)
    (show Finset.Iic s ⊆ Finset.Iio s' from fun r hr ↦
      Finset.mem_Iio.2 ((Finset.mem_Iic.1 hr).trans_lt hlt))
  exact (h.2.trans_le this).not_ge h'.1

/-- The indices of the strands are the blocks of the partition into intervals. -/
theorem isBlocks_strand {ι : Type*} [Finite ι] {m : ι → ℕ} {f : ι → Fin n}
    (hf : Function.Injective f) (hm : ∀ i, κ (f i) = m i) (h₀ : ∀ q ∉ Set.range f, κ q = 0)
    (hN : ∑ r, κ r = N) : blockSubgroup.IsBlocks (intervals (N := N) (colourStarts κ))
      fun i ↦ strand κ (f i) (hm i) hN := by
  have := Fintype.ofFinite ι
  have h (i) (j : Fin (m i)) : InStrand κ (f i) (strand κ (f i) (hm i) hN j) :=
    (inStrand_iff (hm i) hN _).2 ⟨j, rfl⟩
  have hi : Function.Injective fun x : Σ i, Fin (m i) ↦ strand κ (f x.1) (hm x.1) hN x.2 := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hij
    obtain rfl : i = i' := hf (InStrand.eq (h i j) (congr(($hij : ℕ)) ▸ h i' j'))
    exact congrArg _ ((strand κ (f i) (hm i) hN).injective hij)
  refine ⟨fun i j q hq ↦ ?_, fun i j j' ↦ intervals_eq_of_inStrand (h i j) (h i j'), hi,
    fun q ↦ ?_⟩
  · exact (inStrand_iff (hm i) hN q).1 (.of_intervals_eq subset_rfl hN (h i j) hq)
  · obtain ⟨⟨i, j⟩, hij⟩ := ((Fintype.bijective_iff_injective_and_card _).2 ⟨hi, by
      rw [Fintype.card_sigma, Fintype.card_fin, ← hN]
      simp_rw [Fintype.card_fin]
      exact Fintype.sum_of_injective f hf _ _ h₀ fun i ↦ (hm i).symm⟩).2 q
    exact ⟨i, j, hij⟩

theorem strand_congr {ν : Fin n → ℕ} (h : κ = ν) {q : Fin n} {m : ℕ} (hm : κ q = m) (hm' : ν q = m)
    (hκ : ∑ r, κ r = N) (hν : ∑ r, ν r = N) : strand κ q hm hκ = strand ν q hm' hν := by
  subst h
  rfl

theorem sum_Iio_hi_levelColours (ν : Fin n → ℕ) (j : Fin (n - 1)) :
    ∑ r ∈ Finset.Iio (hi n j), levelColours ν j 0 r = ∑ r ∈ Finset.Iio (lo n j), ν r := by
  rw [sum_Iio_hi, levelColours_lo, sum_levelColours (Nat.zero_le _) (lo_lt_hi j).ne, add_zero]

section Letter

variable {ν : Fin n → ℕ} {j : Fin (n - 1)} {m : ℕ} (hN : ∑ r, ν r = N) (hκ : ∑ r, κ r = N)
  (h : κ = levelColours ν j 0)

include h

theorem colourStarts_subset : colourStarts κ ⊆ colourStarts ν := by
  rw [h, colourStarts_levelColours (Nat.zero_le _)]
  rintro c (rfl | ⟨r, -, rfl⟩)
  exacts [⟨lo n j, rfl⟩, ⟨r, rfl⟩]

theorem strand_eq_of_ne {q : Fin n} (hq : q ≠ hi n j) (hm : κ q = m) (hm' : ν q = m) :
    strand κ q hm hκ = strand ν q hm' hN := by
  subst h
  exact Function.Embedding.ext fun x ↦
    Fin.ext (congrArg (· + (x : ℕ)) (sum_levelColours (Nat.zero_le _) hq))

/-- The merged strands of a letter have the matrices of the two strands as blocks. -/
theorem submatrix_strand_hi {A : Type*} [CommRing A]
    (M : blockSubgroup (intervals (N := N) (colourStarts ν)) A) {a a' : ℕ} (h' : a + a' = m)
    (ha : ν (lo n j) = a) (ha' : ν (hi n j) = a') (hm : κ (hi n j) = m)
    {G : GL (Fin a) A × GL (Fin a') A}
    (hG : M.1.1.submatrix (strand ν (lo n j) ha hN) (strand ν (lo n j) ha hN) = G.1.1)
    (hG' : M.1.1.submatrix (strand ν (hi n j) ha' hN) (strand ν (hi n j) ha' hN) = G.2.1) :
    M.1.1.submatrix (strand κ (hi n j) hm hκ) (strand κ (hi n j) hm hκ) = (blocks h' G).1 := by
  subst h
  have h₁ := sum_Iio_hi_levelColours ν j
  refine submatrix_eq_blocks M h' (fun x ↦ Fin.ext ?_) (fun x ↦ Fin.ext ?_) (fun x x' hx ↦ ?_)
    hG hG'
  · exact congrArg (· + (x : ℕ)) h₁
  · change ∑ r ∈ Finset.Iio (hi n j), levelColours ν j 0 r + (a + x) = _ + (x : ℕ)
    rw [h₁, sum_Iio_hi, ha, add_assoc]
  · refine (lo_lt_hi j).ne (InStrand.eq ((inStrand_iff ha hN _).2 ⟨x, rfl⟩)
      (.of_intervals_eq subset_rfl hN ((inStrand_iff ha' hN _).2 ⟨x', rfl⟩) hx.symm))

end Letter

end WebsterWilliamson
