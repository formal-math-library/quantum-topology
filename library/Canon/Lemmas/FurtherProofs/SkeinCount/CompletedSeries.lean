/-
The elements of the completed skein are series in `z`.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Completion
import Canon.Lemmas.Homfly.AnnulusMulLaws

/-!
# Series in the completed skein

## Main results

* `SkeinCount.exists_eq_sum`: a series whose terms have higher and higher order has a sum.
* `SkeinCount.exists_eq_series`: every element is a series `∑ zⁿ xₙ`, bounded below, of combinations
  `xₙ` of framed links over `ℚ[a^±]`.
-/

noncomputable section

namespace SkeinCount

open Set Homfly

variable {F : Set ℂ}

/-- An element of the completed skein is determined by its classes modulo large powers of `z`. -/
theorem completedSkein_ext {x x' : CompletedSkein F} (M : ℤ)
    (h : ∀ N : ℕ, x.1 (M + N) = x'.1 (M + N)) : x = x' := by
  refine Subtype.ext (funext fun N => ?_)
  have hN : N ≤ M + (N - M).toNat := by omega
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (x.1 (M + (N - M).toNat))
  rw [x.2 N _ hN y hy.symm, x'.2 N _ hN y (h _ ▸ hy.symm)]

/-- **A series whose terms have higher and higher order in `z` has a sum** in the completed
skein. -/
theorem exists_eq_sum (M : ℤ) {y : ℕ → CountSkein F}
    (hy : ∀ n : ℕ, y n ∈ orderSubgroup F (M + n)) : ∃ x : CompletedSkein F, ∀ N : ℕ,
      x.1 (M + N) = (∑ n ∈ Finset.range N, y n : CountSkein F) := by
  have hle : ∀ {N : ℤ} {m n : ℕ}, N ≤ M + m → m ≤ n → (∑ k ∈ Finset.range n, y k) -
      ∑ k ∈ Finset.range m, y k ∈ orderSubgroup F N := fun {N m n} hN hmn => by
    rw [← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]
    exact sum_mem fun k hk => orderSubgroup_antitone F (by
      have := (Finset.mem_Ico.1 hk).1
      omega) (hy k)
  refine ⟨⟨fun N => (∑ n ∈ Finset.range (N - M).toNat, y n : CountSkein F), fun K N h a ha => ?_⟩,
    fun N => by simp⟩
  have h1 := orderSubgroup_antitone F h (QuotientAddGroup.eq.1 ha)
  have h2 := hle (N := K) (m := (K - M).toNat) (n := (N - M).toNat) (by omega) (by omega)
  refine QuotientAddGroup.eq.2 ?_
  have := add_mem h1 h2
  rwa [show ∀ a b c : CountSkein F, -b + a + (b - c) = -c + a by intros; abel] at this

/-- The term of order `n` of a series: `zⁿ` times a combination of framed links over `ℚ[a^±]`. -/
def seriesTerm (n : ℤ) (c : ClosedLink F →₀ LaurentPolynomial ℚ) : CountSkein F :=
  c.sum fun L p => (HahnSeries.single n p : Scalars) • linkClass L

/-- The term of order `n` is additive in the combination. -/
theorem seriesTerm_add (n : ℤ) (c c' : ClosedLink F →₀ LaurentPolynomial ℚ) :
    seriesTerm n (c + c') = seriesTerm n c + seriesTerm n c' := by
  classical
  exact Finsupp.sum_add_index' (fun L => by rw [HahnSeries.single_eq_zero, zero_smul])
    fun L p q => by rw [HahnSeries.single_add, add_smul]

/-- Every element of the skein has some order. -/
theorem exists_mem_orderSubgroup (y : CountSkein F) : ∃ N, y ∈ orderSubgroup F N := by
  induction y using ClosedSkein.induction_mk with
  | zero => exact ⟨0, zero_mem _⟩
  | add a b ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    exact ⟨min m n, add_mem (orderSubgroup_antitone F (min_le_left _ _) hm)
      (orderSubgroup_antitone F (min_le_right _ _) hn)⟩
  | smul r L => exact ⟨r.order, AddSubgroup.subset_closure
      ⟨L, r, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn, rfl⟩⟩

/-- An element of order at least `N` begins with a term of order `N`. -/
theorem exists_sub_seriesTerm_mem {N : ℤ} {y : CountSkein F} (hy : y ∈ orderSubgroup F N) :
    ∃ c, y - seriesTerm N c ∈ orderSubgroup F (N + 1) := by
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨L, r, hr, rfl⟩ := hy
    refine ⟨Finsupp.single L (r.coeff N), AddSubgroup.subset_closure
      ⟨L, r - HahnSeries.single N (r.coeff N), fun n hn => ?_, ?_⟩⟩
    · rw [HahnSeries.coeff_sub]
      rcases eq_or_ne n N with rfl | hne
      · rw [HahnSeries.coeff_single_same, sub_self]
      · rw [HahnSeries.coeff_single_of_ne hne, hr n (by omega), sub_zero]
    · rw [seriesTerm, Finsupp.sum_single_index (by rw [HahnSeries.single_eq_zero, zero_smul]),
        sub_smul]
  | zero => exact ⟨0, by rw [seriesTerm, Finsupp.sum_zero_index, sub_zero]; exact zero_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨c', hc'⟩ := hb
    exact ⟨c + c', by rw [seriesTerm_add, add_sub_add_comm]; exact add_mem hc hc'⟩
  | neg a _ ha =>
    obtain ⟨c, hc⟩ := ha
    refine ⟨-c, ?_⟩
    rw [show seriesTerm N (-c) = -seriesTerm N c from eq_neg_of_add_eq_zero_left (by
      rw [← seriesTerm_add, neg_add_cancel, seriesTerm, Finsupp.sum_zero_index]), sub_neg_eq_add,
      neg_add_eq_sub]
    have h := neg_mem hc
    rwa [neg_sub] at h

/-- **Every element of the completed skein is a series**, bounded below, whose terms are powers of
`z` times combinations of framed links over `ℚ[a^±]`. -/
theorem exists_eq_series (x : CompletedSkein F) :
    ∃ (M : ℤ) (c : ℕ → ClosedLink F →₀ LaurentPolynomial ℚ), ∀ N : ℕ,
      x.1 (M + N) = (∑ n ∈ Finset.range N, seriesTerm (M + n) (c n) : CountSkein F) := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (x.1 0)
  obtain ⟨M, hM⟩ := exists_mem_orderSubgroup y
  have hM' := orderSubgroup_antitone F (min_le_left M 0) hM
  have h0 : x.1 (min M 0) = 0 := (x.2 _ 0 (min_le_right M 0) y hy.symm).trans
    ((QuotientAddGroup.eq_zero_iff y).2 hM')
  generalize min M 0 = M at h0
  have hstep : ∀ (N : ℕ) (s : CountSkein F), ∃ c, x.1 (M + N) = s →
      x.1 (M + (N + 1 : ℕ)) = (s + seriesTerm (M + N) c : CountSkein F) := fun N s => by
    by_cases hs : x.1 (M + N) = s
    · obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (x.1 (M + (N + 1 : ℕ)))
      have h1 : -s + t ∈ orderSubgroup F (M + N) := QuotientAddGroup.eq.1
        (hs.symm.trans (x.2 _ _ (by push_cast; omega) t ht.symm))
      obtain ⟨c, hc⟩ := exists_sub_seriesTerm_mem h1
      refine ⟨c, fun _ => ht ▸ (QuotientAddGroup.eq.2 ?_).symm⟩
      rw [neg_add, add_right_comm, ← sub_eq_add_neg, Nat.cast_succ, ← add_assoc]
      exact hc
    · exact ⟨0, fun h => absurd h hs⟩
  choose c hc using hstep
  let s : ℕ → CountSkein F := fun N => N.rec 0 fun n s => s + seriesTerm (M + n) (c n s)
  have hs : ∀ N, s N = ∑ n ∈ Finset.range N, seriesTerm (M + n) (c n (s n)) := fun N => by
    induction N with
    | zero => rfl
    | succ N ih => rw [Finset.sum_range_succ, ← ih]
  refine ⟨M, fun n => c n (s n), fun N => ?_⟩
  rw [← hs]
  induction N with
  | zero => rw [Nat.cast_zero, add_zero, h0]; rfl
  | succ N ih => exact hc N _ ih

end SkeinCount
