/-
Relative cycles with terms in a disjoint union.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.SumRange

/-!
# Relative cycles with terms in a disjoint union

## Main results

* `FurtherProofs.BlobGluing.exists_sub_of_disjoint`: if the cycles relative to `Q` with terms in
  one of the sets are relative boundaries, then so are those with terms in a disjoint union of the
  sets.
-/

universe w

namespace FurtherProofs.BlobGluing

variable {K : Type w} [Field K] {ι D : Type} {T : ChainComplex (ModuleCat.{w} K) ℕ}
  {φ : ∀ q, T.X q →ₗ[K] (D →₀ K)}

/-- Relative cycles whose terms lie in a disjoint union of sets. -/
theorem exists_sub_of_disjoint (hφ : ∀ q, Function.Injective (φ q)) {P : ι → Set D}
    (hP : ∀ i j d, d ∈ P i → d ∈ P j → i = j) (Q : Set D)
    (hfilter : ∀ q z i, (∀ d, φ q z d ≠ 0 → ∃ j, d ∈ P j) →
      ∃ z', ∀ d, (d ∈ P i → φ q z' d = φ q z d) ∧ (d ∉ P i → φ q z' d = 0))
    (hd : ∀ i q z, (∀ d, φ (q + 1) z d ≠ 0 → d ∈ P i) →
      ∀ d, φ q (T.d (q + 1) q z) d ≠ 0 → d ∈ P i)
    (hrel : ∀ i q z, (∀ d, φ q z d ≠ 0 → d ∈ P i) →
      (∀ d ∉ Q, φ (q - 1) (T.d q (q - 1) z) d = 0) →
        ∃ w, (∀ d, φ (q + 1) w d ≠ 0 → d ∈ P i) ∧ ∀ d ∉ Q, φ q (z - T.d (q + 1) q w) d = 0)
    {q : ℕ} {z : T.X q} (hz : ∀ d, φ q z d ≠ 0 → ∃ i, d ∈ P i)
    (hdz : ∀ d ∉ Q, φ (q - 1) (T.d q (q - 1) z) d = 0) :
    ∃ w, (∀ d, φ (q + 1) w d ≠ 0 → ∃ i, d ∈ P i) ∧
      ∀ d ∉ Q, φ q (z - T.d (q + 1) q w) d = 0 := by
  obtain ⟨I, y, hy, rfl⟩ := exists_sum_of_disjoint hφ hP hfilter hz
  have hdy (i) (d) (h : φ (q - 1) (T.d q (q - 1) (y i)) d ≠ 0) : d ∈ P i := by
    cases q with
    | zero => exact absurd (by rw [T.shape 0 (0 - 1) (by simp)]; simp) h
    | succ q => exact hd i q (y i) (hy i) d h
  have hI (i) (hi : i ∈ I) : ∃ w, (∀ d, φ (q + 1) w d ≠ 0 → d ∈ P i) ∧
      ∀ d ∉ Q, φ q (y i - T.d (q + 1) q w) d = 0 := by
    refine hrel i q (y i) (hy i) fun d hdQ => of_not_not fun h => h ?_
    have := hdz d hdQ
    rw [map_sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i] at this
    · exact this
    · exact fun j _ hj => of_not_not fun h' => hj (hP j i d (hdy j d h') (hdy i d h))
    · exact fun h' => absurd hi h'
  choose! w hw hw' using hI
  refine ⟨∑ i ∈ I, w i, fun d h => ?_, fun d hdQ => ?_⟩
  · rw [map_sum, Finsupp.finsetSum_apply] at h
    obtain ⟨i, hi, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨i, hw i hi d h⟩
  · rw [map_sum, ← Finset.sum_sub_distrib, map_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun i hi => hw' i hi d hdQ

end FurtherProofs.BlobGluing
