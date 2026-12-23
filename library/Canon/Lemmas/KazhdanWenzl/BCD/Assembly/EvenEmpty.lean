import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Fusion

/-!
# No ortho-symplectic parameters of even rank

For even `N` the relations `r = q ^ (N - 1)` of `O(N)` and `r⁻¹ = q ^ (2 * M + 1)` of `Sp(M)`
give `(q ^ 2) ^ (N / 2 + M) = 1`, which the order of `q ^ 2` forbids.

* `TubaWenzl.not_isFusionParameter_orthoSymplecticLabels`: no parameter pair.
* `TubaWenzl.odd_of_isFusionTriple_orthoSymplecticLabels`: a fusion triple forces `N` to be odd.
-/

namespace TubaWenzl

/-- For even `N` the ortho-symplectic label set has no parameter pair. -/
theorem not_isFusionParameter_orthoSymplecticLabels {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (he : Even N) (q r : ℂ) : ¬IsFusionParameter (orthoSymplecticLabels N M) q r := by
  intro h
  rw [← labelSet_true_false] at h
  obtain ⟨l, hl, ⟨-, hNl, hr⟩, hMl, hr'⟩ := exists_bounds_of_isFusionParameter hN hM h
  obtain rfl : r = q ^ (N - 1) := hr.resolve_right fun hr => Nat.not_odd_iff_even.2 he hr.1
  rw [neg_inj] at hr'
  have hq : q ≠ 0 := fun h0 => by
    have := hl.ne_zero (by omega)
    simp [h0] at this
  obtain ⟨k, rfl⟩ := he
  refine hl.pow_ne_one_of_pos_of_lt (l := k + M) (by omega) (by omega) ?_
  rw [← pow_mul, show 2 * (k + M) = k + k - 1 + (2 * M + 1) by omega, pow_add, ← hr']
  exact mul_inv_cancel₀ (pow_ne_zero _ hq)

/-- A fusion triple of an ortho-symplectic label set forces `N` to be odd. -/
theorem odd_of_isFusionTriple_orthoSymplecticLabels {N M : ℕ}
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ orthoSymplecticLabels N M) (q r γ : ℂ)
    (h : IsFusionTriple (orthoSymplecticLabels N M) q r γ) : Odd N := by
  obtain ⟨hN, hM⟩ := three_le_of_forall_card_three (o := true) (o' := false)
    (by rwa [labelSet_true_false])
  refine Nat.not_even_iff_odd.1 fun he => ?_
  rcases h.2.2.2.2.2 with h | h <;>
    exact not_isFusionParameter_orthoSymplecticLabels hN hM he _ _ h

end TubaWenzl
