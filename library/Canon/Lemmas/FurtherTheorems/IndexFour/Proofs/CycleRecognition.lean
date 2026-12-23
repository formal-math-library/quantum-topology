import Canon.Lemmas.FurtherTheorems.IndexFour.CycleCount
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.Recognition

/-!
# Recognising the cycles and the diagrams of type `D` from their closed walks

If a principal graph of index four has the closed walks of a cycle of even length or of the
two-sided path, it is this graph, and likewise for the extended and the infinite diagrams of type
`D`, which have half as many closed walks.

## Main results

* `FurtherTheorems.IndexFour.isomorphic_of_cycleCount`: the cycles and the two-sided path.
* `FurtherTheorems.IndexFour.isomorphic_of_two_mul_cycleCount`: the diagrams of type `D`.
-/

open PointedGraph Subfactor

namespace FurtherTheorems.IndexFour

universe u v

/-- Isomorphic pointed graphs have the same closed walks. -/
theorem walkCount_base_of_isomorphic {V W : Type*} {Γ : PointedGraph V} {D : PointedGraph W}
    (h : Γ.Isomorphic D) (n : ℕ) : Γ.walkCount n Γ.base = D.walkCount n D.base := by
  obtain ⟨e, he, hadj⟩ := h
  rw [← he, Γ.walkCount_congr D e he hadj]

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {V : Type v} {Γ : PointedGraph V}

/-- No closed walk on a principal graph has odd length. -/
theorem walkCount_odd_eq_zero (hΓ : N.IsPrincipalGraph M Γ) {k : ℕ} (hk : Odd k) :
    Γ.walkCount k Γ.base = 0 := by
  obtain ⟨c, hc, h⟩ := exists_colour_of_isPrincipalGraph hΓ.2.2.2.2
  exact Γ.walkCount_eq_zero_of_colour c h hc k Γ.base (by rw [hc, decide_eq_true hk])

/-- A principal graph that is a cycle has even length. -/
theorem exists_even_of_isomorphic_affineDynkinA (hΓ : N.IsPrincipalGraph M Γ) {n : ℕ} (hn : 1 ≤ n)
    (h : Γ.Isomorphic (affineDynkinA n)) : ∃ m, 1 ≤ m ∧ n = 2 * m - 1 := by
  rcases Nat.even_or_odd n with he | ho
  · have h0 := walkCount_odd_eq_zero hΓ (he.add_one)
    rw [walkCount_base_of_isomorphic h, walkCount_affineDynkinA] at h0
    unfold stepCount at h0
    have h1 := Finset.sum_eq_zero_iff.1 h0 (n + 1) (Finset.mem_range.2 (by omega))
    rw [if_pos ?_, Nat.choose_self, smul_eq_mul, mul_one] at h1
    · exact absurd h1 one_ne_zero
    · change _ • (1 : ZMod (n + 1)) = 0
      rw [zsmul_one_eq_zero_iff]
      push_cast
      rw [show (2 * (n + 1 : ℤ) - (n + 1)) = n + 1 by ring]
  · obtain ⟨m, rfl⟩ := ho
    exact ⟨m + 1, by omega, by omega⟩

/-- The cycles and the two-sided path by their closed walks. -/
theorem isomorphic_of_cycleCount (hΓ : N.IsPrincipalGraph M Γ)
    (h4 : VonNeumannAlgebra.jonesIndex N M = 4) {n : ℕ}
    (h : ∀ k, Γ.walkCount (2 * k) Γ.base = cycleCount n k) :
    (1 ≤ n ∧ Γ.Isomorphic (affineDynkinA (2 * n - 1))) ∨
      (n = 0 ∧ Γ.Isomorphic dynkinAInftyInfty) := by
  have hb : BranchesAt Γ 0 := by
    refine ⟨fun j hj => by rw [Nat.le_zero.1 hj, walkCount_zero_eq], ?_⟩
    rw [h]
    exact lt_of_lt_of_le (by decide) (centralBinom_le_cycleCount n 1)
  rcases (isMarkedDiagram_of_isPrincipalGraph hΓ h4).cases_of_branchesAt hb with
    h1 | h1 | h1 | h1 | h1
  · rcases h1.2 with ⟨N', hN', h2⟩ | h2
    · obtain ⟨m, hm, rfl⟩ := exists_even_of_isomorphic_affineDynkinA hΓ hN' h2
      obtain rfl : n = m := eq_of_cycleCount_eq fun k _ => by
        rw [← h, walkCount_base_of_isomorphic h2, walkCount_affineDynkinA_base hm]
      exact .inl ⟨hm, h2⟩
    · obtain rfl : n = 0 := eq_of_cycleCount_eq fun k _ => by
        rw [← h, walkCount_base_of_isomorphic h2, walkCount_dynkinAInftyInfty_base]
      exact .inr ⟨rfl, h2⟩
  all_goals exact absurd h1.1 (by omega)

/-- The diagrams of type `D` by their closed walks. -/
theorem isomorphic_of_two_mul_cycleCount (hΓ : N.IsPrincipalGraph M Γ)
    (h4 : VonNeumannAlgebra.jonesIndex N M = 4) {m : ℕ} (hm : m ≠ 1)
    (h : ∀ k, 1 ≤ k → 2 * Γ.walkCount (2 * k) Γ.base = cycleCount m k) :
    (2 ≤ m ∧ Γ.Isomorphic (affineDynkinD (m + 2))) ∨ (m = 0 ∧ Γ.Isomorphic dynkinDInfty) := by
  have hb : BranchesAt Γ 1 := by
    have h1 := h 1 le_rfl
    have h2 := h 2 (by omega)
    rw [cycleCount_of_lt (by omega)] at h1
    have h3 := centralBinom_le_cycleCount m 2
    have e1 : Nat.centralBinom 1 = 2 := by decide
    have e2 : Nat.centralBinom 2 = 6 := by decide
    have e3 : stemClosed 1 = 1 := by decide
    have e4 : stemClosed (1 + 1) = 2 := by decide
    refine ⟨fun j hj => ?_, ?_⟩
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact walkCount_zero_eq
      · omega
    · rw [e4, show 1 + 1 = 2 from rfl]
      omega
  rcases (isMarkedDiagram_of_isPrincipalGraph hΓ h4).cases_of_branchesAt hb with
    h1 | h1 | h1 | h1 | h1
  · exact absurd h1.1 (by omega)
  · rcases h1.2 with ⟨N', hN', h2⟩ | h2
    · obtain ⟨l, rfl⟩ : ∃ l, N' = l + 2 := ⟨N' - 2, by omega⟩
      obtain rfl : m = l := eq_of_cycleCount_eq fun k hk => by
        rw [← h k hk, walkCount_base_of_isomorphic h2, walkCount_affineDynkinD_base (by omega) hk]
      exact .inl ⟨by omega, h2⟩
    · obtain rfl : m = 0 := eq_of_cycleCount_eq fun k hk => by
        rw [← h k hk, walkCount_base_of_isomorphic h2, walkCount_dynkinDInfty_base hk]
      exact .inr ⟨rfl, h2⟩
  all_goals exact absurd h1.1 (by omega)

end FurtherTheorems.IndexFour
