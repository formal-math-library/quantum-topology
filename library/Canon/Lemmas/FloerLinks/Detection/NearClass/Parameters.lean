/-
Lemmas only: parameters along a closed chain.
-/
import Canon.Lemmas.Grid.ClosedBraid
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Parameters along a closed chain

Angles with a relation between successive ones, up to whole turns, lift to a sequence that grows by
a whole number of turns over a period.  Such a sequence has running maxima.

## Main results

* `FloerLinks.Detection.exists_lift`: the lift.
* `FloerLinks.Detection.exists_runningMax`: running maxima.
-/

namespace FloerLinks.Detection

/-- **Lifting angles of a periodic chain.**  If successive angles are related after a whole number
of turns, by a relation that whole turns keep, there is a lift related in every step. -/
theorem exists_lift {N : ℕ} (τ : ℤ → ℝ) (hτ : ∀ i, τ (i + N) = τ i) (r : ℝ → ℝ → Prop)
    (hr : ∀ a b (z : ℤ), r a b → r (a + z * (2 * Real.pi)) (b + z * (2 * Real.pi)))
    (h : ∀ i, ∃ z : ℤ, r (τ i) (τ (i + 1) + z * (2 * Real.pi))) :
    ∃ (θ : ℤ → ℝ) (q : ℤ), (∀ i, ∃ z : ℤ, θ i = τ i + z * (2 * Real.pi)) ∧
      (∀ i, r (θ i) (θ (i + 1))) ∧ ∀ i, θ (i + N) = θ i + q * (2 * Real.pi) := by
  choose z hz using h
  -- the same turns in every period
  set z' : ℤ → ℤ := fun i => z (i % N)
  have hper : Function.Periodic τ (N : ℤ) := hτ
  have hz' : ∀ i, r (τ i) (τ (i + 1) + z' i * (2 * Real.pi)) := fun i => by
    have e₁ : τ (i % N) = τ i := by
      rw [Int.emod_def, mul_comm]
      exact hper.sub_int_mul_eq _
    have e₂ : τ (i % N + 1) = τ (i + 1) := by
      rw [Int.emod_def, mul_comm, sub_add_eq_add_sub]
      exact hper.sub_int_mul_eq _
    simpa [z', e₁, e₂] using hz (i % N)
  have hzper : ∀ i, z' (i + N) = z' i := fun i => by simp [z']
  obtain ⟨Z, hZ⟩ := Grid.Diagram.exists_forall_add_one_eq_add z'
  have hconst : ∀ i, Z (i + N) - Z i = Z N - Z 0 := fun i => by
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [show (i : ℤ) + 1 + N = i + N + 1 by ring, hZ, hZ, hzper]
      omega
    | pred i ih =>
      have h1 := hZ (-i - 1)
      have h2 := hZ (-i - 1 + N)
      rw [show (-(i : ℤ) - 1 + 1) = -i by ring] at h1
      rw [show (-(i : ℤ) - 1 + N + 1) = -i + N by ring, hzper] at h2
      omega
  refine ⟨fun i => τ i + Z i * (2 * Real.pi), Z N - Z 0, fun i => ⟨Z i, rfl⟩, fun i => ?_,
    fun i => ?_⟩
  · show r (τ i + Z i * (2 * Real.pi)) (τ (i + 1) + Z (i + 1) * (2 * Real.pi))
    rw [hZ, Int.cast_add, add_mul, add_comm (Z i * (2 * Real.pi) : ℝ), ← add_assoc]
    exact hr _ _ (Z i) (hz' i)
  · show τ (i + N) + Z (i + N) * (2 * Real.pi) =
      τ i + Z i * (2 * Real.pi) + (Z N - Z 0 : ℤ) * (2 * Real.pi)
    have e : Z (i + N) = Z i + (Z N - Z 0) := by
      have := hconst i
      omega
    rw [hτ, e]
    push_cast
    ring

/-- **Running maxima** of a sequence that does not fall over a period. -/
theorem exists_runningMax {N : ℕ} (hN : 0 < N) {θ : ℤ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hθ : ∀ i, θ (i + N) = θ i + T) :
    ∃ θ' : ℤ → ℝ, (∀ i, θ' (i + N) = θ' i + T) ∧ (∀ i, θ' i ≤ θ' (i + 1)) ∧
      (∀ i l, l ≤ i → θ l ≤ θ' i) ∧ ∀ i, ∃ l ≤ i, θ' i = θ l := by
  have hne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.2 hN⟩
  set θ' : ℤ → ℝ := fun i => (Finset.range N).sup' hne fun t => θ (i - t)
  have hatt : ∀ i, ∃ l ≤ i, θ' i = θ l := fun i => by
    obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup' hne fun t : ℕ => θ (i - t)
    exact ⟨i - t, by omega, ht⟩
  have hback : ∀ (j : ℕ) i, θ (i - (j * N : ℕ)) ≤ θ i := fun j i => by
    induction j with
    | zero => simp
    | succ j ih =>
      refine le_trans ?_ ih
      have e := hθ (i - ((j + 1) * N : ℕ))
      rw [show i - (((j + 1) * N : ℕ) : ℤ) + N = i - ((j * N : ℕ) : ℤ) by push_cast; ring] at e
      linarith
  have hle : ∀ i l, l ≤ i → θ l ≤ θ' i := fun i l hl => by
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = i - l := ⟨(i - l).toNat, by omega⟩
    have h₁ := hback (d / N) (i - (d % N : ℕ))
    have e : i - ((d % N : ℕ) : ℤ) - ((d / N * N : ℕ) : ℤ) = l := by
      have := Nat.div_add_mod' d N
      omega
    rw [e] at h₁
    exact h₁.trans (Finset.le_sup' (fun t : ℕ => θ (i - t))
      (Finset.mem_range.2 (Nat.mod_lt _ hN)))
  refine ⟨θ', fun i => le_antisymm ?_ ?_, fun i => ?_, hle, hatt⟩
  · obtain ⟨l, hl, e⟩ := hatt (i + N)
    have h := hle i (l - N) (by omega)
    have e' := hθ (l - N)
    rw [sub_add_cancel] at e'
    linarith
  · obtain ⟨l, hl, e⟩ := hatt i
    have := hle (i + N) (l + N) (by omega)
    linarith [hθ l]
  · obtain ⟨l, hl, e⟩ := hatt i
    exact e ▸ hle (i + 1) l (by omega)

end FloerLinks.Detection
