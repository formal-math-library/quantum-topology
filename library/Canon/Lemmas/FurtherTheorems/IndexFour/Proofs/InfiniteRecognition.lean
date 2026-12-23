import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.CycleRecognition

/-!
# Recognising the infinite principal graphs of index four

On a finite principal graph of index four the number of closed walks of length `2 k` at the base
grows like `4 ^ k`, by the dimension vector. The central binomial coefficients grow more slowly. So
a principal graph with at most that many closed walks is one of the three infinite ones, and its
closed walks of length two and four tell which.

## Main results

* `FurtherTheorems.IndexFour.isomorphic_dynkinAInfty_of_le`, `isomorphic_dynkinDInfty_of_le`.
-/

open PointedGraph Subfactor

namespace FurtherTheorems.IndexFour

universe u v

/-- The central binomial coefficients grow more slowly than the powers of four. -/
theorem centralBinom_sq_mul_le (k : ℕ) : k.centralBinom ^ 2 * (2 * k + 1) ≤ 16 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.succ_mul_centralBinom_succ k
    refine Nat.le_of_mul_le_mul_left (c := (k + 1) ^ 2) ?_ (by positivity)
    calc (k + 1) ^ 2 * ((k + 1).centralBinom ^ 2 * (2 * (k + 1) + 1))
        = ((k + 1) * (k + 1).centralBinom) ^ 2 * (2 * k + 3) := by ring
      _ = (k.centralBinom ^ 2 * (2 * k + 1)) * (4 * ((2 * k + 1) * (2 * k + 3))) := by
        rw [h]
        ring
      _ ≤ 16 ^ k * (4 * (4 * (k + 1) ^ 2)) := Nat.mul_le_mul ih (by nlinarith)
      _ = (k + 1) ^ 2 * 16 ^ (k + 1) := by ring

variable {V : Type v} {Γ : PointedGraph V}

/-- The weights of the ends of the walks of length `k` add up to `2 ^ k`. -/
theorem IsWeight.sum_walkCount [Fintype V] {f : V → ℝ} (hf : IsWeight Γ f) (k : ℕ) :
    ∑ v, (Γ.walkCount k v : ℝ) * f v = 2 ^ k := by
  classical
  induction k with
  | zero =>
    rw [Finset.sum_eq_single Γ.base (fun v _ hv => by rw [walkCount_zero, if_neg hv, Nat.cast_zero,
      zero_mul]) (fun h => absurd (Finset.mem_univ _) h), walkCount_zero_base, hf.base]
    simp
  | succ k ih =>
    have h : ∀ v, (Γ.walkCount (k + 1) v : ℝ) * f v =
        ∑ w, (Γ.walkCount k w : ℝ) * ((Γ.adj w v : ℝ) * f v) := fun v => by
      rw [Γ.walkCount_succ_eq_sum k v Finset.univ fun w _ => Finset.mem_univ w, Nat.cast_sum,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun w _ => by rw [Γ.adj_comm v w, Nat.cast_mul, mul_assoc]
    rw [Finset.sum_congr rfl fun v _ => h v, Finset.sum_comm, pow_succ', ← ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_sum, hf.eigen w Finset.univ fun v _ => Finset.mem_univ v]
    ring

/-- The closed walks on a finite graph with a weight. -/
theorem IsWeight.pow_le [Fintype V] {f : V → ℝ} (hf : IsWeight Γ f) (k : ℕ) :
    (4 : ℝ) ^ k ≤ Γ.walkCount (2 * k) Γ.base * ∑ v, f v ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun v => (Γ.walkCount k v : ℝ)) f
  rw [hf.sum_walkCount] at h
  rw [walkCount_two_mul]
  push_cast
  calc (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ _ := h

/-- A graph with a weight and few closed walks is infinite. -/
theorem IsWeight.infinite {f : V → ℝ} (hf : IsWeight Γ f)
    (h : ∀ k, 1 ≤ k → Γ.walkCount (2 * k) Γ.base ≤ k.centralBinom) : Infinite V := by
  by_contra hfin
  have := fintypeOfNotInfinite hfin
  set S := ∑ v, f v ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun v _ => sq_nonneg _
  have key : ∀ k : ℕ, 1 ≤ k → (2 * k + 1 : ℝ) ≤ S ^ 2 := by
    intro k hk
    have h1 : (4 : ℝ) ^ k ≤ k.centralBinom * S :=
      (hf.pow_le k).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (h k hk)) hS)
    have h2 : (k.centralBinom : ℝ) ^ 2 * (2 * k + 1) ≤ 16 ^ k := by
      exact_mod_cast centralBinom_sq_mul_le k
    have h3 : (0 : ℝ) < (k.centralBinom : ℝ) ^ 2 :=
      pow_pos (Nat.cast_pos.2 k.centralBinom_pos) 2
    refine le_of_mul_le_mul_left ?_ h3
    calc (k.centralBinom : ℝ) ^ 2 * (2 * k + 1) ≤ 16 ^ k := h2
      _ = (4 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (k.centralBinom * S) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = _ := by ring
  obtain ⟨n, hn⟩ := exists_nat_gt (S ^ 2)
  have := key (n + 1) (by omega)
  push_cast at this
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- **The infinite principal graphs of index `4`.** -/
theorem isomorphic_of_le_centralBinom (hΓ : N.IsPrincipalGraph M Γ)
    (h4 : VonNeumannAlgebra.jonesIndex N M = 4)
    (h : ∀ k, 1 ≤ k → Γ.walkCount (2 * k) Γ.base ≤ k.centralBinom) :
    Γ.Isomorphic dynkinAInfty ∨ Γ.Isomorphic dynkinAInftyInfty ∨ Γ.Isomorphic dynkinDInfty := by
  obtain ⟨f, hf⟩ := exists_isWeight hΓ h4
  have hinf := hf.infinite h
  have hfin : ∀ {n : ℕ} {D : PointedGraph (Fin n)}, ¬ Γ.Isomorphic D := fun {n D} ⟨e, _⟩ =>
    hinf.not_finite (Finite.of_equiv _ e.symm)
  rcases isMarkedDiagram_of_isPrincipalGraph hΓ h4 with
    ⟨n, -, h'⟩ | ⟨n, -, h'⟩ | h' | h' | h' | h' | h' | h'
  · exact absurd h' hfin
  · exact absurd h' hfin
  · exact absurd h' hfin
  · exact absurd h' hfin
  · exact absurd h' hfin
  · exact .inl h'
  · exact .inr (.inl h')
  · exact .inr (.inr h')

/-- **The one-sided path by its closed walks.** -/
theorem isomorphic_dynkinAInfty_of_le (hΓ : N.IsPrincipalGraph M Γ)
    (h4 : VonNeumannAlgebra.jonesIndex N M = 4)
    (h : ∀ k, 1 ≤ k → Γ.walkCount (2 * k) Γ.base ≤ k.centralBinom)
    (h1 : Γ.walkCount (2 * 1) Γ.base ≤ 1) (h2 : Γ.walkCount (2 * 2) Γ.base ≤ 2) :
    Γ.Isomorphic dynkinAInfty := by
  rcases isomorphic_of_le_centralBinom hΓ h4 h with h' | h' | h'
  · exact h'
  · rw [walkCount_base_of_isomorphic h', walkCount_dynkinAInftyInfty_base,
      cycleCount_of_lt (.inl rfl)] at h1
    exact absurd h1 (by decide)
  · have := walkCount_dynkinDInfty_base (k := 2) (by omega)
    rw [← walkCount_base_of_isomorphic h', cycleCount_of_lt (.inl rfl),
      show Nat.centralBinom 2 = 6 by decide] at this
    omega

/-- **The infinite diagram of type `D` by its closed walks.** -/
theorem isomorphic_dynkinDInfty_of_le (hΓ : N.IsPrincipalGraph M Γ)
    (h4 : VonNeumannAlgebra.jonesIndex N M = 4)
    (h : ∀ k, 1 ≤ k → Γ.walkCount (2 * k) Γ.base ≤ k.centralBinom)
    (h1 : Γ.walkCount (2 * 1) Γ.base ≤ 1) (h2 : 3 ≤ Γ.walkCount (2 * 2) Γ.base) :
    Γ.Isomorphic dynkinDInfty := by
  rcases isomorphic_of_le_centralBinom hΓ h4 h with h' | h' | h'
  · rw [walkCount_base_of_isomorphic h', walkCount_dynkinAInfty_two_mul] at h2
    exact absurd h2 (by decide)
  · rw [walkCount_base_of_isomorphic h', walkCount_dynkinAInftyInfty_base,
      cycleCount_of_lt (.inl rfl)] at h1
    exact absurd h1 (by decide)
  · exact h'

end FurtherTheorems.IndexFour
