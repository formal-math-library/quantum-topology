/-
Cycles in a staircase of levels of a filtered complex with a variable.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Tactic.Abel

/-!
# Cycles in staircases

Let `d` be a differential on a module with an element `u` of the ring, and let `L k`, `L' k` be
levels with `L' k ⊆ L (k + 1)`, as the levels `σ k`, `σ k + 1` of a filtration with a staircase
`σ` of steps at least one.  A *staircase cycle* is a pair of sequences `y k ∈ L k`, `x k ∈ L' k`
with `d x = 0` and `d (y k) = u (x k) - x (k - 1)`; its total `∑ u ^ k y k` is then a cycle of the
region `∑ u ^ k L k`.  Staircase cycles only mention single levels, so they lift through maps that
are quasi-isomorphisms of every level.

## Main results

* `Homology.IsStaircaseCycle.map_total`, `Homology.IsStaircaseCycle.map`: chain maps.
* `Homology.IsStaircaseCycle.differential_total`: the total is a cycle.
* `Homology.exists_isStaircaseCycle`: where `u` is injective and strict, every cycle of the region
  is a total.
* `Homology.IsStaircaseCycle.exists_lift`: lifting through a quasi-isomorphism of the levels, the
  total changed by a boundary.

This file contains lemmas and an auxiliary definition for them only.
-/

namespace Homology

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The sequences `y`, `x`, zero from `n` on, form a staircase cycle of the levels `L`, `L'`. -/
structure IsStaircaseCycle (d : M →ₗ[R] M) (u : R) (L L' : ℕ → Submodule R M) (n : ℕ)
    (y x : ℕ → M) : Prop where
  mem : ∀ k, y k ∈ L k
  mem' : ∀ k, x k ∈ L' k
  cycle : ∀ k, d (x k) = 0
  zero : d (y 0) = u • x 0
  succ : ∀ k, d (y (k + 1)) = u • x (k + 1) - x k
  y_eq_zero : ∀ k, n ≤ k → y k = 0
  x_eq_zero : ∀ k, n ≤ k → x k = 0

/-- The total `∑ u ^ k y k` of a sequence that is zero from `n` on. -/
def staircaseTotal (u : R) (n : ℕ) (y : ℕ → M) : M :=
  ∑ k ∈ Finset.range n, u ^ k • y k

variable {d : M →ₗ[R] M} {u : R} {L L' : ℕ → Submodule R M} {n : ℕ} {y x : ℕ → M}

/-- Partial sums of the boundaries telescope. -/
theorem IsStaircaseCycle.differential_partial (h : IsStaircaseCycle d u L L' n y x) (j : ℕ) :
    d (∑ k ∈ Finset.range (j + 1), u ^ k • y k) = u ^ (j + 1) • x j := by
  induction j with
  | zero => simp [h.zero]
  | succ j ih =>
    rw [Finset.sum_range_succ, map_add, ih, map_smul, h.succ, smul_sub, smul_smul, ← pow_succ]
    abel

/-- The total of a staircase cycle is a cycle. -/
theorem IsStaircaseCycle.differential_total (h : IsStaircaseCycle d u L L' n y x) :
    d (staircaseTotal u n y) = 0 := by
  have h1 := h.differential_partial n
  rw [Finset.sum_range_succ, h.y_eq_zero n le_rfl, smul_zero, add_zero, h.x_eq_zero n le_rfl,
    smul_zero] at h1
  exact h1

section Map

variable {R' M' : Type*} [CommRing R'] [AddCommGroup M'] [Module R' M'] {d' : M' →ₗ[R'] M'}
  {ρ : R →+* R'} {f : M →ₛₗ[ρ] M'} {K K' : ℕ → Submodule R' M'}

/-- The total is natural. -/
theorem IsStaircaseCycle.map_total (f : M →ₛₗ[ρ] M') (u : R) (n : ℕ) (y : ℕ → M) :
    f (staircaseTotal u n y) = staircaseTotal (ρ u) n fun k => f (y k) := by
  simp [staircaseTotal, map_pow]

/-- A chain map that keeps the levels carries staircase cycles to staircase cycles. -/
theorem IsStaircaseCycle.map (h : IsStaircaseCycle d u L L' n y x)
    (hd : ∀ a, f (d a) = d' (f a)) (hL : ∀ k, ∀ a ∈ L k, f a ∈ K k)
    (hL' : ∀ k, ∀ a ∈ L' k, f a ∈ K' k) :
    IsStaircaseCycle d' (ρ u) K K' n (fun k => f (y k)) fun k => f (x k) where
  mem k := hL k _ (h.mem k)
  mem' k := hL' k _ (h.mem' k)
  cycle k := by rw [← hd, h.cycle, map_zero]
  zero := by rw [← hd, h.zero, map_smulₛₗ]
  succ k := by rw [← hd, h.succ, map_sub, map_smulₛₗ]
  y_eq_zero k hk := by rw [h.y_eq_zero k hk, map_zero]
  x_eq_zero k hk := by rw [h.x_eq_zero k hk, map_zero]

end Map

/-- **Cycles of the region are totals.**  If `u` is injective, `u a ∈ L k` puts `a` in `L' k` and
`L' k ⊆ L (k + 1)`, a cycle `∑ u ^ k y k` with `y k ∈ L k` and `d (d (y k)) = 0` comes from a
staircase cycle. -/
theorem exists_isStaircaseCycle (hu : ∀ a : M, u • a = 0 → a = 0)
    (hstrict : ∀ k, ∀ a, u • a ∈ L k → a ∈ L' k) (hle : ∀ k, L' k ≤ L (k + 1))
    (hdL : ∀ k, ∀ a ∈ L k, d a ∈ L k) (hdd : ∀ k, d (d (y k)) = 0)
    (hy : ∀ k, y k ∈ L k) (hn : ∀ k, n ≤ k → y k = 0) (hcyc : d (staircaseTotal u n y) = 0) :
    ∃ x, IsStaircaseCycle d u L L' n y x := by
  set x : ℕ → M := fun k => -∑ j ∈ Finset.Ico (k + 1) n, u ^ (j - (k + 1)) • d (y j) with hx
  have hsucc : ∀ k, d (y (k + 1)) = u • x (k + 1) - x k := fun k => by
    by_cases hk : k + 1 < n
    · simp only [hx, smul_neg, Finset.smul_sum, smul_smul, ← pow_succ']
      rw [Finset.sum_eq_sum_Ico_succ_bot hk, Nat.sub_self, pow_zero, one_smul]
      rw [Finset.sum_congr rfl fun j hj => show u ^ (j - (k + 1 + 1) + 1) • d (y j) =
        u ^ (j - (k + 1)) • d (y j) by
          rw [show j - (k + 1 + 1) + 1 = j - (k + 1) by
            have := (Finset.mem_Ico.1 hj).1; omega]]
      abel
    · push Not at hk
      simp [hx, hn _ hk, Finset.Ico_eq_empty_of_le hk,
        Finset.Ico_eq_empty_of_le (show n ≤ k + 1 + 1 by omega)]
  have hzero : d (y 0) = u • x 0 := by
    by_cases h0 : 0 < n
    · simp only [staircaseTotal, map_sum, map_smul] at hcyc
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot h0, pow_zero, one_smul] at hcyc
      simp only [hx, smul_neg, Finset.smul_sum, smul_smul, ← pow_succ']
      rw [Finset.sum_congr rfl fun j hj => show u ^ (j - (0 + 1) + 1) • d (y j) = u ^ j • d (y j) by
        rw [show j - (0 + 1) + 1 = j by have := (Finset.mem_Ico.1 hj).1; omega]]
      exact eq_neg_of_add_eq_zero_left hcyc
    · simp [hx, hn 0 (Nat.not_lt.1 h0), Finset.Ico_eq_empty_of_le (show n ≤ 0 + 1 by omega)]
  have hmem : ∀ k, x k ∈ L' k := fun k => by
    induction k with
    | zero => exact hstrict 0 _ (hzero ▸ hdL 0 _ (hy 0))
    | succ k ih =>
      refine hstrict (k + 1) _ ?_
      rw [show u • x (k + 1) = d (y (k + 1)) + x k by rw [hsucc k]; abel]
      exact add_mem (hdL _ _ (hy _)) (hle k ih)
  have hcycle : ∀ k, d (x k) = 0 := fun k => by
    induction k with
    | zero => exact hu _ (by rw [← map_smul, ← hzero, hdd])
    | succ k ih =>
      refine hu _ ?_
      rw [← map_smul, show u • x (k + 1) = d (y (k + 1)) + x k by rw [hsucc k]; abel, map_add,
        hdd, ih, add_zero]
  exact ⟨x, hy, hmem, hcycle, hzero, hsucc, hn, fun k hk => by
    simp [hx, Finset.Ico_eq_empty_of_le (show n ≤ k + 1 by omega)]⟩

section Lift

variable {M' : Type*} [AddCommGroup M'] [Module R M'] {d' : M' →ₗ[R] M'} {f : M →ₗ[R] M'}
  {K K' : ℕ → Submodule R M'} {y' x' : ℕ → M'}

/-- **Lifting.**  A staircase cycle lifts through a chain map that is bijective on the homology of
all the levels, with the total changed by a boundary. -/
theorem IsStaircaseCycle.exists_lift (h : IsStaircaseCycle d' u K K' n y' x')
    (hd : ∀ a, f (d a) = d' (f a)) (hL : ∀ k, ∀ a ∈ L k, f a ∈ K k)
    (hle : ∀ k, L' k ≤ L (k + 1)) (hleK : ∀ k, K' k ≤ K (k + 1))
    (huL : ∀ k, ∀ a ∈ L' k, u • a ∈ L k) (huK : ∀ k, ∀ a ∈ K' k, u • a ∈ K k)
    (hinj : ∀ k, ∀ a ∈ L k, d a = 0 → (∃ b ∈ K k, d' b = f a) → ∃ a' ∈ L k, d a' = a)
    (hsurj : ∀ k, ∀ b ∈ K k, d' b = 0 →
      ∃ a ∈ L k, d a = 0 ∧ ∃ b' ∈ K k, d' b' = f a - b)
    (hsurj' : ∀ k, ∀ b ∈ K' k, d' b = 0 →
      ∃ a ∈ L' k, d a = 0 ∧ ∃ b' ∈ K' k, d' b' = f a - b) :
    ∃ y x, IsStaircaseCycle d u L L' (n + 1) y x ∧
      f (staircaseTotal u (n + 1) y) - staircaseTotal u n y' ∈ LinearMap.range d' := by
  classical
  -- the lower sequence, with its homotopies
  have hx : ∀ k, ∃ a c, a ∈ L' k ∧ c ∈ K' k ∧ d a = 0 ∧ d' c = f a - x' k ∧
      (n ≤ k → a = 0 ∧ c = 0) := fun k => by
    by_cases hk : n ≤ k
    · exact ⟨0, 0, zero_mem _, zero_mem _, map_zero _, by simp [h.x_eq_zero k hk],
        fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨a, ha, hda, c, hc, hdc⟩ := hsurj' k _ (h.mem' k) (h.cycle k)
      exact ⟨a, c, ha, hc, hda, hdc, fun h' => absurd h' hk⟩
  choose x c hxL hcK hxd hcd hxn using hx
  -- the right hand sides and their predecessors
  let r : ℕ → M := fun k => u • x k - if k = 0 then 0 else x (k - 1)
  let e : ℕ → M' := fun k => y' k + u • c k - if k = 0 then 0 else c (k - 1)
  have hr : ∀ k, r k ∈ L k ∧ d (r k) = 0 ∧ e k ∈ K k ∧ d' (e k) = f (r k) := fun k => by
    cases k with
    | zero =>
      simp only [r, e, if_pos, sub_zero]
      refine ⟨huL 0 _ (hxL 0), by rw [map_smul, hxd, smul_zero],
        add_mem (h.mem 0) (huK 0 _ (hcK 0)), ?_⟩
      rw [map_add, map_smul, hcd, h.zero, map_smul, smul_sub]
      abel
    | succ k =>
      simp only [r, e, if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
      refine ⟨sub_mem (huL _ _ (hxL _)) (hle k (hxL k)),
        by rw [map_sub, map_smul, hxd, hxd, smul_zero, sub_zero],
        sub_mem (add_mem (h.mem _) (huK _ _ (hcK _))) (hleK k (hcK k)), ?_⟩
      rw [map_sub, map_add, map_smul, hcd, hcd, h.succ, map_sub, map_smul, smul_sub]
      abel
  have hy : ∀ k, ∃ a b, a ∈ L k ∧ b ∈ K k ∧ d a = r k ∧ d' b = f a - e k ∧
      (n + 1 ≤ k → a = 0 ∧ b = 0) := fun k => by
    by_cases hk : n + 1 ≤ k
    · have h0 := hxn k (by omega)
      have h1 := hxn (k - 1) (by omega)
      exact ⟨0, 0, zero_mem _, zero_mem _, by simp [r, h0, h1],
        by simp [e, h0, h1, h.y_eq_zero k (by omega)], fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨hr₁, hr₂, he₁, he₂⟩ := hr k
      obtain ⟨a, ha, hda⟩ := hinj k _ hr₁ hr₂ ⟨e k, he₁, he₂⟩
      obtain ⟨z, hz, hdz, b, hb, hdb⟩ := hsurj k (f a - e k) (sub_mem (hL k a ha) he₁)
        (by rw [map_sub, ← hd, hda, he₂, sub_self])
      refine ⟨a - z, -b, sub_mem ha hz, neg_mem hb, by rw [map_sub, hdz, sub_zero, hda], ?_,
        fun h' => absurd h' hk⟩
      rw [map_neg, hdb, map_sub]
      abel
  choose y b hyL hbK hyd hbd hyn using hy
  refine ⟨y, x, ⟨hyL, hxL, hxd, ?_, fun k => ?_, fun k hk => (hyn k hk).1,
    fun k hk => (hxn k (by omega)).1⟩, ⟨∑ k ∈ Finset.range (n + 1), u ^ k • b k, ?_⟩⟩
  · rw [hyd 0]
    simp [r]
  · rw [hyd (k + 1)]
    simp [r]
  · have htel : ∀ j, ∑ k ∈ Finset.range (j + 1), u ^ k • (e k - y' k) = u ^ (j + 1) • c j := by
      intro j
      induction j with
      | zero => simp [e]
      | succ j ih =>
        rw [Finset.sum_range_succ, ih]
        simp only [e, if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel]
        simp only [smul_sub, smul_add, smul_smul, ← pow_succ]
        abel
    have hz : staircaseTotal u n y' = staircaseTotal u (n + 1) y' := by
      rw [staircaseTotal, staircaseTotal, Finset.sum_range_succ, h.y_eq_zero n le_rfl, smul_zero,
        add_zero]
    have hsum := htel n
    rw [(hxn n le_rfl).2, smul_zero] at hsum
    clear_value e
    rw [map_sum, hz, staircaseTotal, staircaseTotal, map_sum, ← Finset.sum_sub_distrib,
      ← add_zero (∑ k ∈ Finset.range (n + 1), d' (u ^ k • b k)), ← hsum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, hbd, smul_sub, smul_sub]
    abel

end Lift

end Homology
