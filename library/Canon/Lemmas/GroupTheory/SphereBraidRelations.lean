/-
Consequences of the relations of the mapping class group of the sphere with six marked points.
-/
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Group

/-!
# Five elements with the relations of the sphere with six marked points

Five elements that satisfy the braid relations, whose product has sixth power one and whose
product times the reversed product is one behave as the half twists of six points on the sphere:
an element of the group they generate whose permutation fixes the last point is a word in the
first four, and the full twist of those four is one.

## Main results

* `SphereBraid.IsSixPoint.mem_closure_four`: words fixing the last point.
* `SphereBraid.IsSixPoint.pow_five_eq_one`: the full twist of the first four elements.
-/

namespace SphereBraid

variable {G : Type*} [Group G]

/-- The elements `s 1, …, s 5` satisfy the braid and sphere relations of six points. -/
structure IsSixPoint (s : ℕ → G) : Prop where
  /-- Distant elements commute. -/
  comm : ∀ i j, 1 ≤ i → i + 2 ≤ j → j ≤ 5 → s i * s j = s j * s i
  /-- Neighbours satisfy the braid relation. -/
  braid : ∀ i, 1 ≤ i → i ≤ 4 → s i * s (i + 1) * s i = s (i + 1) * s i * s (i + 1)
  /-- The loop of the last point round the others is trivial. -/
  sphere : s 5 * s 4 * s 3 * s 2 * s 1 * (s 1 * s 2 * s 3 * s 4 * s 5) = 1
  /-- The full twist is trivial. -/
  fullTwist : (s 1 * s 2 * s 3 * s 4 * s 5) ^ 6 = 1

/-- The product `s (k + 1) ⋯ s 5`, which carries the last point to the point `k`. -/
def mover (s : ℕ → G) : ℕ → ℕ → G
  | _, 0 => 1
  | k, m + 1 => s (k + 1) * mover s (k + 1) m

namespace IsSixPoint

variable {s : ℕ → G} (h : IsSixPoint s)

include h

/-- An element commutes with a product of elements beyond its neighbour. -/
theorem commute_mover {i : ℕ} (hi : 1 ≤ i) :
    ∀ {m k : ℕ}, i + 1 ≤ k → k + m ≤ 5 → s i * mover s k m = mover s k m * s i := by
  intro m
  induction m with
  | zero => intros; simp [mover]
  | succ m ih =>
    intro k hk hm
    rw [mover, ← mul_assoc, h.comm i (k + 1) hi (by omega) (by omega), mul_assoc,
      ih (k := k + 1) (by omega) (by omega), mul_assoc]

/-- An element passes a product that contains it and its predecessor, losing one index. -/
theorem shift_mover : ∀ {m k j : ℕ}, k + 2 ≤ j → j ≤ k + m → k + m ≤ 5 →
    s j * mover s k m = mover s k m * s (j - 1) := by
  intro m
  induction m with
  | zero => intros; omega
  | succ m ih =>
    intro k j hk hj hm
    rcases eq_or_lt_of_le hk with rfl | hk'
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have e := h.braid (k + 1) (by omega) (by omega)
      rw [show k + 2 - 1 = k + 1 by omega, mover, mover, show k + 1 + 1 = k + 2 from rfl,
        mul_assoc _ _ (s (k + 1)), mul_assoc (s (k + 2)) _ (s (k + 1)),
        ← h.commute_mover (i := k + 1) (k := k + 2) (m := n) (by omega) le_rfl (by omega)]
      rw [show k + 1 + 1 = k + 2 from rfl] at e
      simp only [← mul_assoc]
      rw [e]
    · rw [mover, ← mul_assoc, ← h.comm (k + 1) j (by omega) (by omega) (by omega), mul_assoc,
        ih (k := k + 1) (by omega) (by omega) (by omega), mul_assoc]

/-- A conjugate of an element by the products of the following ones is a conjugate of the last. -/
theorem conj_mover : ∀ {m k : ℕ}, k + m + 1 = 5 →
    ∃ f ∈ Subgroup.closure (s '' Set.Icc 1 4),
      (mover s (k + 1) m)⁻¹ * s (k + 1) * mover s (k + 1) m = f * s 5 * f⁻¹ := by
  intro m
  induction m with
  | zero => intro k hk; exact ⟨1, one_mem _, by simp [mover, show k = 4 by omega]⟩
  | succ m ih =>
    intro k hk
    obtain ⟨f, hf, he⟩ := ih (k := k + 1) (by omega)
    refine ⟨s (k + 1) * f,
      mul_mem (Subgroup.subset_closure ⟨k + 1, ⟨by omega, by omega⟩, rfl⟩) hf, ?_⟩
    have hb := h.braid (k + 1) (by omega) (by omega)
    have hc := h.commute_mover (i := k + 1) (m := m) (k := k + 1 + 1) (by omega) le_rfl (by omega)
    have hb' : (s (k + 1 + 1))⁻¹ * s (k + 1) * s (k + 1 + 1) =
        s (k + 1) * s (k + 1 + 1) * (s (k + 1))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc,
        ← mul_assoc, hb]
    have hc' : (mover s (k + 1 + 1) m)⁻¹ * s (k + 1) = s (k + 1) * (mover s (k + 1 + 1) m)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hc, mul_inv_cancel_right]
    calc (mover s (k + 1) (m + 1))⁻¹ * s (k + 1) * mover s (k + 1) (m + 1)
        = (mover s (k + 1 + 1) m)⁻¹ * ((s (k + 1 + 1))⁻¹ * s (k + 1) * s (k + 1 + 1)) *
            mover s (k + 1 + 1) m := by rw [mover]; group
      _ = (mover s (k + 1 + 1) m)⁻¹ * s (k + 1) * s (k + 1 + 1) *
            ((s (k + 1))⁻¹ * mover s (k + 1 + 1) m) := by rw [hb']; group
      _ = s (k + 1) * ((mover s (k + 1 + 1) m)⁻¹ * s (k + 1 + 1) * mover s (k + 1 + 1) m) *
            (s (k + 1))⁻¹ := by
          rw [hc', show (s (k + 1))⁻¹ * mover s (k + 1 + 1) m =
            mover s (k + 1 + 1) m * (s (k + 1))⁻¹ by
              rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hc, mul_inv_cancel_right]]
          group
      _ = s (k + 1) * f * s 5 * (s (k + 1) * f)⁻¹ := by rw [he]; group

/-- The square of the last element is a word in the others. -/
theorem sq_five_mem : s 5 * s 5 ∈ Subgroup.closure (s '' Set.Icc 1 4) := by
  have hm : ∀ i, 1 ≤ i → i ≤ 4 → s i ∈ Subgroup.closure (s '' Set.Icc 1 4) := fun i h1 h2 =>
    Subgroup.subset_closure ⟨i, ⟨h1, h2⟩, rfl⟩
  have e : s 5 * (s 4 * s 3 * s 2 * s 1 * (s 1 * s 2 * s 3 * s 4) * s 5) = 1 := by
    simpa only [mul_assoc] using h.sphere
  have e' : s 5 * s 5 = (s 4 * s 3 * s 2 * s 1 * (s 1 * s 2 * s 3 * s 4))⁻¹ := by
    rw [eq_inv_iff_mul_eq_one]
    have := mul_eq_one_comm.mp e
    rw [mul_assoc] at this
    exact mul_eq_one_comm.mp this
  rw [e']
  exact inv_mem (mul_mem (mul_mem (mul_mem (mul_mem (hm 4 (by omega) le_rfl) (hm 3 (by omega)
    (by omega))) (hm 2 (by omega) (by omega))) (hm 1 le_rfl (by omega)))
    (mul_mem (mul_mem (mul_mem (hm 1 le_rfl (by omega)) (hm 2 (by omega) (by omega)))
      (hm 3 (by omega) (by omega))) (hm 4 (by omega) le_rfl)))

/-- An element whose permutation fixes the last point is a word in the first four. -/
theorem mem_closure_four (π : G →* Equiv.Perm ℕ)
    (hπ : ∀ i, 1 ≤ i → i ≤ 5 → π (s i) = Equiv.swap (i - 1) i) {g : G}
    (hg : g ∈ Subgroup.closure (s '' Set.Icc 1 5)) (h5 : π g 5 = 5) :
    g ∈ Subgroup.closure (s '' Set.Icc 1 4) := by
  set H := Subgroup.closure (s '' Set.Icc 1 4)
  have hm : ∀ i, 1 ≤ i → i ≤ 4 → s i ∈ H := fun i h1 h2 =>
    Subgroup.subset_closure ⟨i, ⟨h1, h2⟩, rfl⟩
  let P : G → Prop := fun x => ∀ k ≤ 5, π x k ≤ 5 ∧
    (mover s (π x k) (5 - π x k))⁻¹ * x * mover s k (5 - k) ∈ H
  suffices hP : P g by
    have := (hP 5 le_rfl).2
    simpa [h5, mover] using this
  have hmul : ∀ x y, P x → P y → P (x * y) := by
    intro x y hx hy k hk
    obtain ⟨h1, h2⟩ := hy k hk
    obtain ⟨h3, h4⟩ := hx _ h1
    rw [map_mul, Equiv.Perm.mul_apply]
    refine ⟨h3, ?_⟩
    convert mul_mem h4 h2 using 1
    group
  have hgen : ∀ j, 1 ≤ j → j ≤ 5 → P (s j) := by
    intro j hj hj' k hk
    rw [hπ j hj hj']
    rcases lt_trichotomy k (j - 1) with hlt | rfl | hgt
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      refine ⟨hk, ?_⟩
      rw [mul_assoc, h.shift_mover (by omega) (by omega) (by omega), inv_mul_cancel_left]
      exact hm _ (by omega) (by omega)
    · rw [Equiv.swap_apply_left]
      refine ⟨hj', ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      obtain ⟨m, hm5⟩ : ∃ m, k + m + 1 = 5 := ⟨4 - k, by omega⟩
      obtain ⟨f, hf, he⟩ := h.conj_mover hm5
      rw [Nat.add_sub_cancel, show 5 - k = m + 1 by omega, show 5 - (k + 1) = m by omega, mover]
      have : (mover s (k + 1) m)⁻¹ * s (k + 1) * (s (k + 1) * mover s (k + 1) m) =
          f * (s 5 * s 5) * f⁻¹ := by
        calc _ = ((mover s (k + 1) m)⁻¹ * s (k + 1) * mover s (k + 1) m) *
              ((mover s (k + 1) m)⁻¹ * s (k + 1) * mover s (k + 1) m) := by group
          _ = f * (s 5 * s 5) * f⁻¹ := by rw [he]; group
      rw [this]
      exact mul_mem (mul_mem hf h.sq_five_mem) (inv_mem hf)
    · rcases eq_or_lt_of_le (show j ≤ k by omega) with rfl | hjk
      · rw [Equiv.swap_apply_right]
        refine ⟨by omega, ?_⟩
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        rw [Nat.add_sub_cancel, show 5 - k = 5 - (k + 1) + 1 by omega, mover, mul_assoc,
          inv_mul_cancel]
        exact one_mem _
      · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
        refine ⟨hk, ?_⟩
        rw [mul_assoc, h.commute_mover hj (by omega) (by omega), inv_mul_cancel_left]
        exact hm j hj (by omega)
  have hone : P 1 := fun k hk => by simp [hk, one_mem]
  refine Subgroup.closure_induction_left (p := fun x _ => P x) hone ?_ ?_ hg
  · rintro _ ⟨j, ⟨hj, hj'⟩, rfl⟩ y _ hy
    exact hmul _ _ (hgen j hj hj') hy
  · rintro _ ⟨j, ⟨hj, hj'⟩, rfl⟩ y _ hy
    refine hmul _ _ (fun k hk => ?_) hy
    have hb : π (s j) (π (s j) k) = k := by rw [hπ j hj hj', Equiv.swap_apply_self]
    have hinv : π (s j)⁻¹ k = π (s j) k := by
      rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hb]
    obtain ⟨h1, h2⟩ := hgen j hj hj' _ (show π (s j) k ≤ 5 by
      exact (hgen j hj hj' k hk).1)
    rw [hb] at h2
    rw [hinv]
    refine ⟨(hgen j hj hj' k hk).1, ?_⟩
    convert inv_mem h2 using 1
    group

/-- The full twist of the first four elements is one. -/
theorem pow_five_eq_one : (s 1 * s 2 * s 3 * s 4) ^ 5 = 1 := by
  have b : ∀ (i : ℕ) (X : G), 1 ≤ i → i ≤ 4 →
      s (i + 1) * (s i * (s (i + 1) * X)) = s i * (s (i + 1) * (s i * X)) := fun i X h1 h2 => by
    have e := congrArg (· * X) (h.braid i h1 h2)
    simpa only [mul_assoc] using e.symm
  have c : ∀ (i j : ℕ) (X : G), 1 ≤ i → i + 2 ≤ j → j ≤ 5 →
      s j * (s i * X) = s i * (s j * X) := fun i j X h1 h2 h3 => by
    rw [← mul_assoc, ← h.comm i j h1 h2 h3, mul_assoc]
  have b₁ := fun X : G => b 1 X le_rfl (by omega)
  have b₂ := fun X : G => b 2 X (by omega) (by omega)
  have b₃ := fun X : G => b 3 X (by omega) (by omega)
  have b₄ := fun X : G => b 4 X (by omega) le_rfl
  have c₁₃ := fun X : G => c 1 3 X le_rfl le_rfl (by omega)
  have c₁₄ := fun X : G => c 1 4 X le_rfl (by omega) (by omega)
  have c₁₅ := fun X : G => c 1 5 X le_rfl (by omega) le_rfl
  have c₂₄ := fun X : G => c 2 4 X (by omega) le_rfl (by omega)
  have c₂₅ := fun X : G => c 2 5 X (by omega) (by omega) le_rfl
  have c₃₅ := fun X : G => c 3 5 X (by omega) le_rfl le_rfl
  simp only [Nat.reduceAdd] at b₁ b₂ b₃ b₄
  have k₁ : ∀ X : G, s 5 * (s 1 * (s 2 * (s 3 * (s 4 * (s 5 * X))))) =
      s 1 * (s 2 * (s 3 * (s 4 * (s 5 * (s 4 * X))))) := fun X => by
    simp only [c₁₅, c₂₅, c₃₅, b₄]
  have k₂ : ∀ X : G, s 5 * (s 4 * (s 1 * (s 2 * (s 3 * (s 4 * (s 5 * X)))))) =
      s 1 * (s 2 * (s 3 * (s 4 * (s 5 * (s 4 * (s 3 * X)))))) := fun X => by
    rw [c₁₄, c₂₄, b₃, ← c₃₅, k₁]
  have k₃ : ∀ X : G, s 5 * (s 4 * (s 3 * (s 1 * (s 2 * (s 3 * (s 4 * (s 5 * X))))))) =
      s 1 * (s 2 * (s 3 * (s 4 * (s 5 * (s 4 * (s 3 * (s 2 * X))))))) := fun X => by
    rw [c₁₃, b₂, ← c₂₄, ← c₂₅, k₂]
  have k₄ : ∀ X : G, s 5 * (s 4 * (s 3 * (s 2 * (s 1 * (s 2 * (s 3 * (s 4 * (s 5 * X)))))))) =
      s 1 * (s 2 * (s 3 * (s 4 * (s 5 * (s 4 * (s 3 * (s 2 * (s 1 * X)))))))) := fun X => by
    rw [b₁, ← c₁₃, ← c₁₄, ← c₁₅, k₃]
  have key := h.fullTwist
  have R1 : s 5 * (s 4 * (s 3 * (s 2 * (s 1 * (s 1 * (s 2 * (s 3 * (s 4 * s 5)))))))) = 1 := by
    simpa only [mul_assoc] using h.sphere
  simp only [pow_succ, pow_zero, one_mul, mul_assoc] at key ⊢
  rwa [k₁, k₂, k₃, k₄, R1, mul_one] at key

end IsSixPoint

end SphereBraid
