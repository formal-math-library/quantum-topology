import Canon.Lemmas.Lie.ClassicalRMatrix.Transport

/-!
# The iterates of a Belavin-Drinfeld triple on positive roots

The positive roots with an iterate of the extended bijection form a finite set of pairs, and the
sums over it satisfy the recursions along one application of the bijection.

## Main results

* `LieAlgebra.BelavinDrinfeldTriple.finite_iterates`: finiteness.
* `LieAlgebra.BelavinDrinfeldTriple.sum_iterates_source`: the recursion at the source.
* `LieAlgebra.BelavinDrinfeldTriple.sum_iterates_target`: the recursion at the target.
-/

noncomputable section

open Module LieModule
open LieAlgebra.IsKilling LieAlgebra.BelavinDrinfeld

namespace LieAlgebra.BelavinDrinfeldTriple

variable {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
  [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
  [IsTriangularizable K H g] {base : (rootSystem H).Base}
  {Φ : LinearMap.BilinForm K (Dual K H)} {T : BelavinDrinfeldTriple Φ (simpleRoot base)}

theorem mapsPow_right_unique {k : ℕ} {x y y' : Dual K H} (h : T.MapsPow k x y)
    (h' : T.MapsPow k x y') : y = y' := by
  induction k generalizing y y' with
  | zero => exact Eq.trans (Eq.symm h) h'
  | succ k ih =>
    obtain ⟨z, hz, hy⟩ := h
    obtain ⟨z', hz', hy'⟩ := h'
    exact T.maps_right_unique hy (ih hz hz' ▸ hy')

theorem eq_zero_of_mapsPow_zero {k : ℕ} {x : Dual K H} (h : T.MapsPow k x 0) : x = 0 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    obtain ⟨z, hz, hz0⟩ := h
    exact ih (T.maps_left_unique hz0 T.maps_zero ▸ hz)

variable (T) in
/-- Only finitely many positive roots have iterates. -/
theorem finite_iterates : {p : H.root × ℕ × Dual K H | base.IsPos p.1 ∧ 1 ≤ p.2.1 ∧
    T.MapsPow p.2.1 ((rootSystem H).root p.1) p.2.2}.Finite := by
  obtain ⟨N, hN⟩ := T.exists_mapsPow_bound
  have hlt : ∀ k (i : H.root) y, T.MapsPow k ((rootSystem H).root i) y → k < N := fun k i y h ↦ by
    by_contra hk
    rw [hN k _ y h (not_lt.mp hk)] at h
    exact (rootSystem H).ne_zero i (eq_zero_of_mapsPow_zero h)
  refine Set.Finite.of_finite_image (f := fun p ↦ (p.1, p.2.1))
    ((Set.finite_univ.prod (Set.finite_Iio N)).subset ?_) ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨trivial, hlt _ _ _ hp.2.2⟩
  · rintro ⟨i, k, y⟩ hp ⟨i', k', y'⟩ hp' h
    obtain ⟨rfl, rfl⟩ : i = i' ∧ k = k' := by simpa using h
    obtain rfl : y = y' := mapsPow_right_unique hp.2.2 hp'.2.2
    rfl

variable (T) in
/-- The positive roots with the exponents and values of their iterates. -/
def iterates : Finset (H.root × ℕ × Dual K H) :=
  (finite_iterates T).toFinset

theorem mem_iterates {p : H.root × ℕ × Dual K H} : p ∈ T.iterates ↔
    base.IsPos p.1 ∧ 1 ≤ p.2.1 ∧ T.MapsPow p.2.1 ((rootSystem H).root p.1) p.2.2 :=
  (finite_iterates T).mem_toFinset

variable {θ : rootSubalgebra (simpleRoot base) T.source ≃ₗ⁅K⁆
  rootSubalgebra (simpleRoot base) T.target} (hθ : T.IsTransport θ)
include hθ

/-- The iterates of a positive root are positive roots. -/
theorem IsTransport.exists_root_pow {k : ℕ} {i : H.root} {y : Dual K H}
    (h : T.MapsPow k ((rootSystem H).root i) y) :
    ∃ j : H.root, (rootSystem H).root j = y ∧ (base.IsPos i ↔ base.IsPos j) := by
  induction k generalizing y with
  | zero => exact ⟨i, h, Iff.rfl⟩
  | succ k ih =>
    obtain ⟨z, hz, hy⟩ := h
    obtain ⟨j, rfl, hj⟩ := ih hz
    obtain ⟨j', hj', hjj'⟩ := hθ.exists_root hy
    exact ⟨j', hj', hj.trans hjj'⟩

omit hθ

variable {M : Type*} [AddCommGroup M]

open Classical in
/-- The sum over the iterates of a positive root with an image. -/
theorem sum_iterates_source {i j : H.root} (hi : base.IsPos i) (hj : base.IsPos j)
    (h : T.Maps ((rootSystem H).root i) ((rootSystem H).root j)) (v : Dual K H → M) :
    ∑ p ∈ T.iterates with p.1 = i, v p.2.2 =
      v ((rootSystem H).root j) + ∑ p ∈ T.iterates with p.1 = j, v p.2.2 := by
  have hset : (T.iterates.filter fun p ↦ p.1 = i) = insert (i, 1, (rootSystem H).root j)
      ((T.iterates.filter fun p ↦ p.1 = j).image fun p ↦ (i, p.2.1 + 1, p.2.2)) := by
    ext ⟨a, k, y⟩
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image, mem_iterates]
    constructor
    · rintro ⟨⟨-, hk, hp⟩, rfl⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
      obtain ⟨z, hz, hzy⟩ := T.mapsPow_succ_iff.mp hp
      obtain rfl := T.maps_right_unique h hz
      obtain rfl | hk0 := k.eq_zero_or_pos
      · exact Or.inl (by rw [show y = (rootSystem H).root j from hzy.symm])
      · exact Or.inr ⟨(j, k, y), ⟨⟨hj, hk0, hzy⟩, rfl⟩, rfl⟩
    · rintro (heq | ⟨⟨b, k', y'⟩, ⟨⟨-, hk', hp⟩, rfl⟩, heq⟩)
      · obtain ⟨rfl, rfl, rfl⟩ : a = i ∧ k = 1 ∧ y = (rootSystem H).root j := by simpa using heq
        exact ⟨⟨hi, le_rfl, T.mapsPow_succ_iff.mpr ⟨_, h, rfl⟩⟩, rfl⟩
      · obtain ⟨rfl, rfl, rfl⟩ : i = a ∧ k' + 1 = k ∧ y' = y := by simpa using heq
        exact ⟨⟨hi, Nat.le_add_left 1 k', T.mapsPow_succ_iff.mpr ⟨_, h, hp⟩⟩, rfl⟩
  rw [hset, Finset.sum_insert, Finset.sum_image]
  · rintro ⟨b, k, y⟩ hp ⟨b', k', y'⟩ hp' heq
    simp_all
  · intro hmem
    obtain ⟨⟨b, k, y⟩, hp, heq⟩ := Finset.mem_image.mp hmem
    have hk : 1 ≤ k := (mem_iterates.mp (Finset.mem_filter.mp hp).1).2.1
    simp only [Prod.mk.injEq] at heq
    omega

open Classical in
/-- The sum over the iterates with a negated value, along one application. -/
theorem sum_iterates_target {i j : H.root} (hi : base.IsPos i)
    (h : T.Maps ((rootSystem H).root i) ((rootSystem H).root j)) (v : H.root → M) :
    ∑ p ∈ T.iterates with p.2.2 = (rootSystem H).root j, v p.1 =
      v i + ∑ p ∈ T.iterates with p.2.2 = (rootSystem H).root i, v p.1 := by
  have hset : (T.iterates.filter fun p ↦ p.2.2 = (rootSystem H).root j) =
      insert (i, 1, (rootSystem H).root j)
        ((T.iterates.filter fun p ↦ p.2.2 = (rootSystem H).root i).image
          fun p ↦ (p.1, p.2.1 + 1, (rootSystem H).root j)) := by
    ext ⟨a, k, y⟩
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image, mem_iterates]
    constructor
    · rintro ⟨⟨ha, hk, hp⟩, rfl⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
      obtain ⟨z, hz, hzy⟩ := hp
      obtain rfl := T.maps_left_unique hzy h
      obtain rfl | hk0 := k.eq_zero_or_pos
      · exact Or.inl (by rw [(rootSystem H).root.injective (show _ = _ from hz)])
      · exact Or.inr ⟨(a, k, (rootSystem H).root i), ⟨⟨ha, hk0, hz⟩, rfl⟩, rfl⟩
    · rintro (heq | ⟨⟨b, k', y'⟩, ⟨⟨hb, hk', hp⟩, rfl⟩, heq⟩)
      · obtain ⟨rfl, rfl, rfl⟩ : a = i ∧ k = 1 ∧ y = (rootSystem H).root j := by simpa using heq
        exact ⟨⟨hi, le_rfl, _, rfl, h⟩, rfl⟩
      · obtain ⟨rfl, rfl, rfl⟩ : b = a ∧ k' + 1 = k ∧ (rootSystem H).root j = y := by
          simpa using heq
        exact ⟨⟨hb, Nat.le_add_left 1 k', _, hp, h⟩, rfl⟩
  rw [hset, Finset.sum_insert, Finset.sum_image]
  · rintro ⟨b, k, y⟩ hp ⟨b', k', y'⟩ hp' heq
    obtain ⟨rfl, rfl⟩ : b = b' ∧ k = k' := by simpa using heq
    rw [show y = y' from (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp').2.symm]
  · intro hmem
    obtain ⟨⟨b, k, y⟩, hp, heq⟩ := Finset.mem_image.mp hmem
    have hk : 1 ≤ k := (mem_iterates.mp (Finset.mem_filter.mp hp).1).2.1
    simp only [Prod.mk.injEq] at heq
    omega

open Classical in
/-- A root outside the domain has no iterates. -/
theorem iterates_source_eq_empty {i : H.root} (h : ∀ y, ¬ T.Maps ((rootSystem H).root i) y) :
    (T.iterates.filter fun p ↦ p.1 = i) = ∅ := by
  refine Finset.filter_eq_empty_iff.mpr fun p hp hpi ↦ ?_
  obtain ⟨-, hk, hpow⟩ := mem_iterates.mp hp
  obtain ⟨k, hk'⟩ := Nat.exists_eq_add_of_le' hk
  rw [hk', hpi] at hpow
  obtain ⟨z, hz, -⟩ := T.mapsPow_succ_iff.mp hpow
  exact h z hz

open Classical in
/-- A root outside the range is no iterate. -/
theorem iterates_target_eq_empty {y : Dual K H} (h : ∀ x, ¬ T.Maps x y) :
    (T.iterates.filter fun p ↦ p.2.2 = y) = ∅ := by
  refine Finset.filter_eq_empty_iff.mpr fun p hp hpy ↦ ?_
  obtain ⟨-, hk, hpow⟩ := mem_iterates.mp hp
  obtain ⟨k, hk'⟩ := Nat.exists_eq_add_of_le' hk
  rw [hk', hpy] at hpow
  obtain ⟨z, -, hz⟩ := hpow
  exact h z hz

end LieAlgebra.BelavinDrinfeldTriple
