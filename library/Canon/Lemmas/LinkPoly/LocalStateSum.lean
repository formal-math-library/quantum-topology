import Canon.Lemmas.StateSum.Extreme
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Local identities for Kauffman state sums

Model-free identities for the state sum `StateSum.stateSum c = ∑ S, T ^ (n - 2 |S|) * δ ^ (c S)`
of `Canon.Lemmas.StateSum.Extreme`, where `S` runs over the sets of crossings of a diagram (the
crossings that get the `B`-smoothing) and `c S` is the number of circles of the state `S`.

A local change of a diagram touches a few crossings; the other crossings are the image of an
embedding `e : C' ↪ C` of the crossings of the smaller diagram.  The lemmas below turn information
on the circle counts of the local states into identities between state sums.

* `StateSum.stateSum_eq_sum_local`: the state sum as a sum over the local states of the state
  sums of the rest.
* `StateSum.stateSum_skein`: expansion at one crossing, `⟨D⟩ = A ⟨D_A⟩ + A⁻¹ ⟨D_B⟩`.
* `StateSum.stateSum_add_const`: `k` more circles in every state multiply the sum by `δ ^ k`.
* `StateSum.stateSum_kink`, `StateSum.stateSum_kink'`: a curl multiplies the sum by `-A ^ 3` or
  by `-A ^ (-3)`.
* `StateSum.stateSum_bigon`: removing a bigon does not change the sum.
* `StateSum.stateSum_triangle`: moving a strand across a crossing does not change the sum.
* `StateSum.stateSum_compl`: exchanging the two smoothings at every crossing inverts the variable.
* `StateSum.stateSum_map_equiv`: renaming the crossings does not change the sum.
-/

namespace StateSum

open LaurentPolynomial Finset

variable {C C' : Type*} [Fintype C] [DecidableEq C] [Fintype C']

/-! ### Splitting a sum over all sets of crossings -/

/-- A sum over all subsets of `C` splits along an embedding `e : C' ↪ C` whose range is the
complement of the finite set `X`: every subset is the union of the image of a subset of `C'` and
of a subset of `X`. -/
theorem sum_finset_eq_sum_local {M : Type*} [AddCommMonoid M] (e : C' ↪ C) (X : Finset C)
    (hX : ∀ v, v ∈ X ↔ ∀ u, e u ≠ v) (f : Finset C → M) :
    ∑ S : Finset C, f S = ∑ s ∈ X.powerset, ∑ S' : Finset C', f (S'.map e ∪ s) := by
  have hleft : ∀ S : Finset C, (S.preimage e e.injective.injOn).map e ∪ S ∩ X = S := by
    intro S
    ext v
    simp only [mem_union, mem_map, mem_preimage, mem_inter]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨hv, _⟩)
      · exact hu
      · exact hv
    · intro hv
      by_cases hvX : v ∈ X
      · exact Or.inr ⟨hv, hvX⟩
      · rw [hX] at hvX
        simp only [ne_eq, not_forall, not_not] at hvX
        obtain ⟨u, rfl⟩ := hvX
        exact Or.inl ⟨u, hv, rfl⟩
  rw [Finset.sum_comm, ← Finset.sum_product']
  refine Finset.sum_bij'
    (fun S _ => (S.preimage e e.injective.injOn, S ∩ X))
    (fun p _ => p.1.map e ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro S _
    simp
  · intro p _
    simp
  · intro S _
    exact hleft S
  · rintro ⟨S', s⟩ hp
    have hs : s ⊆ X := by simpa using hp
    ext v
    · simp only [mem_preimage, mem_union, mem_map']
      constructor
      · rintro (h | h)
        · exact h
        · exact absurd rfl ((hX (e v)).1 (hs h) v)
      · exact fun h => Or.inl h
    · simp only [mem_inter, mem_union, mem_map]
      constructor
      · rintro ⟨⟨u, _, rfl⟩ | h, hvX⟩
        · exact absurd rfl ((hX (e u)).1 hvX u)
        · exact h
      · exact fun h => ⟨Or.inr h, hs h⟩
  · intro S _
    exact congrArg f (hleft S).symm

omit [Fintype C] [DecidableEq C] [Fintype C'] in
/-- The image of a set of crossings of the small diagram is disjoint from every set of local
crossings. -/
theorem disjoint_map_of_subset (e : C' ↪ C) (X : Finset C) (hX : ∀ v, v ∈ X ↔ ∀ u, e u ≠ v)
    (S' : Finset C') {s : Finset C} (hs : s ⊆ X) : Disjoint (S'.map e) s := by
  rw [Finset.disjoint_left]
  intro v hv hvs
  obtain ⟨u, _, rfl⟩ := Finset.mem_map.1 hv
  exact (hX (e u)).1 (hs hvs) u rfl

/-- The large diagram has as many crossings as the small diagram and the local part together. -/
theorem card_eq_card_add_card (e : C' ↪ C) (X : Finset C) (hX : ∀ v, v ∈ X ↔ ∀ u, e u ≠ v) :
    Fintype.card C = Fintype.card C' + X.card := by
  have hd : Disjoint ((Finset.univ : Finset C').map e) X :=
    disjoint_map_of_subset e X hX _ (Finset.Subset.refl X)
  have hu : (Finset.univ : Finset C) = (Finset.univ : Finset C').map e ∪ X := by
    ext v
    simp only [mem_univ, mem_union, mem_map, true_and, true_iff]
    by_cases hv : v ∈ X
    · exact Or.inr hv
    · rw [hX] at hv
      simp only [ne_eq, not_forall, not_not] at hv
      exact Or.inl hv
  rw [← Finset.card_univ, hu, Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_univ]

/-! ### The state sum as a sum over local states -/

/-- **Expansion over the local states.**  Let the crossings of a diagram be the image of
`e : C' ↪ C` together with the finite set `X` of local crossings.  Then the state sum is the sum,
over the local states `s ⊆ X`, of `T ^ (|X| - 2 |s|)` times the state sum of the circle count
`S' ↦ c (e S' ∪ s)` on the remaining crossings. -/
theorem stateSum_eq_sum_local (e : C' ↪ C) (X : Finset C) (hX : ∀ v, v ∈ X ↔ ∀ u, e u ≠ v)
    (c : Finset C → ℕ) :
    stateSum c = ∑ s ∈ X.powerset,
      T ((X.card : ℤ) - 2 * (s.card : ℤ)) * stateSum fun S' : Finset C' => c (S'.map e ∪ s) := by
  unfold stateSum
  rw [sum_finset_eq_sum_local e X hX]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S' _ => ?_
  have hs' : s ⊆ X := Finset.mem_powerset.1 hs
  rw [Finset.card_union_of_disjoint (disjoint_map_of_subset e X hX S' hs'), Finset.card_map,
    card_eq_card_add_card e X hX, ← mul_assoc, ← T_add]
  congr 2
  push_cast
  ring

/-! ### Sums over the subsets of a set with one, two or three elements -/

omit [Fintype C] in
/-- A sum over the subsets of a one-element set. -/
theorem sum_powerset_singleton {M : Type*} [AddCommMonoid M] (y : C) (g : Finset C → M) :
    ∑ s ∈ ({y} : Finset C).powerset, g s = g ∅ + g {y} := by
  have : ({y} : Finset C) = insert y ∅ := by simp
  rw [this, Finset.sum_powerset_insert (by simp)]
  simp

omit [Fintype C] in
/-- A sum over the subsets of a two-element set. -/
theorem sum_powerset_pair {M : Type*} [AddCommMonoid M] {x y : C} (hxy : x ≠ y)
    (g : Finset C → M) :
    ∑ s ∈ ({x, y} : Finset C).powerset, g s = g ∅ + g {y} + (g {x} + g {x, y}) := by
  rw [Finset.sum_powerset_insert (by simpa using hxy), sum_powerset_singleton,
    sum_powerset_singleton]
  simp

omit [Fintype C] in
/-- A sum over the subsets of a three-element set. -/
theorem sum_powerset_triple {M : Type*} [AddCommMonoid M] {x y z : C} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (g : Finset C → M) :
    ∑ s ∈ ({x, y, z} : Finset C).powerset, g s =
      g ∅ + g {z} + (g {y} + g {y, z}) + (g {x} + g {x, z} + (g {x, y} + g {x, y, z})) := by
  rw [Finset.sum_powerset_insert (by simp [hxy, hxz]), sum_powerset_pair hyz,
    sum_powerset_pair hyz]
  simp

/-! ### Powers of the variable -/

/-- `T ^ 1 * T ^ (-1) = 1`. -/
theorem T_one_mul_T_neg_one : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by
  rw [← T_add]
  simp

/-- `T ^ 2 = (T ^ 1) ^ 2`. -/
theorem T_two_eq : (T 2 : ℤ[T;T⁻¹]) = T 1 ^ 2 := by
  rw [T_pow]
  norm_num

/-- `T ^ 3 = (T ^ 1) ^ 3`. -/
theorem T_three_eq : (T 3 : ℤ[T;T⁻¹]) = T 1 ^ 3 := by
  rw [T_pow]
  norm_num

/-- `T ^ (-2) = (T ^ (-1)) ^ 2`. -/
theorem T_neg_two_eq : (T (-2) : ℤ[T;T⁻¹]) = T (-1) ^ 2 := by
  rw [T_pow]
  norm_num

/-- `T ^ (-3) = (T ^ (-1)) ^ 3`. -/
theorem T_neg_three_eq : (T (-3) : ℤ[T;T⁻¹]) = T (-1) ^ 3 := by
  rw [T_pow]
  norm_num

/-- The loop value in terms of `T ^ 1` and `T ^ (-1)`. -/
theorem loopValue_eq : loopValue = -T 1 ^ 2 - T (-1) ^ 2 := by
  rw [loopValue, T_two_eq, T_neg_two_eq]

/-! ### First properties of the state sum -/

omit [DecidableEq C] in
/-- Circle counts that agree on every state have the same state sum. -/
theorem stateSum_congr {c c' : Finset C → ℕ} (h : ∀ S, c S = c' S) :
    stateSum c = stateSum c' := by
  rw [show c = c' from funext h]

omit [DecidableEq C] in
/-- If every state has `k` more circles, the state sum is multiplied by `δ ^ k`. -/
theorem stateSum_add_const (c : Finset C → ℕ) (k : ℕ) :
    stateSum (fun S => c S + k) = loopValue ^ k * stateSum c := by
  unfold stateSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [pow_add]
  ring

omit [DecidableEq C] in
/-- If every state has one more circle, the state sum is multiplied by `δ`. -/
theorem stateSum_succ (c : Finset C → ℕ) :
    stateSum (fun S => c S + 1) = loopValue * stateSum c := by
  rw [stateSum_add_const, pow_one]

omit [DecidableEq C] in
/-- Renaming the crossings along a bijection does not change the state sum. -/
theorem stateSum_map_equiv (e : C' ≃ C) (c : Finset C → ℕ) :
    stateSum (fun S' : Finset C' => c (S'.map e.toEmbedding)) = stateSum c := by
  unfold stateSum
  rw [Fintype.card_congr e]
  refine Fintype.sum_equiv e.finsetCongr _ _ fun S' => ?_
  rw [Equiv.finsetCongr_apply, Finset.card_map]

/-! ### Expansion at one crossing -/

/-- **Expansion at a crossing.**  If `x` is the only crossing outside the range of `e`, the state
sum is `T` times the state sum of the states that do not contain `x`, plus `T⁻¹` times the state
sum of the states that contain `x`: the relation `⟨D⟩ = A ⟨D_A⟩ + A⁻¹ ⟨D_B⟩`. -/
theorem stateSum_skein (e : C' ↪ C) (x : C) (hx : ∀ u, e u ≠ x)
    (hcov : ∀ v, v = x ∨ ∃ u, e u = v) (c : Finset C → ℕ) :
    stateSum c = T 1 * stateSum (fun S' : Finset C' => c (S'.map e))
      + T (-1) * stateSum (fun S' : Finset C' => c (insert x (S'.map e))) := by
  have hX : ∀ v, v ∈ ({x} : Finset C) ↔ ∀ u, e u ≠ v := by
    intro v
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact hx
    · intro hv
      rcases hcov v with h | ⟨u, hu⟩
      · exact h
      · exact absurd hu (hv u)
  rw [stateSum_eq_sum_local e {x} hX, sum_powerset_singleton]
  have h1 : ∀ S' : Finset C', S'.map e ∪ {x} = insert x (S'.map e) := fun S' => by
    rw [Finset.union_comm, Finset.insert_eq]
  simp only [Finset.card_singleton, Finset.card_empty, Finset.union_empty, h1]
  norm_num

/-- **A curl whose `A`-smoothing splits off a circle.**  If the states without `x` have one circle
more than the corresponding states of the small diagram, and the states with `x` have the same
number, the state sum is `-T ^ 3` times that of the small diagram. -/
theorem stateSum_kink (e : C' ↪ C) (x : C) (hx : ∀ u, e u ≠ x)
    (hcov : ∀ v, v = x ∨ ∃ u, e u = v) (c : Finset C → ℕ) (c' : Finset C' → ℕ)
    (hA : ∀ S' : Finset C', c (S'.map e) = c' S' + 1)
    (hB : ∀ S' : Finset C', c (insert x (S'.map e)) = c' S') :
    stateSum c = -T 3 * stateSum c' := by
  rw [stateSum_skein e x hx hcov, stateSum_congr hA, stateSum_congr hB, stateSum_succ,
    loopValue_eq, T_three_eq]
  linear_combination (-T (-1) * stateSum c') * T_one_mul_T_neg_one

/-- **A curl whose `B`-smoothing splits off a circle.**  If the states with `x` have one circle
more than the corresponding states of the small diagram, and the states without `x` have the same
number, the state sum is `-T ^ (-3)` times that of the small diagram. -/
theorem stateSum_kink' (e : C' ↪ C) (x : C) (hx : ∀ u, e u ≠ x)
    (hcov : ∀ v, v = x ∨ ∃ u, e u = v) (c : Finset C → ℕ) (c' : Finset C' → ℕ)
    (hA : ∀ S' : Finset C', c (S'.map e) = c' S')
    (hB : ∀ S' : Finset C', c (insert x (S'.map e)) = c' S' + 1) :
    stateSum c = -T (-3) * stateSum c' := by
  rw [stateSum_skein e x hx hcov, stateSum_congr hA, stateSum_congr hB, stateSum_succ,
    loopValue_eq, T_neg_three_eq]
  linear_combination (-T 1 * stateSum c') * T_one_mul_T_neg_one

/-! ### A bigon -/

/-- **Removing a bigon.**  Let `x ≠ y` be the only crossings outside the range of `e`.  Suppose
that the states containing `x` but not `y` have the circles of the corresponding state of the small
diagram, that adding `y` alone to a state without `x`, `y` adds one circle, and that adding both
does not change the number of circles.  Then the two state sums agree. -/
theorem stateSum_bigon (e : C' ↪ C) (x y : C) (hxy : x ≠ y) (hx : ∀ u, e u ≠ x)
    (hy : ∀ u, e u ≠ y) (hcov : ∀ v, v = x ∨ v = y ∨ ∃ u, e u = v) (c : Finset C → ℕ)
    (c' : Finset C' → ℕ)
    (hx' : ∀ S' : Finset C', c (insert x (S'.map e)) = c' S')
    (hy' : ∀ S' : Finset C', c (insert y (S'.map e)) = c (S'.map e) + 1)
    (hxy' : ∀ S' : Finset C', c (insert x (insert y (S'.map e))) = c (S'.map e)) :
    stateSum c = stateSum c' := by
  have hX : ∀ v, v ∈ ({x, y} : Finset C) ↔ ∀ u, e u ≠ v := by
    intro v
    rw [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact hx
      · exact hy
    · intro hv
      rcases hcov v with h | h | ⟨u, hu⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd hu (hv u)
  rw [stateSum_eq_sum_local e {x, y} hX, sum_powerset_pair hxy]
  have h1 : ∀ S' : Finset C', S'.map e ∪ {x} = insert x (S'.map e) := fun S' => by
    rw [Finset.union_comm, Finset.insert_eq]
  have h2 : ∀ S' : Finset C', S'.map e ∪ {y} = insert y (S'.map e) := fun S' => by
    rw [Finset.union_comm, Finset.insert_eq]
  have h3 : ∀ S' : Finset C', S'.map e ∪ {x, y} = insert x (insert y (S'.map e)) := fun S' => by
    rw [Finset.union_comm, Finset.insert_union, Finset.singleton_union]
  simp only [Finset.card_pair hxy, Finset.card_singleton, Finset.card_empty, Finset.union_empty,
    h1, h2, h3]
  rw [stateSum_congr hx', stateSum_congr hy', stateSum_congr hxy', stateSum_succ]
  norm_num
  rw [loopValue_eq, T_two_eq, T_neg_two_eq]
  ring

/-! ### A triangle -/

/-- The circle counts of the eight local states at a triangle with corners `x`, `y`, `z`.
The flags `tx ty tz` say at which corners the smoothing joins the two ends that lie on the sides
of the triangle (it cuts the corner off).  If all three corners are cut off the triangle is a
circle of its own and the outside is closed as in `Pc`; if two are, the outside is closed as in
`Pc` again; if exactly one is, as in `Qx`, `Qy`, `Qz`; if none is, as in `Ps`. -/
def triangleCount (Pc Ps Qx Qy Qz : Finset C → ℕ) (tx ty tz : Bool) (S : Finset C) : ℕ :=
  match tx, ty, tz with
  | true, true, true => Pc S + 1
  | true, true, false => Pc S
  | true, false, true => Pc S
  | false, true, true => Pc S
  | true, false, false => Qx S
  | false, true, false => Qy S
  | false, false, true => Qz S
  | false, false, false => Ps S

/-- The weight of the smoothing that cuts the corner off: `T⁻¹` if this is the `B`-smoothing
(flag `true`), `T` if it is the `A`-smoothing. -/
noncomputable def cutWeight (b : Bool) : ℤ[T;T⁻¹] := if b then T (-1) else T 1

/-- The weight of the smoothing that does not cut the corner off. -/
noncomputable def passWeight (b : Bool) : ℤ[T;T⁻¹] := if b then T 1 else T (-1)

/-- The state sum, over the crossings other than `x`, `y`, `z`, of a circle count that is only
evaluated on sets avoiding these three crossings. -/
noncomputable def outerSum (x y z : C) (P : Finset C → ℕ) : ℤ[T;T⁻¹] :=
  stateSum fun S' : Finset {v : C // v ∉ ({x, y, z} : Finset C)} =>
    P (S'.map (Function.Embedding.subtype _))

/-- **Expansion at a triangle.**  Let `x`, `y`, `z` be three distinct crossings and let `bx`,
`by`, `bz` say whether the `B`-smoothing at the crossing cuts the corner off.  If the circle count
of every state is given by `triangleCount`, read at the local types of the state and at its part
outside `x`, `y`, `z`, then the state sum is the combination of the five outer sums shown. -/
theorem stateSum_triangle_expand {x y z : C} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (bx bY bz : Bool) (Pc Ps Qx Qy Qz : Finset C → ℕ) (c : Finset C → ℕ)
    (h : ∀ S, c S = triangleCount Pc Ps Qx Qy Qz (decide (x ∈ S) == bx) (decide (y ∈ S) == bY)
      (decide (z ∈ S) == bz) (S \ {x, y, z})) :
    stateSum c =
      (cutWeight bx * cutWeight bY * cutWeight bz * loopValue
          + cutWeight bx * cutWeight bY * passWeight bz
          + cutWeight bx * passWeight bY * cutWeight bz
          + passWeight bx * cutWeight bY * cutWeight bz) * outerSum x y z Pc
        + cutWeight bx * passWeight bY * passWeight bz * outerSum x y z Qx
        + passWeight bx * cutWeight bY * passWeight bz * outerSum x y z Qy
        + passWeight bx * passWeight bY * cutWeight bz * outerSum x y z Qz
        + passWeight bx * passWeight bY * passWeight bz * outerSum x y z Ps := by
  classical
  have hX : ∀ v, v ∈ ({x, y, z} : Finset C) ↔
      ∀ u : {v : C // v ∉ ({x, y, z} : Finset C)}, Function.Embedding.subtype _ u ≠ v := by
    intro v
    constructor
    · rintro hv ⟨u, hu⟩ rfl
      exact hu hv
    · intro hv
      by_contra hvX
      exact hv ⟨v, hvX⟩ rfl
  have hxX : x ∈ ({x, y, z} : Finset C) := by simp
  have hyX : y ∈ ({x, y, z} : Finset C) := by simp
  have hzX : z ∈ ({x, y, z} : Finset C) := by simp
  have hmem : ∀ (v : C), v ∈ ({x, y, z} : Finset C) →
      ∀ (S' : Finset {v : C // v ∉ ({x, y, z} : Finset C)}) (s : Finset C),
      (v ∈ S'.map (Function.Embedding.subtype _) ∪ s) = (v ∈ s) := by
    intro v hv S' s
    refine propext ⟨fun h' => ?_, fun h' => Finset.mem_union_right _ h'⟩
    rcases Finset.mem_union.1 h' with h'' | h''
    · obtain ⟨u, _, rfl⟩ := Finset.mem_map.1 h''
      exact absurd hv u.2
    · exact h''
  have hsdiff : ∀ (S' : Finset {v : C // v ∉ ({x, y, z} : Finset C)}) (s : Finset C),
      s ⊆ ({x, y, z} : Finset C) →
      (S'.map (Function.Embedding.subtype _) ∪ s) \ {x, y, z} =
        S'.map (Function.Embedding.subtype _) := by
    intro S' s hs
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h' | h', hvX⟩
      · exact h'
      · exact absurd (hs h') hvX
    · intro h'
      refine ⟨Or.inl h', ?_⟩
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.1 h'
      exact u.2
  have key : ∀ s : Finset C, s ⊆ ({x, y, z} : Finset C) →
      (stateSum fun S' : Finset {v : C // v ∉ ({x, y, z} : Finset C)} =>
          c (S'.map (Function.Embedding.subtype _) ∪ s)) =
        stateSum fun S' : Finset {v : C // v ∉ ({x, y, z} : Finset C)} =>
          triangleCount Pc Ps Qx Qy Qz (decide (x ∈ s) == bx) (decide (y ∈ s) == bY)
            (decide (z ∈ s) == bz) (S'.map (Function.Embedding.subtype _)) := by
    intro s hs
    refine stateSum_congr fun S' => ?_
    rw [h, hsdiff S' s hs]
    simp only [hmem x hxX, hmem y hyX, hmem z hzX]
  have hyx : y ≠ x := hxy.symm
  have hzx : z ≠ x := hxz.symm
  have hzy : z ≠ y := hyz.symm
  have hcard : ({x, y, z} : Finset C).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  rw [stateSum_eq_sum_local (Function.Embedding.subtype _) {x, y, z} hX,
    sum_powerset_triple hxy hxz hyz]
  rw [key ∅ (by simp), key {z} (by simp), key {y} (by simp),
    key {y, z} (by simp), key {x} (by simp),
    key {x, z} (by simp [Finset.insert_subset_iff]),
    key {x, y} (by simp [Finset.insert_subset_iff]),
    key {x, y, z} (Finset.Subset.refl _)]
  have e1 : (fun S' : Finset {v : C // v ∉ ({x, y, z} : Finset C)} =>
        Pc (S'.map (Function.Embedding.subtype _)) + 1) =
      fun S' => (fun S'' : Finset {v : C // v ∉ ({x, y, z} : Finset C)} =>
        Pc (S''.map (Function.Embedding.subtype _))) S' + 1 := rfl
  have b1 : (true == false) = false := rfl
  have b2 : (false == true) = false := rfl
  have b3 : (true == true) = true := rfl
  have b4 : (false == false) = true := rfl
  cases bx <;> cases bY <;> cases bz <;>
    simp only [hcard, Finset.card_empty, Finset.card_singleton, Finset.card_pair hxy,
      Finset.card_pair hxz, Finset.card_pair hyz,
      Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, hxy, hxz, hyz, hyx, hzx, hzy,
      or_false, or_true, decide_true, decide_false, b1, b2, b3, b4,
      triangleCount, cutWeight, passWeight, outerSum, if_true, if_false, Bool.false_eq_true] <;>
    rw [e1, stateSum_succ] <;>
    simp only [← T_add] <;>
    norm_num <;>
    ring

/-- **Moving a strand across a crossing.**  Let `x`, `y`, `z` be three distinct crossings of two
diagrams with the same crossings, and let `bx`, `by`, `bz`, not all equal, say whether the
`B`-smoothing at the crossing cuts the corner of the triangle off.  If the circle counts of the
two diagrams are given by `triangleCount` with the roles of `Pc` and `Ps` exchanged, the two
state sums agree. -/
theorem stateSum_triangle {x y z : C} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (bx bY bz : Bool) (hb : ¬(bx = bY ∧ bY = bz)) (Pc Ps Qx Qy Qz : Finset C → ℕ)
    (c₁ c₂ : Finset C → ℕ)
    (h₁ : ∀ S, c₁ S = triangleCount Pc Ps Qx Qy Qz (decide (x ∈ S) == bx) (decide (y ∈ S) == bY)
      (decide (z ∈ S) == bz) (S \ {x, y, z}))
    (h₂ : ∀ S, c₂ S = triangleCount Ps Pc Qx Qy Qz (decide (x ∈ S) == bx) (decide (y ∈ S) == bY)
      (decide (z ∈ S) == bz) (S \ {x, y, z})) :
    stateSum c₁ = stateSum c₂ := by
  rw [stateSum_triangle_expand hxy hxz hyz bx bY bz Pc Ps Qx Qy Qz c₁ h₁,
    stateSum_triangle_expand hxy hxz hyz bx bY bz Ps Pc Qx Qy Qz c₂ h₂]
  cases bx <;> cases bY <;> cases bz <;>
    first
    | exact absurd ⟨rfl, rfl⟩ hb
    | (simp only [cutWeight, passWeight, if_true, if_false, Bool.false_eq_true, loopValue,
        mul_sub, mul_neg, ← T_add]
       norm_num
       ring)

/-! ### Exchanging the two smoothings -/

/-- The loop value is fixed by `T ↦ T⁻¹`. -/
theorem invert_loopValue : invert loopValue = loopValue := by
  rw [loopValue, map_sub, map_neg, invert_T, invert_T, neg_neg]
  abel

/-- **Mirror image.**  If the circle count of the second diagram at a state is that of the first
at the complementary state, the second state sum is obtained from the first by `T ↦ T⁻¹`. -/
theorem stateSum_compl (c : Finset C → ℕ) :
    stateSum (fun S => c Sᶜ) = invert (stateSum c) := by
  unfold stateSum
  rw [map_sum]
  refine Fintype.sum_bijective (fun S : Finset C => Sᶜ)
    ⟨compl_injective, compl_surjective⟩ _ _ fun S => ?_
  rw [map_mul, map_pow, invert_T, invert_loopValue, Finset.card_compl]
  have hle : S.card ≤ Fintype.card C := Finset.card_le_univ S
  congr 2
  push_cast [Nat.cast_sub hle]
  ring

end StateSum
