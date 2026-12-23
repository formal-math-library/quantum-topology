/-
Bands of faces along a side of a beta curve.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Weights

/-!
# Bands of faces

The unmarked faces along a side that meets a marked face are different.  So a band of them lies
below every domain that contains them, and its sum over a generator with a point at one of its ends
is one.  In a map of bigons and squares the edges across a row of unmarked squares join the darts
along its two sides.

## Main definitions

* `FurtherProofs.BorderedSlides.IsBand`: unmarked faces along a side.
* `FurtherProofs.BorderedSlides.IsNiceMap`: maps of bigons and squares.

## Main results

* `FurtherProofs.BorderedSlides.IsBand.turn_pow_ne`: unmarked faces along a side are different.
* `FurtherProofs.BorderedSlides.IsBand.band_le`: bands below a domain.
* `FurtherProofs.BorderedSlides.IsBand.dartSum_start`, `dartSum_end`: the sum over a generator.
* `FurtherProofs.BorderedSlides.IsNiceMap.sA_turn_pow`: rows of squares.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {a : M.Dart} {n : ℕ} {ι κ : Type} {C : Curves M ι κ} {X : Set M.Dart}
  {v : M.Dart → ℤ}

/-- A side of a beta curve stays on it. -/
theorem beta_turn_pow (C : Curves M ι κ) (i : ℕ) (x : M.Dart) :
    C.beta ((turn M ^ i) x) = C.beta x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, turn_apply, C.beta_sB, C.beta_fA, ih]

/-- Darts on different beta curves have different crossings. -/
theorem notMem_crossing_of_beta {x y : M.Dart} (h : C.beta x ≠ C.beta y) : x ∉ crossing y := by
  rintro (rfl | rfl | rfl | rfl) <;> simp [C.beta_fA, C.beta_fB] at h

/-- All quadrants at a point of a generator belong to it. -/
theorem IsTuple.crossing_subset (hX : IsTuple C X) {x : M.Dart} (hx : x ∈ X) : crossing x ⊆ X := by
  rintro y (rfl | rfl | rfl | rfl)
  exacts [hx, hX.fA_mem _ hx, hX.fB_mem _ hx, hX.fA_mem _ (hX.fB_mem _ hx)]

/-- Darts along a side at a crossing on it: the dart of the crossing, or that of the next face. -/
theorem eq_of_mem_crossing {i j : ℤ} :
    ((turn M ^ i) a ∈ crossing ((turn M ^ j) a) → (turn M ^ i) a = (turn M ^ j) a) ∧
      (M.sB ((turn M ^ i) a) ∈ crossing ((turn M ^ j) a) →
        (turn M ^ i) a = (turn M ^ (j + 1)) a) := by
  have hp : ∀ i : ℤ, M.parity ((turn M ^ i) a) = M.parity a := fun i => parity_turn_zpow i a
  have hne : ∀ i j : ℤ, (turn M ^ i) a ≠ (turn M ^ j) (M.sB (M.fB a)) := fun i j h => by
    refine turn_zpow_ne (i - j) a ((turn M ^ j).injective ?_)
    rw [← h, ← Equiv.Perm.mul_apply, ← zpow_add]
    congr 2
    ring
  constructor
  · rintro (h | h | h | h)
    · exact h
    · have := congrArg M.parity h
      simp [hp] at this
    · have := congrArg M.parity h
      simp [hp] at this
    · rw [fB_turn_zpow, fA_turn_zpow, sB_turn_zpow] at h
      exact absurd h (hne _ _)
  · rintro (h | h | h | h)
    · have := congrArg M.parity h
      simp [hp] at this
    · rw [fA_turn_zpow] at h
      exact M.sB_injective h
    · have h' := congrArg M.sB h
      rw [M.sB_sB, fB_turn_zpow, sB_turn_zpow] at h'
      exact absurd h' (hne _ _)
    · have := congrArg M.parity h
      simp [hp] at this

/-- The darts of a generator along a side on which it has a point. -/
theorem IsTuple.eq_of_turn_mem (hX : IsTuple C X) {j : ℕ} (hj : (turn M ^ j) a ∈ X) (i : ℕ) :
    ((turn M ^ i) a ∈ X → (turn M ^ i) a = (turn M ^ j) a) ∧
      (M.sB ((turn M ^ i) a) ∈ X → (turn M ^ i) a = (turn M ^ (j + 1)) a) := by
  have h := eq_of_mem_crossing (a := a) (i := i) (j := j)
  have e : ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [e] at h
  simp only [zpow_natCast] at h
  refine ⟨fun hi => h.1 (hX.beta_unique _ hj _ hi ?_), fun hi => h.2 (hX.beta_unique _ hj _ hi ?_)⟩
  · rw [beta_turn_pow, beta_turn_pow]
  · rw [C.beta_sB, beta_turn_pow, beta_turn_pow]

/-- The sum of a band over a set counts its darts there. -/
theorem dartSum_band (S : Set M.Dart) (a : M.Dart) (n : ℕ) :
    dartSum S (band a n) = ∑ i ∈ Finset.range n, (S.indicator 1 ((turn M ^ (i + 1)) a) +
      S.indicator 1 (M.sB ((turn M ^ (i + 1)) a)) : ℤ) := by
  classical
  have hf := S.toFinite
  have key : ∀ (z : M.Dart) (g : M.Dart → ℤ), g z = 1 → (∀ d, d ≠ z → g d = 0) →
      ∑ d ∈ hf.toFinset, g d = S.indicator 1 z := fun z g h1 h0 => by
    by_cases hz : z ∈ S
    · rw [Finset.sum_eq_single z (fun d _ hd => h0 d hd) fun h => absurd (hf.mem_toFinset.2 hz) h,
        h1, Set.indicator_of_mem hz, Pi.one_apply]
    · rw [Finset.sum_eq_zero fun d hd => h0 d fun e => hz (e ▸ hf.mem_toFinset.1 hd),
        Set.indicator_of_notMem hz]
  simp only [dartSum, finsum_mem_eq_finite_toFinset_sum _ hf, band]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_add_distrib, key _ _ (single_self _) fun d hd => single_of_ne hd,
    key (M.sB ((turn M ^ (i + 1)) a)) _ (by rw [M.sB_sB, single_self]) fun d hd =>
      single_of_ne fun e => hd (by rw [← e, M.sB_sB])]

/-- The sum of a band over a set without points on it. -/
theorem dartSum_band_eq_zero (hX : ∀ x ∈ X, M.fA x ∈ X) (h : ∀ i ≤ n, (turn M ^ i) a ∉ X) :
    dartSum X (band a n) = 0 := by
  rw [dartSum_band]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [Set.indicator_of_notMem (h _ (by omega)), Set.indicator_of_notMem, add_zero]
  intro h'
  rw [pow_succ', Equiv.Perm.mul_apply, turn_apply, M.sB_sB] at h'
  exact h i (by omega) (by simpa using hX _ h')

/-- A band contains its darts. -/
theorem one_le_band {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) : 1 ≤ band a n ((turn M ^ i) a) := by
  have h0 : ∀ z d : M.Dart, 0 ≤ single z d := fun z d => by
    unfold single
    split_ifs <;> simp
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => add_nonneg (h0 _ _) (h0 _ _))
    (Finset.mem_range.2 h2))
  rw [single_self]
  exact le_add_of_nonneg_right (h0 _ _)

/-- A band lies on one beta curve. -/
theorem band_eq_zero_of_beta {d : M.Dart} (hd : C.beta d ≠ C.beta a) : band a n d = 0 :=
  Finset.sum_eq_zero fun i _ => by
    rw [single_of_ne, single_of_ne, add_zero]
    · intro h
      exact hd (by rw [← C.beta_sB, h, beta_turn_pow])
    · rintro rfl
      exact hd (beta_turn_pow _ _ _)

/-! ### Unmarked faces along a side -/

/-- The `n` faces after `a` along a side are unmarked, their crossings belong to the diagram, and
the side meets a marked face. -/
structure IsBand (C : Curves M ι κ) (a : M.Dart) (n : ℕ) : Prop where
  /-- The side meets a marked face. -/
  marked : ∃ i : ℕ, M.marked ((turn M ^ i) a)
  /-- The faces are unmarked. -/
  unmarked : ∀ i, 1 ≤ i → i ≤ n → ¬ M.marked ((turn M ^ i) a)
  /-- The crossings belong to the diagram. -/
  free : ∀ i ≤ n, (turn M ^ i) a ∈ C.free

namespace IsBand

variable (hb : IsBand C a n)
include hb

/-- **Unmarked faces along a side are different**, if the side meets a marked face. -/
theorem turn_pow_ne {i j : ℕ} (hij : i < j) (hj : j ≤ n) : (turn M ^ i) a ≠ (turn M ^ j) a := by
  intro h
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have hp : (turn M ^ (p + 1)) a = a := by
    refine (turn M ^ i).injective ?_
    rw [← Equiv.Perm.mul_apply, ← pow_add, h, add_assoc]
  obtain ⟨N, hN⟩ := hb.marked
  have hq : (turn M ^ N) a = (turn M ^ (N % (p + 1))) a := by
    conv_lhs => rw [← Nat.mod_add_div N (p + 1)]
    rw [pow_add, Equiv.Perm.mul_apply, pow_mul,
      Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hp]
  rw [hq] at hN
  rcases Nat.eq_zero_or_pos (N % (p + 1)) with h0 | h0
  · rw [h0, pow_zero, Equiv.Perm.one_apply, ← hp] at hN
    exact hb.unmarked (p + 1) (by omega) (by omega) hN
  · exact hb.unmarked _ h0 (by have := Nat.mod_lt N p.add_one_pos; omega) hN

/-- The points at the two ends of a band are different. -/
theorem notMem_crossing (hn : 1 ≤ n) : (turn M ^ n) a ∉ crossing a := by
  intro h'
  have := (eq_of_mem_crossing (a := a) (i := n) (j := 0)).1 (by simpa using h')
  refine hb.turn_pow_ne (i := 0) (j := n) (by omega) le_rfl ?_
  simpa using this.symm

/-- **Bands below a domain.** -/
theorem band_le (hB : ∀ d, v (M.sB d) = v d) (h0 : ∀ d, 0 ≤ v d)
    (h1 : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ v ((turn M ^ i) a)) (d : M.Dart) : band a n d ≤ v d := by
  classical
  have key : ∀ d, M.parity d = M.parity a → band a n d ≤ v d := by
    intro d hd
    have hpar : ∀ i : ℕ, M.parity ((turn M ^ i) a) = M.parity a := fun i => by
      have := parity_turn_zpow i a
      rwa [zpow_natCast] at this
    have hs : ∀ i : ℕ, single ((turn M ^ i) a) (M.sB d) = 0 := fun i =>
      single_of_ne (M.ne_of_parity (by rw [M.parity_sB, hpar, hd]; simp))
    simp only [band, hs, add_zero]
    by_cases h : ∃ i < n, d = (turn M ^ (i + 1)) a
    · obtain ⟨i, hi, rfl⟩ := h
      rw [Finset.sum_eq_single i (fun j hj hji => single_of_ne fun e => ?_) fun hi' => ?_]
      · exact (single_self _).trans_le (h1 (i + 1) (by omega) (by omega))
      · rw [Finset.mem_range] at hj
        rcases lt_or_gt_of_ne hji with h | h
        · exact hb.turn_pow_ne (i := j + 1) (j := i + 1) (by omega) (by omega) e.symm
        · exact hb.turn_pow_ne (i := i + 1) (j := j + 1) (by omega) (by omega) e
      · exact absurd (Finset.mem_range.2 hi) hi'
    · exact (Finset.sum_eq_zero fun i hi =>
        single_of_ne fun e => h ⟨i, Finset.mem_range.1 hi, e⟩).trans_le (h0 d)
  by_cases hd : M.parity d = M.parity a
  · exact key d hd
  · rw [← band_sB, ← hB]
    refine key _ ?_
    rw [M.parity_sB]
    revert hd
    cases M.parity d <;> cases M.parity a <;> simp

/-- A band vanishes on marked faces and outside the diagram. -/
theorem eq_zero {d : M.Dart} (hd : M.marked d ∨ d ∉ C.free) : band a n d = 0 := by
  classical
  refine le_antisymm ?_ (band_nonneg _ _ _)
  let g : M.Dart → ℤ := fun d =>
    if ¬ M.marked d ∧ d ∈ C.free ∧ M.sB d ∈ C.free then 1 else 0
  have hg : g d = 0 := if_neg fun h => hd.elim h.1 fun h' => h' h.2.1
  rw [← hg]
  refine hb.band_le (v := g) (fun d => ?_) (fun d => ?_) (fun i h1 h2 => ?_) d
  · simp only [g, M.marked_sB, M.sB_sB]
    exact if_congr (by tauto) rfl rfl
  · simp only [g]
    split_ifs <;> simp
  · have h3 : M.sB ((turn M ^ i) a) ∈ C.free := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
      rw [pow_succ', Equiv.Perm.mul_apply, turn_apply, M.sB_sB, C.free_fA]
      exact hb.free j (by omega)
    simp only [g]
    rw [if_pos ⟨hb.unmarked i h1 h2, hb.free i h2, h3⟩]

/-- **The sum over a generator with a point at the start of a band.** -/
theorem dartSum_start (hX : IsTuple C X) (hn : 1 ≤ n) (h : a ∈ X) : dartSum X (band a n) = 1 := by
  classical
  have h0 := fun i => hX.eq_of_turn_mem (j := 0) (a := a) h i
  simp only [pow_zero, Equiv.Perm.one_apply] at h0
  have h1 : ∀ i, i < n → (turn M ^ (i + 1)) a ∉ X := fun i hi hi' => by
    refine hb.turn_pow_ne (i := 0) (j := i + 1) (by omega) (by omega) ?_
    rw [pow_zero, Equiv.Perm.one_apply, (h0 _).1 hi']
  rw [dartSum_band, Finset.sum_eq_single 0 (fun i hi hi0 => ?_) fun h' =>
    absurd (Finset.mem_range.2 hn) h']
  · have h2 : M.sB ((turn M ^ (0 + 1)) a) ∈ X := by
      rw [zero_add, pow_one, turn_apply, M.sB_sB]
      exact hX.fA_mem _ h
    rw [Set.indicator_of_notMem (h1 0 hn), Set.indicator_of_mem h2, zero_add, Pi.one_apply]
  · rw [Finset.mem_range] at hi
    rw [Set.indicator_of_notMem (h1 i hi), Set.indicator_of_notMem fun h' => ?_, zero_add]
    exact hb.turn_pow_ne (i := 0 + 1) (j := i + 1) (by omega) (by omega) ((h0 _).2 h').symm

/-- **The sum over a generator with a point at the end of a band.** -/
theorem dartSum_end (hX : IsTuple C X) (hn : 1 ≤ n) (h : (turn M ^ n) a ∈ X) :
    dartSum X (band a n) = 1 := by
  classical
  have h0 := fun i => hX.eq_of_turn_mem h i
  have h1 : ∀ i, i < n → M.sB ((turn M ^ (i + 1)) a) ∉ X := fun i hi hi' => by
    have := (h0 _).2 hi'
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at this
    exact hb.turn_pow_ne hi le_rfl ((turn M).injective this)
  rw [dartSum_band, Finset.sum_eq_single (n - 1) (fun i hi hi0 => ?_) fun h' =>
    absurd (Finset.mem_range.2 (by omega)) h']
  · have h2 : (turn M ^ (n - 1 + 1)) a ∈ X := by rwa [Nat.sub_add_cancel hn]
    rw [Set.indicator_of_mem h2, Set.indicator_of_notMem (h1 _ (by omega)), add_zero, Pi.one_apply]
  · rw [Finset.mem_range] at hi
    rw [Set.indicator_of_notMem (h1 i hi), Set.indicator_of_notMem fun h' => ?_, zero_add]
    exact hb.turn_pow_ne (i := i + 1) (j := n) (by omega) le_rfl ((h0 _).1 h')

end IsBand

/-! ### Maps of bigons and squares -/

/-- The unmarked faces are bigons and squares, and no domain without corners is non-negative but
zero. -/
structure IsNiceMap (C : Curves M ι κ) : Prop where
  /-- The unmarked faces are bigons and squares. -/
  comm : ∀ x, ¬ M.marked x → M.sA (M.sB x) = M.sB (M.sA x)
  /-- The only non-negative domain without corners is zero. -/
  eq_zero : ∀ u : M.Dart → ℤ, IsDomain C.free ∅ ∅ u → u = 0

namespace IsNiceMap

variable (hC : IsNiceMap C)
include hC

/-- **Squares one after the other** join the darts along two sides. -/
theorem sA_turn_pow (hu : ∀ i, 1 ≤ i → i ≤ n → ¬ M.marked ((turn M ^ i) a)) {i : ℕ} (hi : i ≤ n) :
    M.sA ((turn M ^ i) a) = (turn M ^ i) (M.sA a) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := hu (i + 1) (by omega) hi
    rw [pow_succ', Equiv.Perm.mul_apply, turn_apply] at h ⊢
    rw [hC.comm _ fun h' => h ((M.marked_sB _).2 h'), M.sA_fA, ih (by omega), ← turn_apply,
      ← Equiv.Perm.mul_apply, ← pow_succ']

/-- A band read on the other side of a row of squares. -/
theorem band_sA (hb : IsBand C a n) (d : M.Dart) : band a n (M.sA d) = band (M.sA a) n d := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have h := hC.sA_turn_pow hb.unmarked (i := i + 1) (by omega)
  rw [← h]
  refine congrArg₂ _ (single_congr ⟨fun e => by rw [← e, M.sA_sA], fun e => by rw [e, M.sA_sA]⟩)
    (single_congr ?_)
  have hz := hC.comm _ (hb.unmarked (i + 1) (by omega) (by omega))
  constructor <;> intro e
  · rw [← M.sB_sB (M.sA _), ← hz, ← e, M.sB_sB, M.sA_sA]
  · rw [← M.sB_sB d, e, ← hz, M.sA_sA, M.sB_sB]

/-- The other side of a row of squares. -/
theorem isBand_sA (hb : IsBand C a n) (hf : ∀ i ≤ n, (turn M ^ i) (M.sA a) ∈ C.free)
    (hm : ∃ i : ℕ, M.marked ((turn M ^ i) (M.sA a))) : IsBand C (M.sA a) n :=
  ⟨hm, fun i h1 h2 => by
    rw [← hC.sA_turn_pow hb.unmarked h2, M.marked_sA]
    exact hb.unmarked i h1 h2, hf⟩

end IsNiceMap

end FurtherProofs.BorderedSlides
