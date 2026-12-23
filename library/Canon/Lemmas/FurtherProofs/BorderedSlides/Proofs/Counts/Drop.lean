/-
The stretch along a beta curve on which a domain has a drop.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Bands

/-!
# The drop of a domain across a beta curve

If the value of a domain of index one drops across a beta curve one side of which meets a marked
face, then it drops by one, from a point of one generator to a point of the other.

## Main results

* `FurtherProofs.BorderedSlides.IsDomain.exists_ends`: the two ends of the drop.
* `FurtherProofs.BorderedSlides.IsDomain.eq_of_stretch`: rows end on both sides at once.
* `FurtherProofs.BorderedSlides.IsDomain.points_of_weight`: the other points of the generators.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {a : M.Dart}

/-- A marked face on a side is reached in both directions. -/
theorem exists_marked_pow (hm : ∃ i : ℤ, M.marked ((turn M ^ i) a)) :
    (∃ i : ℕ, M.marked ((turn M ^ i) a)) ∧ ∃ i : ℕ, M.marked ((turn M ^ i) (M.sB a)) := by
  have key : ∀ b, (∃ i : ℤ, M.marked ((turn M ^ i) b)) → ∃ i : ℕ, M.marked ((turn M ^ i) b) := by
    rintro b ⟨i, hi⟩
    have h0 : (0 : ℤ) < orderOf (turn M) := by exact_mod_cast orderOf_pos (turn M)
    refine ⟨(i % orderOf (turn M)).toNat, ?_⟩
    rwa [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne'), zpow_mod_orderOf]
  refine ⟨key a hm, key _ ?_⟩
  obtain ⟨i, hi⟩ := hm
  exact ⟨-i, by rwa [← sB_turn_zpow, M.marked_sB]⟩

variable {ι κ : Type} {C : Curves M ι κ} {X Y : Set M.Dart} {v : M.Dart → ℤ}

namespace IsDomain

variable (hv : IsDomain C.free X Y v)
include hv

/-- The drop across the curve stays the same up to the first point at which the generators
differ. -/
theorem drop_turn_pow (x : M.Dart) (i : ℕ) (hi : ∀ j < i, (turn M ^ j) x ∈ C.free ∧
    ((turn M ^ j) x ∈ X ↔ (turn M ^ j) x ∈ Y)) :
    v ((turn M ^ i) x) - v (M.fB ((turn M ^ i) x)) = v x - v (M.fB x) := by
  classical
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨h1, h2⟩ := hi i (Nat.lt_succ_self i)
    rw [pow_succ', Equiv.Perm.mul_apply, hv.drop_turn, ih fun j hj => hi j (by omega),
      hv.corner _ h1]
    by_cases h : (turn M ^ i) x ∈ X <;> simp [h, h2.1, mt h2.2]

/-- The first point along a side at which the generators differ. -/
theorem exists_first (hd : v (M.fB a) < v a) (hm : ∃ i : ℕ, M.marked ((turn M ^ i) a))
    (hfree : ∀ i : ℕ, (∀ j ≤ i, ¬ M.marked ((turn M ^ j) a)) → (turn M ^ i) a ∈ C.free) :
    ∃ k : ℕ, (∀ i ≤ k, v ((turn M ^ i) a) - v (M.fB ((turn M ^ i) a)) = v a - v (M.fB a)) ∧
      (turn M ^ k) a ∈ C.free ∧ ¬ ((turn M ^ k) a ∈ X ↔ (turn M ^ k) a ∈ Y) := by
  classical
  have hN := Nat.find_spec hm
  have hfr : ∀ i < Nat.find hm, (turn M ^ i) a ∈ C.free := fun i hi =>
    hfree i fun j hj => Nat.find_min hm (by omega)
  have hex : ∃ k, k < Nat.find hm ∧ ¬ ((turn M ^ k) a ∈ X ↔ (turn M ^ k) a ∈ Y) := by
    by_contra! h
    have h' := hv.drop_turn_pow a _ fun j hj => ⟨hfr j hj, h j hj⟩
    rw [hv.marked _ hN] at h'
    have := hv.nonneg (M.fB ((turn M ^ Nat.find hm) a))
    omega
  obtain ⟨hk, hXY⟩ := Nat.find_spec hex
  refine ⟨_, fun i hi => hv.drop_turn_pow a i fun j hj => ⟨hfr j (by omega), ?_⟩, hfr _ hk, hXY⟩
  by_contra h
  exact Nat.find_min hex (m := j) (by omega) ⟨by omega, h⟩

/-- **The two ends of a drop.** -/
theorem exists_ends (hX : IsTuple C X) (hY : IsTuple C Y) (hw : weight X Y v ≤ 4)
    (hs : dartSign a = 1) (hd : v (M.fB a) < v a) (hm : ∃ i : ℤ, M.marked ((turn M ^ i) a))
    (hfree : ∀ b, b = a ∨ b = M.sB a → ∀ i : ℕ, (∀ j ≤ i, ¬ M.marked ((turn M ^ j) b)) →
      (turn M ^ i) b ∈ C.free) :
    ∃ k l : ℕ, (∀ i ≤ k, v ((turn M ^ i) a) = v (M.fB ((turn M ^ i) a)) + 1) ∧
      (∀ i ≤ l, v ((turn M ^ i) (M.sB a)) = v (M.fB ((turn M ^ i) (M.sB a))) + 1) ∧
      (turn M ^ k) a ∈ X \ Y ∧ (turn M ^ l) (M.sB a) ∈ Y \ X := by
  classical
  have hnn := hv.nonneg
  obtain ⟨hm1, hm2⟩ := exists_marked_pow hm
  have hd' : v (M.sB a) - v (M.fB (M.sB a)) = v a - v (M.fB a) := by
    rw [hv.sB, ← M.sB_fB, hv.sB]
  obtain ⟨k, hk, hkF, hkX⟩ := hv.exists_first hd hm1 (hfree a (.inl rfl))
  obtain ⟨l, hl, hlF, hlX⟩ := hv.exists_first (a := M.sB a) (by omega) hm2 (hfree _ (.inr rfl))
  rw [hd'] at hl
  set A := (turn M ^ k) a with hA
  set B := (turn M ^ l) (M.sB a) with hB
  have hpos : ∀ d, v d - v (M.fB d) = v a - v (M.fB a) → ¬ M.marked d := fun d h h' => by
    rw [hv.marked d h'] at h
    have := hnn (M.fB d)
    omega
  -- the two points are different
  have hne : B ∉ crossing A := by
    have hA' : A = (turn M ^ (k : ℤ)) a := by rw [zpow_natCast]
    have hB' : B = M.sB ((turn M ^ (-(l : ℤ))) a) := by
      rw [sB_turn_zpow, neg_neg, zpow_natCast]
    intro h
    rw [hA', hB'] at h
    have h' := (eq_of_mem_crossing (a := a)).2 h
    have hp : (turn M ^ (k + l + 1)) a = a := by
      refine (turn M ^ (-(l : ℤ))).injective ?_
      rw [h', ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2
      push_cast
      ring
    obtain ⟨N, hN⟩ := hm1
    have hq : (turn M ^ N) a = (turn M ^ (N % (k + l + 1))) a := by
      conv_lhs => rw [← Nat.mod_add_div N (k + l + 1)]
      rw [pow_add, Equiv.Perm.mul_apply, pow_mul,
        Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hp]
    have hlt := Nat.mod_lt N (show 0 < k + l + 1 by omega)
    rw [hq] at hN
    rcases le_or_gt (N % (k + l + 1)) k with h0 | h0
    · exact hpos _ (hk _ h0) hN
    · refine hpos _ (hl (k + l + 1 - N % (k + l + 1)) (by omega)) ?_
      rw [← zpow_natCast, ← neg_neg (((k + l + 1 - N % (k + l + 1) : ℕ)) : ℤ), ← sB_turn_zpow,
        M.marked_sB]
      convert hN using 1
      conv_lhs => rw [← hp]
      rw [← zpow_natCast, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2
      omega
  have hbeta : C.beta A = C.beta B := by
    rw [hA, hB, beta_turn_pow, beta_turn_pow, C.beta_sB]
  have hXu : A ∈ X → B ∉ X := fun h h' => hne (hX.beta_unique _ h _ h' hbeta)
  have hYu : A ∈ Y → B ∉ Y := fun h h' => hne (hY.beta_unique _ h _ h' hbeta)
  have hsA : dartSign A = 1 := by rw [hA, dartSign_turn_pow, hs]
  have hsB : dartSign B = -1 := by rw [hB, dartSign_turn_pow, dartSign_sB, hs]
  have hle : ∀ {Z : Set M.Dart}, IsTuple C Z → ∀ d ∈ Z, around v d ≤ dartSum Z v :=
    fun hZ d hd => by
      simpa using sum_around_le hnn [d] _ (by simpa using hZ.crossing_subset hd) (by simp)
  have hE := dartSum_nonneg hnn (bigonDarts M)
  have hPX := dartSum_nonneg hnn X
  have hPY := dartSum_nonneg hnn Y
  have cA := hv.corner A hkF
  have cB := hv.corner B hlF
  have eA := hk k le_rfl
  have eB := hl l le_rfl
  rw [← hA] at eA
  rw [← hB] at eB
  have n1 := hnn (M.fB A)
  have n2 := hnn (M.fA (M.fB A))
  have n3 := hnn (M.fB B)
  have n4 := hnn (M.fA (M.fB B))
  have hXA := hle hX A
  have hXB := hle hX B
  have hYA := hle hY A
  have hYB := hle hY B
  have hmain : v a - v (M.fB a) = 1 ∧ (A ∈ X ∧ A ∉ Y) ∧ B ∈ Y ∧ B ∉ X := by
    simp only [cornerSum, around, weight, hsA, hsB] at cA cB hXA hXB hYA hYB hw ⊢
    by_cases h1 : A ∈ X <;> by_cases h2 : A ∈ Y <;> by_cases h3 : B ∈ X <;>
      by_cases h4 : B ∈ Y <;>
      simp [h1, h2, h3, h4] at hkX hlX hXu hYu cA cB hXA hXB hYA hYB ⊢ <;> omega
  refine ⟨k, l, fun i hi => ?_, fun i hi => ?_, hmain.2.1, hmain.2.2⟩
  · have := hk i hi
    omega
  · have := hl i hi
    omega

/-- The values on the two sides of a row of squares, up to the face after it. -/
theorem turn_pow_sA (hC : IsNiceMap C) {k : ℕ} (hk : ∀ i ≤ k, ¬ M.marked ((turn M ^ i) a)) {i : ℕ}
    (hi : i ≤ k + 1) : v ((turn M ^ i) (M.sA a)) = v ((turn M ^ i) a) := by
  rcases Nat.of_le_succ hi with hi | rfl
  · rw [← hC.sA_turn_pow (n := k) (fun j _ => hk j) hi, hv.sA]
  · rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, turn_apply, turn_apply, hv.sB, hv.sB,
      ← hC.sA_turn_pow (n := k) (fun j _ => hk j) le_rfl, ← M.sA_fA, hv.sA]

/-- **Stretches on the two sides of a row of squares** have the same length. -/
theorem eq_of_stretch (hC : IsNiceMap C) {k l : ℕ} (hk : ∀ i ≤ k, v ((turn M ^ i) a) ≠ 0)
    (hk' : v ((turn M ^ (k + 1)) a) = 0) (hl : ∀ i ≤ l, v ((turn M ^ i) (M.sA a)) ≠ 0)
    (hl' : v ((turn M ^ (l + 1)) (M.sA a)) = 0) : k = l := by
  have h := fun i => hv.turn_pow_sA hC (i := i) fun j hj hm => hk j hj (hv.marked _ hm)
  rcases lt_trichotomy k l with h0 | h0 | h0
  · exact absurd ((h _ le_rfl).trans hk') (hl _ h0)
  · exact h0
  · exact absurd ((h _ (by omega)).symm.trans hl') (hk _ h0)

/-- **The points of two generators.**  If some points of only one of the two generators and the
bigons already have the weight of a domain of index one, the other points are common and the domain
vanishes round them. -/
theorem points_of_weight (hX : IsTuple C X) (hY : IsTuple C Y) (hw : weight X Y v ≤ 4)
    {p q : List M.Dart} (hp : ∀ x ∈ p, x ∈ X \ Y) (hq : ∀ y ∈ q, y ∈ Y \ X)
    (hp' : p.Pairwise fun x y => y ∉ crossing x) (hq' : q.Pairwise fun x y => y ∉ crossing x)
    (hb : 4 ≤ dartSum (bigonDarts M) v + p.length + q.length) :
    weight X Y v = 4 ∧ (∀ x ∈ p, around v x = 1) ∧ (∀ y ∈ q, around v y = 1) ∧
      (∀ x ∈ X, (∀ z ∈ p, x ∉ crossing z) → x ∈ Y ∧ around v x = 0) ∧
      ∀ y ∈ Y, (∀ z ∈ q, y ∉ crossing z) → y ∈ X ∧ around v y = 0 := by
  have h0 : ∀ d, 0 ≤ around v d := fun d => by
    have h1 := hv.nonneg d
    have h2 := hv.nonneg (M.fA d)
    have h3 := hv.nonneg (M.fB d)
    have h4 := hv.nonneg (M.fA (M.fB d))
    unfold around
    omega
  have hone : ∀ l : List M.Dart, (∀ x ∈ l, 1 ≤ around v x) →
      (l.length : ℤ) ≤ (l.map (around v)).sum ∧
        ((l.map (around v)).sum ≤ l.length → ∀ x ∈ l, around v x = 1) := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro h
      rw [List.forall_mem_cons] at h
      obtain ⟨h1, h2⟩ := ih h.2
      rw [List.map_cons, List.sum_cons, List.length_cons, List.forall_mem_cons]
      push_cast
      exact ⟨by omega, fun h3 => ⟨by omega, h2 (by omega)⟩⟩
  have hXs := fun x (hx : x ∈ p) =>
    hv.one_le_around (hX.free (hp x hx).1) (by simp [(hp x hx).1, (hp x hx).2])
  have hYs := fun y (hy : y ∈ q) =>
    hv.one_le_around (hY.free (hq y hy).1) (by simp [(hq y hy).1, (hq y hy).2])
  obtain ⟨p1, p2⟩ := hone p hXs
  obtain ⟨q1, q2⟩ := hone q hYs
  have hpX := sum_around_le hv.nonneg p X (fun x hx => hX.crossing_subset (hp x hx).1) hp'
  have hqY := sum_around_le hv.nonneg q Y (fun x hx => hY.crossing_subset (hq x hx).1) hq'
  unfold weight at hw ⊢
  refine ⟨by omega, p2 (by omega), q2 (by omega), fun x hx hxp => ?_, fun y hy hyq => ?_⟩
  · have h := sum_around_le hv.nonneg (x :: p) X
      (List.forall_mem_cons.2 ⟨hX.crossing_subset hx, fun x hx => hX.crossing_subset (hp x hx).1⟩)
      (List.pairwise_cons.2 ⟨fun z hz h => hxp z hz (mem_crossing_comm.1 h), hp'⟩)
    rw [List.map_cons, List.sum_cons] at h
    have hx0 : around v x = 0 := by
      have := h0 x
      omega
    refine ⟨?_, hx0⟩
    by_contra hxY
    have := hv.one_le_around (hX.free hx) (by simp [hx, hxY])
    omega
  · have h := sum_around_le hv.nonneg (y :: q) Y
      (List.forall_mem_cons.2 ⟨hY.crossing_subset hy, fun x hx => hY.crossing_subset (hq x hx).1⟩)
      (List.pairwise_cons.2 ⟨fun z hz h => hyq z hz (mem_crossing_comm.1 h), hq'⟩)
    rw [List.map_cons, List.sum_cons] at h
    have hy0 : around v y = 0 := by
      have := h0 y
      omega
    refine ⟨?_, hy0⟩
    by_contra hyX
    have := hv.one_le_around (hY.free hy) (by simp [hy, hyX])
    omega

end IsDomain

end FurtherProofs.BorderedSlides
