/-
The towers of the cones of rational surgeries.
-/
import Canon.Lemmas.KnotFloer.PlusCone.NegativeCone
import Canon.Lemmas.KnotFloer.PlusCone.TauBound
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The towers for the labels of `p / q`

With the labels `s n = ⌊(i + p n) / q⌋`, `0 ≤ i < |p|`, the shifts are unbounded on both sides for
`p > 0` and at most `2 ⌊i / q⌋` for `p < 0`.  So for `p > 0` the bottom of the tower of the cone is
at most `-2 V_{⌊i / q⌋}`, and for `p < 0` it is at least `2 ⌊i / q⌋ - 1`, the value of the unknot.
If the corrections of two surgeries with slopes of opposite signs have sums that agree with those of
the unknot, then all the bottoms are those of the unknot.

## Main results

* `KnotFloer.PlusCone.exists_isLeast_towerDegrees`: the bottom exists.
* `KnotFloer.PlusCone.neg_two_mul_vee_mem_towerDegrees`, `two_mul_le_add_one_of_mem_towerDegrees`.
* `KnotFloer.PlusCone.bottoms_eq_of_sum_eq`.
-/

noncomputable section

open Finsupp

namespace KnotFloer.PlusCone

open SurgeryFormula HatCone

variable {G : Type*} {C : KnotComplex G} (hC : HasFlipEquivalence C)

/-- The shifts for `p / q` with `p > 0` are unbounded on both sides. -/
theorem exists_coneShift_gt {p q i : ℤ} (hp : 0 < p) (hq : 0 < q) (hi : 0 ≤ i) (hip : i < p)
    (L : ℤ) : (∃ a ≤ 0, L < coneShift (fun n => (i + p * n) / q) 1 a) ∧
      ∃ b, 0 < b ∧ L < coneShift (fun n => (i + p * n) / q) 1 b := by
  obtain ⟨σ, hσ, hσs, hσ0⟩ := exists_halfShift fun n => (i + p * n) / q
  have hneg : ∀ n : ℕ, (n : ℤ) ≤ σ (-n) := fun n => by
    induction n with
    | zero => simp [hσ0]
    | succ n ih =>
      have h := hσs (-((n + 1 : ℕ) : ℤ))
      rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring] at h
      have : (i + p * -((n + 1 : ℕ) : ℤ)) / q ≤ -1 := by
        have h0 : (i + p * -((n + 1 : ℕ) : ℤ)) / q < 0 := by
          refine Int.ediv_neg_of_neg_of_pos ?_ hq
          push_cast
          nlinarith
        omega
      omega
  have hmono : ∀ n : ℕ, 0 ≤ σ n := fun n => by
    induction n with
    | zero => simp [hσ0]
    | succ n ih =>
      have h := hσs n
      have : (0 : ℤ) ≤ (i + p * n) / q := Int.ediv_nonneg (by positivity) hq.le
      push_cast
      omega
  have hpos : ∀ n : ℕ, (n : ℤ) ≤ σ (q + n) := fun n => by
    induction n with
    | zero => simpa [Int.toNat_of_nonneg hq.le] using hmono q.toNat
    | succ n ih =>
      have h := hσs (q + n)
      have : (1 : ℤ) ≤ (i + p * (q + n)) / q := by
        rw [Int.le_ediv_iff_mul_le hq]
        nlinarith
      push_cast
      rw [← add_assoc]
      omega
  refine ⟨⟨-((max L 0).toNat + 1 : ℕ), by omega, ?_⟩,
    ⟨q + ((max L 0).toNat + 1 : ℕ), by omega, ?_⟩⟩ <;> rw [hσ]
  · have := hneg ((max L 0).toNat + 1)
    omega
  · have := hpos ((max L 0).toNat + 1)
    omega

/-- The shifts for `p / q` with `p < 0` are at most `2 ⌊i / q⌋`. -/
theorem coneShift_le_two_mul {p q i : ℤ} (hp : p < 0) (hq : 0 < q) (hi : 0 ≤ i) (hip : i < -p)
    (n : ℤ) : coneShift (fun n => (i + p * n) / q) 1 n ≤ 2 * (i / q) := by
  obtain ⟨σ, hσ, hσs, hσ0⟩ := exists_halfShift fun n => (i + p * n) / q
  have h1 : σ 1 = i / q := by
    have := hσs 0
    simp only [zero_add, mul_zero, add_zero] at this
    omega
  suffices σ n ≤ i / q by rw [hσ]; omega
  induction n using Int.inductionOn' (b := 1) with
  | zero => exact h1.le
  | succ k hk ih =>
    have h := hσs k
    have : (i + p * k) / q < 0 := Int.ediv_neg_of_neg_of_pos (by nlinarith) hq
    omega
  | pred k hk ih =>
    have h := hσs (k - 1)
    rw [sub_add_cancel] at h
    have : (0 : ℤ) ≤ (i + p * (k - 1)) / q := Int.ediv_nonneg (by nlinarith) hq.le
    omega

/-- The shifts for `p / q` with `p > 0` are non-negative. -/
theorem coneShift_nonneg {p q i : ℤ} (hp : 0 < p) (hq : 0 < q) (hi : 0 ≤ i) (hip : i < p) (n : ℤ) :
    0 ≤ coneShift (fun n => (i + p * n) / q) 1 n := by
  obtain ⟨σ, hσ, hσs, hσ0⟩ := exists_halfShift fun n => (i + p * n) / q
  suffices 0 ≤ σ n by rw [hσ]; omega
  induction n using Int.inductionOn' (b := 0) with
  | zero => exact hσ0.ge
  | succ k hk ih =>
    have h := hσs k
    have : (0 : ℤ) ≤ (i + p * k) / q := Int.ediv_nonneg (by nlinarith) hq.le
    omega
  | pred k hk ih =>
    have h := hσs (k - 1)
    rw [sub_add_cancel] at h
    have : (i + p * (k - 1)) / q < 0 := Int.ediv_neg_of_neg_of_pos (by nlinarith) hq
    omega

/-- The degrees of a cone with non-negative shifts are bounded below. -/
theorem exists_le_coneGrading {s : ℤ → ℤ} (hs : ∀ n, 0 ≤ coneShift s 1 n) :
    ∃ L, ∀ x, L ≤ coneGrading C s 1 x := by
  have := C.finite_generator
  obtain ⟨L, hL⟩ :=
    (Set.finite_range fun x => C.maslov x + 2 * min 0 (-C.alexander x) - 1).bddBelow
  refine ⟨L, ?_⟩
  rintro (⟨n, ⟨⟨x, a⟩, hp⟩⟩ | ⟨n, ⟨⟨x, a⟩, hp⟩⟩)
  · have h1 : L ≤ C.maslov x + 2 * min 0 (-C.alexander x) - 1 := hL ⟨x, rfl⟩
    have h2 := hs n
    have h3 := hs (n + 1)
    rw [coneShift_succ] at h3
    simp only [regionBasis, aRegion, Set.mem_ofPred_eq, le_max_iff] at hp
    simp only [coneGrading, Sum.elim_inl, infinityGrading]
    omega
  · have h1 : L ≤ C.maslov x + 2 * min 0 (-C.alexander x) - 1 := hL ⟨x, rfl⟩
    have h2 := hs n
    have h4 : (0 : ℤ) ≤ a := hp
    simp only [coneGrading, Sum.elim_inr, infinityGrading]
    omega

/-- **Each cone of a rational surgery with `p ≠ 0` has a bottom of its tower.** -/
theorem exists_isLeast_towerDegrees (hcol : HasSphereColumn C) {p q i : ℤ} (hp : p ≠ 0)
    (hq : 0 < q) (hi : 0 ≤ i) (hip : i < |p|) :
    ∃ β, IsLeast
      (towerDegrees (ZMod 2) (coneHomologyDegree C hC (fun n => (i + p * n) / q) 1)) β := by
  set s : ℤ → ℤ := fun n => (i + p * n) / q
  suffices h : (towerDegrees (ZMod 2) (coneHomologyDegree C hC s 1)).Nonempty ∧
      BddBelow (towerDegrees (ZMod 2) (coneHomologyDegree C hC s 1)) from
    ⟨_, Int.csInf_mem h.1 h.2, fun k hk => csInf_le h.2 hk⟩
  rcases lt_or_gt_of_ne hp with hp' | hp'
  · rw [abs_of_neg hp'] at hip
    refine ⟨exists_mem_towerDegrees_of_coneShift_le hcol hC (coneShift_le_two_mul hp' hq hi hip),
      ⟨2 * (i / q) - 1, fun k hk => ?_⟩⟩
    obtain ⟨c, hc⟩ := hcol
    obtain ⟨b, hb, -⟩ := hc.exists_sphereSeq
    have h := (coneShift_le_add_one_of_mem_towerDegrees hb
      (coneShift_le_two_mul hp' hq hi hip) hk 1).1
    have h1 := coneShift_succ s 0
    simp [coneShift, s] at h h1
    omega
  · rw [abs_of_pos hp'] at hip
    refine ⟨⟨_, coneShift_sub_vee_mem_towerDegrees hC (s := s) hcol 0
      (fun L => (exists_coneShift_gt hp' hq hi hip L).1)
      fun L => (exists_coneShift_gt hp' hq hi hip L).2⟩, ?_⟩
    obtain ⟨L, hL⟩ := exists_le_coneGrading (C := C) (coneShift_nonneg hp' hq hi hip)
    refine ⟨L, fun k hk => ?_⟩
    obtain ⟨f, hf, -, hne⟩ := (mem_towerDegrees_cone hC).1 hk 0
    by_contra hlt
    refine hne ?_
    rw [show f = 0 from support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun x hx => by
      have h1 : coneGrading C s 1 x = k + 2 * ((0 : ℕ) : ℤ) := hf hx
      have : L ≤ coneGrading C s 1 x := hL x
      omega), map_zero]
    exact zero_mem _

/-- **For `p > 0` the bottom of the tower of the cone of `i` is at most `-2 V_{⌊i / q⌋}`.** -/
theorem neg_two_mul_vee_mem_towerDegrees (hcol : HasSphereColumn C) {p q i : ℤ} (hp : 0 < p)
    (hq : 0 < q) (hi : 0 ≤ i) (hip : i < p) :
    -2 * vee C (i / q) ∈
      towerDegrees (ZMod 2) (coneHomologyDegree C hC (fun n => (i + p * n) / q) 1) := by
  have h := coneShift_sub_vee_mem_towerDegrees hC (s := fun n => (i + p * n) / q) hcol 0
    (fun L => (exists_coneShift_gt hp hq hi hip L).1)
    fun L => (exists_coneShift_gt hp hq hi hip L).2
  simpa [coneShift] using h

/-- **For `p < 0` the bottom of the tower of the cone of `i` is at least that of the unknot,
`2 ⌊i / q⌋ - 1`.** -/
theorem two_mul_le_add_one_of_mem_towerDegrees (hcol : HasSphereColumn C) {p q i k : ℤ}
    (hp : p < 0) (hq : 0 < q) (hi : 0 ≤ i) (hip : i < -p)
    (hk : k ∈ towerDegrees (ZMod 2) (coneHomologyDegree C hC (fun n => (i + p * n) / q) 1)) :
    2 * (i / q) ≤ k + 1 := by
  obtain ⟨c, hc⟩ := hcol
  obtain ⟨b, hb, -⟩ := hc.exists_sphereSeq
  have h := (coneShift_le_add_one_of_mem_towerDegrees hb
    (coneShift_le_two_mul hp hq hi hip) hk 1).1
  have h1 := coneShift_succ (fun n => (i + p * n) / q) 0
  simp [coneShift] at h h1 ⊢
  omega

/-- For `p < 0` the bottom of the tower of the cone of `0` is above that of the unknot when the
column is reached below the level zero. -/
theorem zero_lt_add_one_of_mem_towerDegrees (hcol : HasSphereColumn C) {p q m k : ℤ}
    (hp : p < 0) (hq : 0 < q) (hm : m < 0) (hreach : ReachesColumn C (columnPart m))
    (hk : k ∈ towerDegrees (ZMod 2) (coneHomologyDegree C hC (fun n => (0 + p * n) / q) 1)) :
    0 < k + 1 := by
  have h0 := two_mul_le_add_one_of_mem_towerDegrees hC hcol hp hq le_rfl (by omega) hk
  have hcol' := hcol
  obtain ⟨c, hc⟩ := hcol'
  obtain ⟨b, hb, -⟩ := hc.exists_sphereSeq
  obtain ⟨z, hz, hv, hh⟩ := exists_cycle_of_reachesColumn_neg hcol hb hC hm hreach
  have h := (coneShift_le_add_one_of_mem_towerDegrees hb
    (coneShift_le_two_mul hp hq le_rfl (by omega)) hk 0).2
  have key : ∀ j : ℤ, j = 0 → ∃ z, (aTower C j).d z = 0 ∧
      (verticalMap C j).1 z - b 0 ∈ LinearMap.range (columnTower C).d ∧
      (horizontalMap C j hC).1 z ∈ LinearMap.range (columnTower C).d := by
    rintro j rfl
    exact ⟨z, hz, hv, hh⟩
  obtain ⟨z', hz', hv', hh'⟩ := key ((0 + p * 0) / q) (by simp)
  have := h z' hz' hv' hh'
  simp [coneShift] at this h0
  omega

/-- **Sums of corrections force those of the unknot.**  Let the cones for `p / q` and `-p / q'`,
`p, q, q' > 0`, have bottoms `β i` and `β' i`, and let the corrections `β i` and
`β' i + 1 - 2 ⌊i / q'⌋` against the unknot have equal sums over `0 ≤ i < p`.  Then every bottom is
that of the unknot. -/
theorem bottoms_eq_of_sum_eq (hcol : HasSphereColumn C) {p q q' : ℤ}
    (hp : 0 < p) (hq : 0 < q) (hq' : 0 < q') {β β' : ℤ → ℤ}
    (hβ : ∀ i ∈ Finset.Ico 0 p, IsLeast
      (towerDegrees (ZMod 2) (coneHomologyDegree C hC (fun n => (i + p * n) / q) 1)) (β i))
    (hβ' : ∀ i ∈ Finset.Ico 0 p, IsLeast
      (towerDegrees (ZMod 2) (coneHomologyDegree C hC (fun n => (i + -p * n) / q') 1)) (β' i))
    (hsum : ∑ i ∈ Finset.Ico 0 p, β i = ∑ i ∈ Finset.Ico 0 p, (β' i + 1 - 2 * (i / q'))) :
    ∀ i ∈ Finset.Ico 0 p, β i = 0 ∧ β' i = 2 * (i / q') - 1 := by
  have hge : ∀ i ∈ Finset.Ico (0 : ℤ) p, 0 ≤ β' i + 1 - 2 * (i / q') := fun i hi => by
    have := two_mul_le_add_one_of_mem_towerDegrees hC hcol (neg_neg_iff_pos.2 hp) hq'
      (Finset.mem_Ico.1 hi).1 (by rw [neg_neg]; exact (Finset.mem_Ico.1 hi).2) (hβ' i hi).1
    omega
  have hnonpos : ∀ i ∈ Finset.Ico (0 : ℤ) p, β i ≤ 0 := fun i hi => by
    have := (hβ i hi).2 (neg_two_mul_vee_mem_towerDegrees hC hcol hp hq (Finset.mem_Ico.1 hi).1
      (Finset.mem_Ico.1 hi).2)
    have := vee_nonneg hcol (i / q)
    omega
  have hS : ∑ i ∈ Finset.Ico 0 p, β i = 0 := le_antisymm (Finset.sum_nonpos hnonpos)
    (hsum ▸ Finset.sum_nonneg hge)
  intro i hi
  have := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).1 hS i hi
  have := (Finset.sum_eq_zero_iff_of_nonneg hge).1 (hsum ▸ hS) i hi
  omega

end KnotFloer.PlusCone
