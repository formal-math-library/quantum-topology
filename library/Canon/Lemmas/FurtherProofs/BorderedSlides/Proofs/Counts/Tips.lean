/-
Domains that contain a bigon next to a marked face.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Rows

/-!
# Domains that contain a bigon next to a marked face

In a map of bigons and squares let the beta edge of a bigon have a marked face beyond it.  A domain
of index one that contains the bigon consists of it and some squares on both sides of it, one after
the other, and has no chord.

## Main definitions

* `FurtherProofs.BorderedSlides.back`: some steps back along a side.
* `FurtherProofs.BorderedSlides.IsTip`: such a bigon.

## Main results

* `FurtherProofs.BorderedSlides.IsTip.exists_band`: the domains that contain the bigon.
* `FurtherProofs.BorderedSlides.IsTip.band_mem_rigid`: the converse.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {a : M.Dart} {k l n : ℕ} {ι κ : Type} {C : Curves M ι κ} {X Y : Set M.Dart}
  {v : M.Dart → ℤ}

/-! ### Both directions along a side -/

/-- The dart `l + 1` steps back along a side. -/
def back (l : ℕ) (a : M.Dart) : M.Dart := M.fA ((turn M ^ l) (M.sB a))

/-- Steps back are negative powers. -/
theorem back_eq (l : ℕ) (a : M.Dart) : back l a = (turn M ^ (-(l + 1) : ℤ)) a := by
  have h := fA_turn_zpow l (M.sB a)
  rw [zpow_natCast] at h
  rw [back, h, sB_turn_zpow, M.sB_sB]

/-- Along a side the sign stays the same. -/
@[simp]
theorem dartSign_back (l : ℕ) (a : M.Dart) : dartSign (back l a) = dartSign a := by
  rw [back, dartSign_fA, dartSign_turn_pow, dartSign_sB, neg_neg]

/-- Forwards again. -/
theorem turn_pow_back (l i : ℕ) (a : M.Dart) :
    (turn M ^ (i + (l + 1))) (back l a) = (turn M ^ i) a := by
  rw [back_eq, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_natCast]
  congr 2
  push_cast
  ring

/-- The darts on the way, read from the other end of the first edge. -/
theorem turn_pow_back_of_le {i : ℕ} (hi : i ≤ l) (a : M.Dart) :
    (turn M ^ i) (back l a) = M.fA ((turn M ^ (l - i)) (M.sB a)) := by
  rw [← back, back_eq, back_eq, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add]
  congr 2
  omega

/-- Unmarked faces in both directions along a side. -/
theorem isBand_back (hm : ∃ i : ℤ, M.marked ((turn M ^ i) a))
    (hk : ∀ i ≤ k, ¬ M.marked ((turn M ^ i) a) ∧ (turn M ^ i) a ∈ C.free)
    (hl : ∀ i ≤ l, ¬ M.marked ((turn M ^ i) (M.sB a)) ∧ (turn M ^ i) (M.sB a) ∈ C.free) :
    IsBand C (back l a) (k + l + 1) where
  marked := by
    obtain ⟨⟨i, hi⟩, -⟩ := exists_marked_pow hm
    exact ⟨_, by rwa [turn_pow_back]⟩
  unmarked i h1 h2 := by
    rcases le_or_gt (l + 1) i with h | h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [turn_pow_back]
      exact (hk j (by omega)).1
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
      rw [pow_succ', Equiv.Perm.mul_apply, turn_pow_back_of_le (by omega), turn_apply, M.fA_fA,
        M.marked_sB]
      exact (hl _ (by omega)).1
  free i hi := by
    rcases le_or_gt (l + 1) i with h | h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [turn_pow_back]
      exact (hk j (by omega)).2
    · rw [turn_pow_back_of_le (by omega), C.free_fA]
      exact (hl _ (by omega)).2

/-- A band is passed through in both directions. -/
theorem band_reverse (a : M.Dart) (n : ℕ) : band (M.sB ((turn M ^ (n + 1)) a)) n = band a n := by
  funext d
  rw [band, band, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have h : (turn M ^ (n - 1 - i + 1)) (M.sB ((turn M ^ (n + 1)) a)) =
      M.sB ((turn M ^ (i + 1)) a) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, sB_turn_zpow, sB_turn_zpow,
      ← Equiv.Perm.mul_apply, ← zpow_add]
    congr 2
    omega
  rw [h, add_comm]
  refine congrArg₂ _ (single_congr ?_) (single_congr ?_)
  · exact M.sB_injective.eq_iff
  · exact ⟨fun e => by rw [e, M.sB_sB], fun e => by rw [← e, M.sB_sB]⟩

namespace IsNiceMap

variable (hC : IsNiceMap C)
include hC

/-- Across a row of squares in both directions. -/
theorem sA_back (ha : ¬ M.marked a) (hl : ∀ i ≤ l, ¬ M.marked ((turn M ^ i) (M.sB a))) :
    M.sA (back l a) = back l (M.sA a) := by
  rw [back, M.sA_fA, hC.sA_turn_pow (n := l) (fun i _ => hl i) le_rfl, hC.comm a ha, ← back]

variable (ha : M.sA a = M.sB a) (hb : IsBand C (back n a) (2 * n + 1))
include ha hb

/-- Across a row of squares with a bigon in the middle. -/
theorem sA_turn_tip {i : ℕ} (hi : i ≤ 2 * n + 1) : M.sA ((turn M ^ i) (back n a)) =
    M.sB ((turn M ^ (2 * n + 2 - i)) (back n a)) := by
  have hu : ∀ i ≤ n, ¬ M.marked ((turn M ^ i) a) := fun i hi => by
    rw [← turn_pow_back n]
    exact hb.unmarked _ (by omega) (by omega)
  have ha0 : ¬ M.marked a := hu 0 (Nat.zero_le n)
  have hu' : ∀ i ≤ n, ¬ M.marked ((turn M ^ i) (M.sB a)) := fun i hi => by
    rw [← ha, ← hC.sA_turn_pow (n := n) (fun j _ => hu j) hi, M.marked_sA]
    exact hu i hi
  rw [hC.sA_turn_pow hb.unmarked hi, hC.sA_back ha0 hu', ha, back_eq, back_eq, ← zpow_natCast,
    ← zpow_natCast, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add,
    sB_turn_zpow]
  congr 2
  omega

/-- The band round a bigon is constant on faces. -/
theorem band_sA_tip (d : M.Dart) :
    band (back n a) (2 * n + 1) (M.sA d) = band (back n a) (2 * n + 1) d := by
  have h := hC.sA_turn_tip ha hb (i := 0) (by omega)
  rw [pow_zero, Equiv.Perm.one_apply] at h
  rw [hC.band_sA hb, h, show 2 * n + 2 - 0 = 2 * n + 1 + 1 by omega, band_reverse]

/-- The band round a bigon contains one bigon. -/
theorem dartSum_bigonDarts_tip : dartSum (bigonDarts M) (band (back n a) (2 * n + 1)) = 2 := by
  classical
  have hbig : ∀ d, M.sB d ∈ bigonDarts M ↔ d ∈ bigonDarts M := fun d => by
    show M.sA (M.sB d) = M.sB (M.sB d) ↔ M.sA d = M.sB d
    rw [M.sB_sB]
    exact ⟨fun h => by rw [← h, M.sA_sA, h], fun h => by rw [← h, M.sA_sA]⟩
  have hmid : (turn M ^ (n + 1)) (back n a) = a := by
    have := turn_pow_back n 0 a
    rwa [zero_add, pow_zero, Equiv.Perm.one_apply] at this
  rw [dartSum_band, Finset.sum_eq_single n (fun i hi hin => ?_) fun h' =>
    absurd (Finset.mem_range.2 (by omega)) h']
  · have h : a ∈ bigonDarts M := ha
    rw [hmid, Set.indicator_of_mem h, Set.indicator_of_mem ((hbig a).2 h)]
    rfl
  · rw [Finset.mem_range] at hi
    have h : (turn M ^ (i + 1)) (back n a) ∉ bigonDarts M := fun h => by
      have h' := M.sB_injective ((hC.sA_turn_tip ha hb (i := i + 1) (by omega)).symm.trans h)
      rcases lt_or_gt_of_ne hin with h0 | h0
      · exact hb.turn_pow_ne (by omega) (by omega) h'.symm
      · exact hb.turn_pow_ne (by omega) (by omega) h'
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hbig _).1 h), add_zero]

end IsNiceMap

/-- The end of the band round a bigon. -/
theorem turn_pow_back_tip (n : ℕ) (a : M.Dart) :
    (turn M ^ (2 * n + 1)) (back n a) = (turn M ^ n) a := by
  rw [show 2 * n + 1 = n + (n + 1) by ring, turn_pow_back]

/-- The corners of the band round a bigon. -/
theorem cornerSum_tip (hs : dartSign a = 1) (d : M.Dart) :
    cornerSum (band (back n a) (2 * n + 1)) d =
      dartSign d * (pts [(turn M ^ n) a] d - pts [(turn M ^ n) (M.sB a)] d) := by
  rw [cornerSum_band, turn_pow_back_tip, dartSign_back, hs, back,
    crossing_eq (x := (turn M ^ n) (M.sB a)) (y := M.fA _) (.inr (.inl rfl))]
  simp

/-- A bigon next to a marked face, beside a side that meets a marked face.  The crossings along the
squares on both sides of it belong to the diagram. -/
structure IsTip (C : Curves M ι κ) (a : M.Dart) : Prop where
  /-- The face is a bigon. -/
  sA_eq : M.sA a = M.sB a
  /-- The direction in which the bigon is passed through. -/
  sign : dartSign a = 1
  /-- The face beyond its beta edge is marked. -/
  beyond : M.marked (M.fB a)
  /-- The side meets a marked face. -/
  marked : ∃ i : ℤ, M.marked ((turn M ^ i) a)
  /-- The crossings belong to the diagram. -/
  free : ∀ b, b = a ∨ b = M.sB a → ∀ i : ℕ, (∀ j ≤ i, ¬ M.marked ((turn M ^ j) b)) →
    (turn M ^ i) b ∈ C.free

namespace IsDomain

variable (hv : IsDomain C.free X Y v)
include hv

/-- A bigon has two darts. -/
theorem two_mul_le_bigonDarts (ha : M.sA a = M.sB a) : 2 * v a ≤ dartSum (bigonDarts M) v := by
  classical
  have h := dartSum_le (s := {a, M.sB a}) (X := bigonDarts M) hv.nonneg (by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ha
    · show M.sA (M.sB a) = M.sB (M.sB a)
      rw [M.sB_sB, ← ha, M.sA_sA])
  rwa [Finset.sum_pair (M.sB_ne_self a).symm, hv.sB, ← two_mul] at h

/-- The face after the end of a drop is not in the domain. -/
theorem turn_pow_succ_eq_zero (h : around v ((turn M ^ k) a) = 1)
    (h' : v ((turn M ^ k) a) = v (M.fB ((turn M ^ k) a)) + 1) : v ((turn M ^ (k + 1)) a) = 0 := by
  have n1 := hv.nonneg (M.fA ((turn M ^ k) a))
  have n2 := hv.nonneg (M.fB ((turn M ^ k) a))
  have n3 := hv.nonneg (M.fA (M.fB ((turn M ^ k) a)))
  rw [pow_succ', Equiv.Perm.mul_apply, turn_apply, hv.sB]
  unfold around at h
  omega

/-- The faces of a domain in both directions along a side. -/
theorem one_le_back (hk : ∀ i ≤ k, v ((turn M ^ i) a) ≠ 0)
    (hl : ∀ i ≤ l, v ((turn M ^ i) (M.sB a)) ≠ 0) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ k + l + 1) :
    1 ≤ v ((turn M ^ i) (back l a)) := by
  have h3 : v ((turn M ^ i) (back l a)) ≠ 0 := by
    rcases le_or_gt (l + 1) i with h | h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [turn_pow_back]
      exact hk j (by omega)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
      rw [pow_succ', Equiv.Perm.mul_apply, turn_pow_back_of_le (by omega), turn_apply, M.fA_fA,
        hv.sB]
      exact hl _ (by omega)
  have := hv.nonneg ((turn M ^ i) (back l a))
  omega

end IsDomain

namespace IsTip

variable (hT : IsTip C a) (hC : IsNiceMap C)
include hT hC

/-- The squares on both sides of a bigon. -/
theorem isBand (hu : ∀ i ≤ n, ¬ M.marked ((turn M ^ i) a)) : IsBand C (back n a) (2 * n + 1) := by
  have hu' : ∀ i ≤ n, ¬ M.marked ((turn M ^ i) (M.sB a)) := fun i hi => by
    rw [← hT.sA_eq, ← hC.sA_turn_pow (n := n) (fun j _ => hu j) hi, M.marked_sA]
    exact hu i hi
  rw [two_mul]
  exact isBand_back hT.marked
    (fun i hi => ⟨hu i hi, hT.free _ (.inl rfl) i fun j hj => hu j (hj.trans hi)⟩)
    fun i hi => ⟨hu' i hi, hT.free _ (.inr rfl) i fun j hj => hu' j (hj.trans hi)⟩

/-- The ends of the band round a bigon are points of the generators. -/
theorem mem (hu : ∀ i ≤ n, ¬ M.marked ((turn M ^ i) a))
    (hXY : Differ X Y [(turn M ^ n) a] [(turn M ^ n) (M.sB a)]) :
    (turn M ^ n) a ∈ X ∧ (turn M ^ n) (M.sB a) ∈ Y := by
  have hne : (turn M ^ n) a ∉ crossing ((turn M ^ n) (M.sB a)) := by
    have := (hT.isBand hC hu).notMem_crossing (by omega)
    rwa [turn_pow_back_tip, back,
      crossing_eq (x := (turn M ^ n) (M.sB a)) (y := M.fA _) (.inr (.inl rfl))] at this
  exact ⟨(hXY.mem (by simp) (by simpa using hne)).1, (hXY.symm.mem (by simp)
    (by simpa using fun h => hne (mem_crossing_comm.1 h))).1⟩

variable (hX : IsTuple C X) (hY : IsTuple C Y)
include hX hY

/-- **Bands round a bigon are domains of index one.** -/
theorem band_mem_rigid (hu : ∀ i ≤ n, ¬ M.marked ((turn M ^ i) a))
    (hXY : Differ X Y [(turn M ^ n) a] [(turn M ^ n) (M.sB a)]) {σ : Type} {z : σ → M.Dart}
    (hz : ∀ j, z j ∉ C.free) : band (back n a) (2 * n + 1) ∈ rigid C.free z 0 4 X Y ∧
      band (back n a) (2 * n + 1) a ≠ 0 := by
  have hb := hT.isBand hC hu
  obtain ⟨hA, hB⟩ := hT.mem hC hu hXY
  refine ⟨⟨⟨hC.band_sA_tip hT.sA_eq hb, band_sB _ _, fun d hd => hb.eq_zero (.inl hd),
    band_nonneg _ _, fun d _ => ?_⟩, fun j => hb.eq_zero (.inr (hz j)), ?_⟩, ?_⟩
  · rw [cornerSum_tip hT.sign]
    linear_combination (dartSign d) * (hXY d).symm
  · rw [weight, hC.dartSum_bigonDarts_tip hT.sA_eq hb, hb.dartSum_end hX (by omega)
      (by rwa [turn_pow_back_tip]), hb.dartSum_start hY (by omega) (hY.fA_mem _ hB)]
    norm_num
  · have h1 := one_le_band (a := back n a) (n := 2 * n + 1) (i := 0 + (n + 1)) (by omega) (by omega)
    rw [turn_pow_back, pow_zero, Equiv.Perm.one_apply] at h1
    omega

/-- **A domain of index one with a bigon next to a marked face** is a row of squares on both sides
of the bigon. -/
theorem exists_band (hv : IsDomain C.free X Y v) (hw : weight X Y v ≤ 4) (h1 : v a ≠ 0) :
    weight X Y v = 4 ∧ ∃ n : ℕ, (∀ i ≤ n, ¬ M.marked ((turn M ^ i) a)) ∧
      Differ X Y [(turn M ^ n) a] [(turn M ^ n) (M.sB a)] ∧ v = band (back n a) (2 * n + 1) := by
  have hnn := hv.nonneg
  have hva : v (M.fB a) < v a := by
    have := hnn a
    rw [hv.marked _ hT.beyond]
    omega
  obtain ⟨k, l, hk, hl, hA, hB⟩ := hv.exists_ends hX hY hw hT.sign hva hT.marked hT.free
  have hE := hv.two_mul_le_bigonDarts hT.sA_eq
  have hb4 : 4 ≤ dartSum (bigonDarts M) v + [(turn M ^ k) a].length +
      [(turn M ^ l) (M.sB a)].length := by
    have := hnn (M.fB a)
    simp only [List.length_singleton]
    omega
  obtain ⟨hw4, hA1, hB1, -⟩ := hv.points_of_weight hX hY hw (p := [(turn M ^ k) a])
    (q := [(turn M ^ l) (M.sB a)]) (by simpa using hA) (by simpa using hB) (by simp) (by simp) hb4
  have hXY := hv.differ hX hY hw (p := [(turn M ^ k) a])
    (q := [(turn M ^ l) (M.sB a)]) (by simpa using hA) (by simpa using hB) (by simp) (by simp) hb4
  have hpos : ∀ d, v d = v (M.fB d) + 1 → v d ≠ 0 := fun d h => by
    have := hnn (M.fB d)
    omega
  have hkl : k = l := by
    refine hv.eq_of_stretch hC (a := a) (fun i hi => hpos _ (hk i hi))
      (hv.turn_pow_succ_eq_zero (by simpa using hA1) (hk k le_rfl)) (fun i hi => ?_) ?_
    · rw [hT.sA_eq]
      exact hpos _ (hl i hi)
    · rw [hT.sA_eq]
      exact hv.turn_pow_succ_eq_zero (by simpa using hB1) (hl l le_rfl)
  subst hkl
  have hu : ∀ i ≤ k, ¬ M.marked ((turn M ^ i) a) := fun i hi h =>
    hpos _ (hk i hi) (hv.marked _ h)
  have hb := hT.isBand hC hu
  refine ⟨hw4, k, hu, hXY, hv.eq_of_le hC.eq_zero (hC.band_sA_tip hT.sA_eq hb) (band_sB _ _)
    (fun d hd => ?_) (band_nonneg _ _) (hb.band_le hv.sB hnn ?_)⟩
  · rw [cornerSum_tip hT.sign, hv.corner d hd]
    linear_combination (dartSign d) * (hXY d).symm
  · rw [two_mul]
    exact hv.one_le_back (fun i hi => hpos _ (hk i hi)) fun i hi => hpos _ (hl i hi)

/-- **At most one domain of index one contains the bigon.** -/
theorem eq_of_ne_zero (hv : IsDomain C.free X Y v) (hw : weight X Y v ≤ 4) (h1 : v a ≠ 0)
    {w : M.Dart → ℤ} (hv' : IsDomain C.free X Y w) (hw' : weight X Y w ≤ 4) (h1' : w a ≠ 0) :
    v = w := by
  obtain ⟨-, n, hn, hXY, rfl⟩ := hT.exists_band hC hX hY hv hw h1
  obtain ⟨-, m, hm, hXY', rfl⟩ := hT.exists_band hC hX hY hv' hw' h1'
  have key : ∀ {m n : ℕ}, (∀ i ≤ n, ¬ M.marked ((turn M ^ i) a)) → (turn M ^ m) a ∈ X →
      (turn M ^ n) a ∈ X → ¬ m < n := fun {m n} hn h h' hmn => by
    have h2 := (hX.eq_of_turn_mem h' m).1 h
    rw [← turn_pow_back n m, ← turn_pow_back n n] at h2
    exact (hT.isBand hC hn).turn_pow_ne (by omega) (by omega) h2
  have h2 := (hT.mem hC hn hXY).1
  have h3 := (hT.mem hC hm hXY').1
  obtain rfl : n = m := le_antisymm (not_lt.1 (key hn h3 h2)) (not_lt.1 (key hm h2 h3))
  rfl

end IsTip

end FurtherProofs.BorderedSlides
