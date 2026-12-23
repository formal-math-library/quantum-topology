/-
Curves in space over the pictures by boxes.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.Rounding.Lifts
import Canon.Lemmas.FloerLinks.SameLink.CrossParam
import Canon.Lemmas.FloerLinks.Sweep.Configurations.Boxes
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Lifts of pictures by boxes

With a time and a height at each node, the times of a turn running from `0` to `1`, the turns of a
picture by boxes form periodic curves in space over its diagram, one for each cycle of the
permutation that follows the turns.  The turns of a cycle share the period equally.

## Main definitions and results

* `FloerLinks.Sweep.chainPath`: paths joined one after the other.
* `FloerLinks.Sweep.Cycles`: a numbering of the cycles of a permutation.
* `FloerLinks.Sweep.IsTimed`: admissible times and heights.
* `FloerLinks.Sweep.boxLift`: the curves.
* `FloerLinks.Sweep.IsTimed.boxLift_apply`: the curves on the interval of a segment.
* `FloerLinks.Sweep.IsTimed.lifts`: they lift the diagram.
-/

open Set AffineMap GlFoam GlFoam.Witness FoamCat
open FloerLinks.SameLink (det2_smul_smul)

noncomputable section

namespace FloerLinks.Sweep

section Chain

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The paths `γ 0, …, γ (r - 1)` one after the other. -/
def chainPath (γ : ℕ → ℝ → V) (a : ℕ → ℝ) (r : ℕ) (s : ℝ) : V :=
  γ 0 (a 0) + ∑ j ∈ Finset.range r, (γ j s - γ j (a j))

omit [NormedSpace ℝ V] in
/-- A chain of continuous paths is continuous. -/
theorem continuous_chainPath {γ : ℕ → ℝ → V} {a : ℕ → ℝ} {r : ℕ}
    (hγ : ∀ j, Continuous (γ j)) : Continuous (chainPath γ a r) :=
  continuous_const.add (continuous_finsetSum _ fun j _ => (hγ j).sub continuous_const)

omit [NormedSpace ℝ V] in
/-- **A chain follows its paths.**  Each path stands still before its interval and after it, and
begins where the one before stops. -/
theorem chainPath_eq {γ : ℕ → ℝ → V} {a : ℕ → ℝ} {r : ℕ}
    (hlo : ∀ j < r, ∀ s ≤ a j, γ j s = γ j (a j))
    (hhi : ∀ j < r, ∀ s, a (j + 1) ≤ s → γ j s = γ j (a (j + 1)))
    (hjoin : ∀ j, j + 1 < r → γ j (a (j + 1)) = γ (j + 1) (a (j + 1)))
    (hmono : ∀ j < r, a j ≤ a (j + 1)) {k : ℕ} (hk : k < r) {s : ℝ}
    (hs : s ∈ Icc (a k) (a (k + 1))) : chainPath γ a r s = γ k s := by
  have hle : ∀ i j, i ≤ j → j ≤ r → a i ≤ a j := fun i j hij hjr => by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (ih (by omega)).trans (hmono j (by omega))
  have hpre : ∀ j ≤ k, γ 0 (a 0) + ∑ i ∈ Finset.range j, (γ i s - γ i (a i)) = γ j (a j) :=
      fun j hj => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih (by omega),
        hhi j (by omega) s ((hle (j + 1) k hj hk.le).trans hs.1), hjoin j (by omega)]
      abel
  have hrest : ∑ i ∈ Finset.range r, (γ i s - γ i (a i)) =
      ∑ i ∈ Finset.range (k + 1), (γ i s - γ i (a i)) := by
    refine (Finset.sum_subset (Finset.range_mono hk) fun i hi hi' => ?_).symm
    simp only [Finset.mem_range, not_lt] at hi hi'
    rw [hlo i hi s (hs.2.trans (hle (k + 1) i hi' hi.le)), sub_self]
  rw [chainPath, hrest, Finset.sum_range_succ, ← add_assoc, hpre k le_rfl]
  abel

/-- The segment from `p` to `q` over the interval from `a` to `b`, standing still outside it. -/
def heldSegment (a b : ℝ) (p q : V) (s : ℝ) : V :=
  lineMap p q (max 0 (min 1 ((s - a) / (b - a))))

/-- A held segment is continuous. -/
theorem continuous_heldSegment (a b : ℝ) (p q : V) : Continuous (heldSegment a b p q) :=
  lineMap_continuous.comp (by fun_prop)

/-- The values of a held segment. -/
theorem heldSegment_values {a b : ℝ} (hab : a < b) (p q : V) :
    (∀ s ≤ a, heldSegment a b p q s = p) ∧ (∀ s, b ≤ s → heldSegment a b p q s = q) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, heldSegment a b p q (lineMap a b t) = lineMap p q t := by
  have h0 := sub_pos.2 hab
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun t ht => ?_⟩
  · have : (s - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h0.le
    rw [heldSegment, min_eq_right (this.trans zero_le_one), max_eq_left this, lineMap_apply_zero]
  · have : 1 ≤ (s - a) / (b - a) := by rw [le_div_iff₀ h0]; linarith
    rw [heldSegment, min_eq_left this, max_eq_right zero_le_one, lineMap_apply_one]
  · have : (lineMap a b t - a) / (b - a) = t := by
      rw [lineMap_apply_ring', add_sub_cancel_right, mul_div_assoc, div_self h0.ne', mul_one]
    rw [heldSegment, this, min_eq_right ht.2, max_eq_right ht.1]

end Chain

variable {n : ℕ}

/-- The cycles of a permutation are numbered, and the members of each by their slots, in the order
of the permutation. -/
structure Cycles (σ : Equiv.Perm (Fin n)) {m : ℕ} (comp : Fin n → Fin m) (slot : Fin n → ℕ)
    (period : Fin m → ℕ) : Prop where
  /-- A cycle has members. -/
  period_pos : ∀ i, 0 < period i
  /-- A slot is below the length of the cycle. -/
  slot_lt : ∀ t, slot t < period (comp t)
  /-- Members are known by their slots. -/
  injective : ∀ t t', comp t = comp t' → slot t = slot t' → t = t'
  /-- Every slot has a member. -/
  surjective : ∀ i, ∀ k < period i, ∃ t, comp t = i ∧ slot t = k
  /-- The permutation stays in the cycle. -/
  comp_apply : ∀ t, comp (σ t) = comp t
  /-- The permutation leads to the following slot. -/
  slot_apply : ∀ t, slot (σ t) = (slot t + 1) % period (comp t)

variable {m : ℕ} {σ : Equiv.Perm (Fin n)} {comp : Fin n → Fin m} {slot : Fin n → ℕ}
  {period : Fin m → ℕ}

/-- The member of a slot. -/
def Cycles.turnAt (O : Cycles σ comp slot period) (i : Fin m) (k : ℕ) : Fin n :=
  (O.surjective i (k % period i) (Nat.mod_lt _ (O.period_pos i))).choose

/-- The member of a slot has that slot. -/
theorem Cycles.turnAt_spec (O : Cycles σ comp slot period) (i : Fin m) (k : ℕ) :
    comp (O.turnAt i k) = i ∧ slot (O.turnAt i k) = k % period i :=
  (O.surjective i (k % period i) (Nat.mod_lt _ (O.period_pos i))).choose_spec

/-- The member of the slot of a member is it. -/
theorem Cycles.turnAt_slot (O : Cycles σ comp slot period) (t : Fin n) :
    O.turnAt (comp t) (slot t) = t :=
  O.injective _ _ (O.turnAt_spec _ _).1
    ((O.turnAt_spec _ _).2.trans (Nat.mod_eq_of_lt (O.slot_lt t)))

/-- The following slot. -/
theorem Cycles.turnAt_succ (O : Cycles σ comp slot period) (i : Fin m) (k : ℕ) :
    O.turnAt i (k + 1) = σ (O.turnAt i k) := by
  obtain ⟨h1, h2⟩ := O.turnAt_spec i k
  refine O.injective _ _ ((O.turnAt_spec i (k + 1)).1.trans ((O.comp_apply _).trans h1).symm) ?_
  rw [(O.turnAt_spec i (k + 1)).2, O.slot_apply, h1, h2, Nat.mod_add_mod]

variable {size : Fin n → ℕ} {node : Fin n → ℕ → ℤ × ℤ} {time height : Fin n → ℕ → ℝ}

/-- The point in space over a node. -/
def boxPoint (node : Fin n → ℕ → ℤ × ℤ) (height : Fin n → ℕ → ℝ) (t : Fin n) (j : ℕ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[((node t j).1 : ℝ), (node t j).2, height t j]

/-- The point over a node projects to it. -/
theorem planeProj_boxPoint (t : Fin n) (j : ℕ) :
    planeProj (boxPoint node height t j) = intPoint (node t j) := by
  simp [boxPoint, planeProj, intPoint]

/-- A turn in space. -/
def turnPath (size : Fin n → ℕ) (node : Fin n → ℕ → ℤ × ℤ) (time height : Fin n → ℕ → ℝ)
    (t : Fin n) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  chainPath (fun j => heldSegment (time t j) (time t (j + 1)) (boxPoint node height t j)
    (boxPoint node height t (j + 1))) (time t) (size t)

/-- A turn round the circle is positive. -/
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- **The curves**: the turns of each cycle, one after the other in equal parts of the period. -/
def boxLift (O : Cycles σ comp slot period) (size : Fin n → ℕ) (node : Fin n → ℕ → ℤ × ℤ)
    (time height : Fin n → ℕ → ℝ) (i : Fin m) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  AddCircle.liftIco (2 * Real.pi) 0 (fun θ => chainPath
    (fun k u => turnPath size node time height (O.turnAt i k) (u - k)) (fun k => k) (period i)
    (θ * period i / (2 * Real.pi))) θ

/-- The start of the interval of a segment. -/
def boxLo (comp : Fin n → Fin m) (slot : Fin n → ℕ) (period : Fin m → ℕ)
    (time : Fin n → ℕ → ℝ) (e : Σ i, Fin (size i)) : ℝ :=
  (slot e.1 + time e.1 e.2) * (2 * Real.pi) / period (comp e.1)

/-- The end of the interval of a segment. -/
def boxHi (comp : Fin n → Fin m) (slot : Fin n → ℕ) (period : Fin m → ℕ)
    (time : Fin n → ℕ → ℝ) (e : Σ i, Fin (size i)) : ℝ :=
  (slot e.1 + time e.1 (e.2 + 1)) * (2 * Real.pi) / period (comp e.1)

/-- Times of the nodes from `0` to `1` along each turn, and heights that agree where turns meet. -/
structure IsTimed (σ : Equiv.Perm (Fin n)) (size : Fin n → ℕ)
    (time height : Fin n → ℕ → ℝ) : Prop where
  /-- A turn begins at the time zero. -/
  time_zero : ∀ t, time t 0 = 0
  /-- A turn stops at the time one. -/
  time_size : ∀ t, time t (size t) = 1
  /-- The times grow. -/
  time_lt : ∀ t, ∀ j < size t, time t j < time t (j + 1)
  /-- The heights of turns that meet agree. -/
  height_wrap : ∀ t, height t (size t) = height (σ t) 0

namespace IsTimed

variable (T : IsTimed σ size time height)
include T

/-- The times of two nodes in their order. -/
theorem time_le {t : Fin n} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ size t) : time t i ≤ time t j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (T.time_lt t j (by omega)).le

/-- A time of a turn lies between zero and one. -/
theorem time_mem (t : Fin n) {j : ℕ} (hj : j ≤ size t) : time t j ∈ Icc (0 : ℝ) 1 :=
  ⟨T.time_zero t ▸ T.time_le (Nat.zero_le j) hj, T.time_size t ▸ T.time_le hj le_rfl⟩

/-- A turn on the interval of a segment. -/
theorem turnPath_apply (t : Fin n) {j : ℕ} (hj : j < size t) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    turnPath size node time height t (lineMap (time t j) (time t (j + 1)) s) =
      lineMap (boxPoint node height t j) (boxPoint node height t (j + 1)) s := by
  have hv := fun k (hk : k < size t) => heldSegment_values (T.time_lt t k hk)
    (boxPoint node height t k) (boxPoint node height t (k + 1))
  rw [turnPath, chainPath_eq (k := j) (fun k hk s hs => by
      rw [(hv k hk).1 s hs, (hv k hk).1 _ le_rfl]) (fun k hk s hs => by
      rw [(hv k hk).2.1 s hs, (hv k hk).2.1 _ le_rfl]) (fun k hk => by
      rw [(hv k (by omega)).2.1 _ le_rfl, (hv (k + 1) hk).1 _ le_rfl])
    (fun k hk => (T.time_lt t k hk).le) hj, (hv j hj).2.2 s hs]
  rw [← segment_eq_Icc (T.time_lt t j hj).le, segment_eq_image_lineMap]
  exact mem_image_of_mem _ hs

/-- A turn stands still before the time zero. -/
theorem turnPath_of_le (t : Fin n) {u : ℝ} (hu : u ≤ 0) :
    turnPath size node time height t u = turnPath size node time height t 0 := by
  simp only [turnPath, chainPath]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => congrArg (· - _) ?_)
  have h := (heldSegment_values (T.time_lt t j (Finset.mem_range.1 hj)) (boxPoint node height t j)
    (boxPoint node height t (j + 1))).1
  have h0 := (T.time_mem t (Finset.mem_range.1 hj).le).1
  rw [h u (hu.trans h0), h 0 h0]

/-- A turn stands still after the time one. -/
theorem turnPath_of_ge (t : Fin n) {u : ℝ} (hu : 1 ≤ u) :
    turnPath size node time height t u = turnPath size node time height t 1 := by
  simp only [turnPath, chainPath]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => congrArg (· - _) ?_)
  have h := (heldSegment_values (T.time_lt t j (Finset.mem_range.1 hj)) (boxPoint node height t j)
    (boxPoint node height t (j + 1))).2.1
  have h1 := (T.time_mem t (Nat.succ_le_of_lt (Finset.mem_range.1 hj))).2
  rw [h u (h1.trans hu), h 1 h1]

variable {X : Type*} {over under : X → Σ i, Fin (size i)}
  (O : Cycles σ comp slot period) (h : IsBoxPicture σ size node over under)
include O h

omit O in
/-- Turns that follow one another join. -/
theorem turnPath_join (t : Fin n) :
    turnPath size node time height t 1 = turnPath size node time height (σ t) 0 := by
  have hpos := h.pos t
  have hlast : size t - 1 + 1 = size t := Nat.succ_pred_eq_of_pos hpos
  have h1 := T.turnPath_apply (node := node) t (Nat.sub_lt hpos one_pos)
    (right_mem_Icc.2 zero_le_one)
  have h2 := T.turnPath_apply (node := node) (σ t) (h.pos (σ t)) (left_mem_Icc.2 zero_le_one)
  rw [lineMap_apply_one, lineMap_apply_one, hlast, T.time_size] at h1
  rw [lineMap_apply_zero, lineMap_apply_zero, T.time_zero] at h2
  rw [h1, h2, boxPoint, boxPoint, h.wrap, T.height_wrap]

/-- The chain of a cycle in a slot. -/
theorem chainPath_cycle (i : Fin m) {k : ℕ} (hk : k < period i) {u : ℝ}
    (hu : u ∈ Icc (k : ℝ) (k + 1)) :
    chainPath (fun k u => turnPath size node time height (O.turnAt i k) (u - k)) (fun k => k)
        (period i) u = turnPath size node time height (O.turnAt i k) (u - k) := by
  refine chainPath_eq (fun j _ s hs => ?_) (fun j _ s hs => ?_) (fun j _ => ?_)
    (fun j _ => by simp) hk (by simpa using hu)
  · rw [T.turnPath_of_le _ (sub_nonpos.2 hs), sub_self]
  · push_cast at hs ⊢
    rw [T.turnPath_of_ge _ (by linarith), show (j : ℝ) + 1 - j = 1 by ring]
  · push_cast
    rw [show (j : ℝ) + 1 - j = 1 by ring, sub_self, T.turnPath_join h, O.turnAt_succ]

/-- The value of the chain at the two ends of the period. -/
theorem chainPath_closed (i : Fin m) :
    chainPath (fun k u => turnPath size node time height (O.turnAt i k) (u - k)) (fun k => k)
        (period i) (period i : ℝ) =
      chainPath (fun k u => turnPath size node time height (O.turnAt i k) (u - k)) (fun k => k)
        (period i) 0 := by
  have hp := O.period_pos i
  have hsucc : period i - 1 + 1 = period i := Nat.succ_pred_eq_of_pos hp
  have hlast : ((period i - 1 : ℕ) : ℝ) + 1 = period i := by
    exact_mod_cast hsucc
  rw [T.chainPath_cycle O h i (k := period i - 1) (Nat.sub_lt hp one_pos) ⟨by linarith, hlast.ge⟩,
    T.chainPath_cycle O h i (k := 0) hp (by simp),
    show (period i : ℝ) - ((period i - 1 : ℕ) : ℝ) = 1 by linarith, T.turnPath_join h,
    ← O.turnAt_succ, hsucc,
    show O.turnAt i (period i) = O.turnAt i 0 from O.injective _ _
      ((O.turnAt_spec i _).1.trans (O.turnAt_spec i 0).1.symm)
      (by rw [(O.turnAt_spec i _).2, (O.turnAt_spec i 0).2, Nat.mod_self, Nat.zero_mod]),
    Nat.cast_zero, sub_zero]

/-- The curves are continuous. -/
theorem continuous_boxLift (i : Fin m) :
    Continuous (boxLift O size node time height i) := by
  refine (AddCircle.liftIco_continuous ?_ ?_).comp (AddCircle.continuous_mk' _)
  · rw [zero_add, zero_mul, zero_div, mul_div_assoc, mul_comm,
      div_mul_cancel₀ _ Real.two_pi_pos.ne']
    exact (T.chainPath_closed O h i).symm
  · refine ((continuous_chainPath fun k => ?_).comp (by fun_prop)).continuousOn
    exact ((continuous_chainPath fun _ => continuous_heldSegment _ _ _ _)).comp (by fun_prop)

/-- A curve on one period. -/
theorem boxLift_eq (i : Fin m) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) :
    boxLift O size node time height i θ =
      chainPath (fun k u => turnPath size node time height (O.turnAt i k) (u - k)) (fun k => k)
        (period i) (θ * period i / (2 * Real.pi)) := by
  rcases hθ.2.lt_or_eq with hlt | rfl
  · exact AddCircle.liftIco_coe_apply (by simpa using ⟨hθ.1, hlt⟩)
  · rw [boxLift, AddCircle.coe_period, ← QuotientAddGroup.mk_zero, AddCircle.liftIco_coe_apply
      (by simpa using Real.two_pi_pos), zero_mul, zero_div, mul_div_assoc, mul_comm,
      div_mul_cancel₀ _ Real.two_pi_pos.ne']
    exact (T.chainPath_closed O h i).symm

omit h in
/-- The interval of a segment lies in one period. -/
theorem boxLo_mem (e : Σ i, Fin (size i)) :
    0 ≤ boxLo comp slot period time e ∧
      boxLo comp slot period time e < boxHi comp slot period time e ∧
      boxHi comp slot period time e ≤ 2 * Real.pi := by
  have hp : (0 : ℝ) < period (comp e.1) := by exact_mod_cast O.period_pos _
  have hs : (slot e.1 : ℝ) + 1 ≤ period (comp e.1) := by exact_mod_cast O.slot_lt e.1
  have h0 := T.time_mem e.1 (j := e.2) e.2.isLt.le
  have h1 := T.time_mem e.1 (j := e.2 + 1) e.2.isLt
  refine ⟨?_, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) h0.1) Real.two_pi_pos.le) hp.le
  · unfold boxLo boxHi
    have := T.time_lt e.1 e.2 e.2.isLt
    gcongr
  · rw [boxHi, div_le_iff₀ hp, mul_comm (2 * Real.pi)]
    exact mul_le_mul_of_nonneg_right (by linarith [h1.2]) Real.two_pi_pos.le

/-- **A curve on the interval of a segment.** -/
theorem boxLift_apply (e : Σ i, Fin (size i)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    boxLift O size node time height (comp e.1)
        (lineMap (boxLo comp slot period time e) (boxHi comp slot period time e) s) =
      lineMap (boxPoint node height e.1 e.2) (boxPoint node height e.1 (e.2 + 1)) s := by
  obtain ⟨h0, hlt, h1⟩ := T.boxLo_mem O e
  set u := lineMap (boxLo comp slot period time e) (boxHi comp slot period time e) s with hu
  have hmem : u ∈ Icc (boxLo comp slot period time e) (boxHi comp slot period time e) := by
    rw [← segment_eq_Icc hlt.le, segment_eq_image_lineMap]
    exact mem_image_of_mem _ hs
  have hp : (0 : ℝ) < period (comp e.1) := by exact_mod_cast O.period_pos _
  have hval : u * period (comp e.1) / (2 * Real.pi) =
      slot e.1 + lineMap (time e.1 e.2) (time e.1 (e.2 + 1)) s := by
    rw [hu, boxLo, boxHi, lineMap_apply_ring', lineMap_apply_ring']
    field_simp
    ring
  have hmem' : lineMap (time e.1 e.2) (time e.1 (e.2 + 1)) s ∈ Icc (0 : ℝ) 1 :=
    (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).segment_subset (T.time_mem _ e.2.isLt.le)
      (T.time_mem _ e.2.isLt)
      (by rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ hs)
  rw [T.boxLift_eq O h _ ⟨h0.trans hmem.1, hmem.2.trans h1⟩, hval,
    T.chainPath_cycle O h _ (O.slot_lt e.1) ⟨by linarith [hmem'.1], by linarith [hmem'.2]⟩,
    add_sub_cancel_left, O.turnAt_slot, T.turnPath_apply e.1 e.2.isLt hs]

/-- **The curves lift the diagram**, if at each crossing the over strand is higher in the middle
and at each node the plane velocities are independent or equal. -/
theorem lifts [Fintype X]
    (hover : ∀ c, height (under c).1 (under c).2 + height (under c).1 ((under c).2 + 1) <
      height (over c).1 (over c).2 + height (over c).1 ((over c).2 + 1))
    (hcorner : ∀ e e', e' = after σ size h.pos e →
      det2 (segHead size node e - segTail size node e)
          (segHead size node e' - segTail size node e') ≠ 0 ∨
        (time e'.1 (e'.2 + 1) - time e'.1 e'.2)⁻¹ • (segHead size node e' - segTail size node e') =
          (time e.1 (e.2 + 1) - time e.1 e.2)⁻¹ • (segHead size node e - segTail size node e)) :
    SphereLoops.Lifts h.diagram (boxLift O size node time height)
      (fun a => comp ((Fintype.equivFin _).symm a).1)
      (fun a => boxLo comp slot period time ((Fintype.equivFin _).symm a))
      (fun a => boxHi comp slot period time ((Fintype.equivFin _).symm a)) := by
  have hpt : ∀ (e : Σ i, Fin (size i)),
      boxLift O size node time height (comp e.1) (boxLo comp slot period time e) =
        boxPoint node height e.1 e.2 ∧
      boxLift O size node time height (comp e.1) (boxHi comp slot period time e) =
        boxPoint node height e.1 (e.2 + 1) := fun e => by
    have a := T.boxLift_apply O h e (left_mem_Icc.2 zero_le_one)
    have b := T.boxLift_apply O h e (right_mem_Icc.2 zero_le_one)
    rw [lineMap_apply_zero, lineMap_apply_zero] at a
    rw [lineMap_apply_one, lineMap_apply_one] at b
    exact ⟨a, b⟩
  have hperiod : ∀ t, comp (σ t) = comp t := O.comp_apply
  have hnext : ∀ e, comp (after σ size h.pos e).1 = comp e.1 ∧ ∃ z : ℤ,
      boxLo comp slot period time (after σ size h.pos e) =
        boxHi comp slot period time e + z * (2 * Real.pi) := fun e => by
    by_cases h' : (e.2 : ℕ) + 1 < size e.1
    · have he : after σ size h.pos e = ⟨e.1, ⟨e.2 + 1, h'⟩⟩ := dif_pos h'
      rw [he]
      exact ⟨rfl, 0, by simp [boxLo, boxHi]⟩
    · have he : after σ size h.pos e = ⟨σ e.1, ⟨0, h.pos _⟩⟩ := dif_neg h'
      have hj : (e.2 : ℕ) + 1 = size e.1 := by
        have := e.2.isLt
        omega
      have hp : (0 : ℝ) < period (comp e.1) := by exact_mod_cast O.period_pos _
      rw [he]
      refine ⟨hperiod _, ?_⟩
      simp only [boxLo, boxHi, hj, T.time_zero, T.time_size, hperiod, O.slot_apply]
      rcases (Nat.succ_le_of_lt (O.slot_lt e.1)).lt_or_eq with hlt | heq
      · exact ⟨0, by rw [Nat.mod_eq_of_lt hlt]; push_cast; ring⟩
      · refine ⟨-1, ?_⟩
        rw [show slot e.1 + 1 = period (comp e.1) from heq, Nat.mod_self,
          show ((slot e.1 : ℝ) + 1) = period (comp e.1) by exact_mod_cast heq]
        field_simp
        ring
  refine ⟨T.continuous_boxLift O h, fun i => ?_, fun a => (T.boxLo_mem O _).2.1,
    fun a s hs => ?_, fun a => ?_, fun a => ?_, fun a b hab => ?_, fun i θ => ?_, fun c => ?_,
    fun a b hab => ?_⟩
  · intro θ
    simp only [boxLift, AddCircle.coe_add_period]
  · rw [T.boxLift_apply O h _ hs, (hpt _).1, (hpt _).2]
  · rw [(hpt _).1, planeProj_boxPoint]
    rfl
  · rw [(hpt _).2, planeProj_boxPoint]
    rfl
  · rw [show (Fintype.equivFin _).symm b = after σ size h.pos ((Fintype.equivFin _).symm a) from
      h.node_injective _ _ ((intPoint_injective hab).trans (h.node_after _).symm)]
    exact hnext _
  · obtain ⟨z, hz⟩ : ∃ z : ℤ, θ + z * (2 * Real.pi) ∈ Ico 0 (2 * Real.pi) :=
      ⟨-toIcoDiv Real.two_pi_pos 0 θ, by
        have := toIcoMod_mem_Ico Real.two_pi_pos 0 θ
        rw [toIcoMod, zero_add, zsmul_eq_mul] at this
        push_cast
        simpa [sub_eq_add_neg] using this⟩
    have hp : (0 : ℝ) < period i := by exact_mod_cast O.period_pos i
    set v := (θ + z * (2 * Real.pi)) * period i / (2 * Real.pi) with hv
    have hv0 : 0 ≤ v := div_nonneg (mul_nonneg hz.1 hp.le) Real.two_pi_pos.le
    have hv1 : v < period i := by
      rw [hv, div_lt_iff₀ Real.two_pi_pos, mul_comm (period i : ℝ)]
      exact mul_lt_mul_of_pos_right hz.2 hp
    have hk : ⌊v⌋₊ < period i := (Nat.floor_lt hv0).2 hv1
    set t := O.turnAt i ⌊v⌋₊
    obtain ⟨hti, htk⟩ := O.turnAt_spec i ⌊v⌋₊
    rw [Nat.mod_eq_of_lt hk] at htk
    set r := v - ⌊v⌋₊
    have hr0 : 0 ≤ r := sub_nonneg.2 (Nat.floor_le hv0)
    have hr1 : r < 1 := by linarith [Nat.lt_floor_add_one v]
    obtain ⟨j, hj, hj0, hj1⟩ : ∃ j < size t, time t j ≤ r ∧ r ≤ time t (j + 1) := by
      classical
      have hex : ∃ j, r ≤ time t j := ⟨size t, T.time_size t ▸ hr1.le⟩
      rcases (Nat.zero_le (Nat.find hex)).lt_or_eq with hpos | h0
      · refine ⟨Nat.find hex - 1, ?_, (not_le.1 (Nat.find_min hex (Nat.sub_lt hpos one_pos))).le,
          Nat.sub_add_cancel hpos ▸ Nat.find_spec hex⟩
        have := Nat.find_min' hex (T.time_size t ▸ hr1.le)
        omega
      · have := Nat.find_spec hex
        rw [← h0, T.time_zero] at this
        exact ⟨0, h.pos t, by rw [T.time_zero]; exact hr0,
          this.trans (T.time_mem t (h.pos t)).1⟩
    refine ⟨Fintype.equivFin _ ⟨t, ⟨j, hj⟩⟩, ?_, z, ?_⟩
    · simp only [Equiv.symm_apply_apply]
      exact hti
    · have hsymm : (Fintype.equivFin (Σ i, Fin (size i))).symm (Fintype.equivFin _ ⟨t, ⟨j, hj⟩⟩) =
          ⟨t, ⟨j, hj⟩⟩ := Equiv.symm_apply_apply _ _
      show _ ∈ Icc (boxLo comp slot period time ((Fintype.equivFin _).symm _))
        (boxHi comp slot period time ((Fintype.equivFin _).symm _))
      rw [hsymm]
      show θ + z * (2 * Real.pi) ∈ Icc ((slot t + time t j) * (2 * Real.pi) / period (comp t))
        ((slot t + time t (j + 1)) * (2 * Real.pi) / period (comp t))
      rw [hti, htk]
      have e1 : θ + z * (2 * Real.pi) = v * (2 * Real.pi) / period i := by
        rw [hv]
        field_simp
      rw [e1]
      have hvr : (⌊v⌋₊ : ℝ) + r = v := add_sub_cancel _ _
      exact ⟨(div_le_div_iff_of_pos_right hp).2
          (mul_le_mul_of_nonneg_right (by linarith) Real.two_pi_pos.le),
        (div_le_div_iff_of_pos_right hp).2
          (mul_le_mul_of_nonneg_right (by linarith) Real.two_pi_pos.le)⟩
  · intro s hs s' hs' hmid
    obtain ⟨σ₀, hσ₀, σ₁, hσ₁, -, huniq⟩ := SphereLoops.exists_crossParams (D := h.diagram) c
    set o := over ((Fintype.equivFin X).symm c) with ho
    set u := under ((Fintype.equivFin X).symm c) with hu
    have eo : (Fintype.equivFin _).symm (h.diagram.overEdge c) = o := by
      simp [IsBoxPicture.diagram, ho]
    have eu : (Fintype.equivFin _).symm (h.diagram.underEdge c) = u := by
      simp [IsBoxPicture.diagram, hu]
    have hhalf : lineMap (h.diagram.tail (h.diagram.overEdge c))
        (h.diagram.head (h.diagram.overEdge c)) (1 / 2 : ℝ) = lineMap (h.diagram.tail (h.diagram.underEdge c))
          (h.diagram.head (h.diagram.underEdge c)) (1 / 2 : ℝ) := by
      show lineMap (segTail size node ((Fintype.equivFin _).symm _))
          (segHead size node ((Fintype.equivFin _).symm _)) _ =
        lineMap (segTail size node ((Fintype.equivFin _).symm _))
          (segHead size node ((Fintype.equivFin _).symm _)) _
      rw [eo, eu]
      have hm := h.middle ((Fintype.equivFin X).symm c)
      rw [← ho, ← hu] at hm
      have h1 := congrArg (fun z : ℤ × ℤ => (z.1 : ℝ)) hm
      have h2 := congrArg (fun z : ℤ × ℤ => (z.2 : ℝ)) hm
      simp only [Prod.fst_add, Prod.snd_add, Int.cast_add] at h1 h2
      refine Prod.ext ?_ ?_ <;>
        simp [lineMap_apply_module, segTail, segHead, intPoint] <;> linarith
    obtain ⟨rfl, rfl⟩ := huniq s hs s' hs' hmid
    obtain ⟨rfl, rfl⟩ := huniq (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2)
      ⟨by norm_num, by norm_num⟩ hhalf
    simp only [eo, eu, (hpt o).1, (hpt o).2, (hpt u).1, (hpt u).2]
    have := hover ((Fintype.equivFin X).symm c)
    rw [← ho, ← hu] at this
    simp only [lineMap_apply_module, boxPoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val]
    linarith
  · set e := (Fintype.equivFin _).symm a with he
    set e' := (Fintype.equivFin _).symm b with he'
    have hee : e' = after σ size h.pos e :=
      h.node_injective _ _ ((intPoint_injective hab).trans (h.node_after _).symm)
    have hc : comp e'.1 = comp e.1 := hee ▸ (hnext e).1
    have hp : (0 : ℝ) < period (comp e.1) := by exact_mod_cast O.period_pos _
    have hvel : ∀ e : Σ i, Fin (size i),
        (boxHi comp slot period time e - boxLo comp slot period time e)⁻¹ =
          (period (comp e.1) / (2 * Real.pi)) * (time e.1 (e.2 + 1) - time e.1 e.2)⁻¹ := fun e => by
      have := sub_pos.2 (T.time_lt e.1 e.2 e.2.isLt)
      have : (0 : ℝ) < period (comp e.1) := by exact_mod_cast O.period_pos _
      rw [boxLo, boxHi, ← sub_div, ← sub_mul, add_sub_add_left_eq_sub]
      field_simp
    simp only [SphereLoops.planeVel, IsBoxPicture.diagram, ← he, ← he', hvel, hc, mul_smul]
    rcases hcorner e e' hee with hd | hv
    · refine .inl ?_
      simp only [det2_smul_smul]
      have a1 := (sub_pos.2 (T.time_lt e.1 e.2 e.2.isLt)).ne'
      have a2 := (sub_pos.2 (T.time_lt e'.1 e'.2 e'.2.isLt)).ne'
      have a3 : (period (comp e.1) : ℝ) / (2 * Real.pi) ≠ 0 := (div_pos hp Real.two_pi_pos).ne'
      positivity
    · exact .inr (congrArg (_ • ·) hv)

end IsTimed

end FloerLinks.Sweep

end
