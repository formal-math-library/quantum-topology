/-
State sums only see the regions of their row.
-/
import Canon.Lemmas.FurtherTheory.SpinModel.Presentation

/-!
# State sums only see the regions of their row

The state sum of a tangle does not touch the spins of regions beyond the row of its end points, and
when the region on the far right is shaded, it keeps the spin of this region.

## Main definitions

* `FurtherTheory.SpinModel.IsLocal`: an operator on the first regions.

## Main results

* `FurtherTheory.SpinModel.isLocal_wordOp`: state sums are local.
-/

open PlanarAlgebraB

noncomputable section

namespace FurtherTheory.SpinModel

variable {K : Type*} [CommRing K] {I : Type*}

/-- The operator takes functions of the first `m'` entries to functions of the first `m` entries,
and carries the later entries along. -/
def IsLocal (m m' : ℕ) (T : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K) : Prop :=
  ∀ (f : (ℕ → I) → K) (r ρ : ℕ → I), T (fun u => f (glue m' u ρ)) r = T f (glue m r ρ)

/-- The operator keeps the last of the first entries: the entry `m'` of the argument of the function
is the entry `m` of the sequence. -/
def KeepsLast (m m' : ℕ) (T : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K) : Prop :=
  ∀ (x : I → K) (f : (ℕ → I) → K) (r : ℕ → I), T (fun u => x (u m') * f u) r = x (r m) * T f r

theorem IsLocal.comp {m m' m'' : ℕ} {T T' : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K}
    (h : IsLocal m m' T) (h' : IsLocal m' m'' T') : IsLocal m m'' (T ∘ₗ T') := fun f r ρ =>
  (congrArg (T · r) (funext fun r' => h' f r' ρ)).trans (h (T' f) r ρ)

theorem KeepsLast.comp {m m' m'' : ℕ} {T T' : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K}
    (h : KeepsLast m m' T) (h' : KeepsLast m' m'' T') : KeepsLast m m'' (T ∘ₗ T') := fun x f r =>
  (congrArg (T · r) (funext (h' x f))).trans (h x (T' f) r)

theorem isLocal_endOp (t : K) {j m : ℕ} (h : j ≤ m) : IsLocal (m + 1) m (endOp (I := I) t j) :=
  fun f r ρ => congrArg (t * f ·) <| funext fun n => by
    simp only [glue, drop]
    split_ifs <;> first | rfl | omega | exact congrArg ρ (by omega)

theorem isLocal_cutOp (t : K) {j m : ℕ} (h : j < m) : IsLocal m (m + 1) (cutOp (I := I) t j) :=
  fun f r ρ => congrArg (t * f ·) <| funext fun n => by
    simp only [glue, double]
    split_ifs <;> first | rfl | omega | exact congrArg ρ (by omega)

theorem isLocal_boxOp (x : I → K) {j m : ℕ} (h : j < m) : IsLocal m m (boxOp x j) :=
  fun f r ρ => by
    rw [boxOp_apply, boxOp_apply, show glue m r ρ j = r j from if_pos h]

theorem isLocal_startOp [Fintype I] (t : K) {j m : ℕ} (h : j ≤ m) :
    IsLocal m (m + 1) (startOp (I := I) t j) := fun f r ρ => by
  rw [startOp_apply, startOp_apply]
  refine congrArg (t * ·) (Finset.sum_congr rfl fun c _ => congrArg f (funext fun n => ?_))
  simp only [glue, put]
  split_ifs <;> first | rfl | omega | exact congrArg ρ (by omega)

theorem isLocal_joinOp [DecidableEq I] (t : K) {j m : ℕ} (h : j < m) :
    IsLocal (m + 1) m (joinOp (I := I) t j) := fun f r ρ => by
  have h₁ : glue (m + 1) r ρ j = r j := if_pos (by omega)
  have h₂ : glue (m + 1) r ρ (j + 1) = r (j + 1) := if_pos (by omega)
  have h₃ : glue m (drop j r) ρ = drop j (glue (m + 1) r ρ) := funext fun n => by
    simp only [glue, drop]
    split_ifs <;> first | rfl | omega | exact congrArg ρ (by omega)
  rw [joinOp_apply, joinOp_apply, h₁, h₂, h₃]

theorem keepsLast_endOp (t : K) {j m : ℕ} (h : j ≤ m) :
    KeepsLast (m + 1) m (endOp (I := I) t j) := fun x f r => by
  rw [endOp_apply, endOp_apply, show drop j r m = r (m + 1) from if_neg (by omega), mul_left_comm]

theorem keepsLast_cutOp (t : K) {j m : ℕ} (h : j ≤ m) :
    KeepsLast m (m + 1) (cutOp (I := I) t j) := fun x f r => by
  rw [cutOp_apply, cutOp_apply, show double j r (m + 1) = r m from if_neg (by omega), mul_left_comm]

theorem keepsLast_boxOp (x : I → K) (j m : ℕ) : KeepsLast m m (boxOp x j) := fun y f r => by
  rw [boxOp_apply, boxOp_apply, mul_left_comm]

theorem keepsLast_startOp [Fintype I] (t : K) {j m : ℕ} (h : j ≤ m) :
    KeepsLast m (m + 1) (startOp (I := I) t j) := fun x f r => by
  have h' : ∀ c, put j c r (m + 1) = r m := fun c =>
    (if_neg (by omega)).trans (if_neg (by omega))
  simp only [startOp_apply, h', Finset.mul_sum, mul_left_comm t]

theorem keepsLast_joinOp [DecidableEq I] (t : K) {j m : ℕ} (h : j ≤ m) :
    KeepsLast (m + 1) m (joinOp (I := I) t j) := fun x f r => by
  rw [joinOp_apply, joinOp_apply, show drop j r m = r (m + 1) from if_neg (by omega)]
  ring

theorem before_mono (s : Bool) {p q : ℕ} (h : p ≤ q) : before s p ≤ before s q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [before_add]
  exact Nat.le_add_right _ _

theorem before_lt (s : Bool) {p q : ℕ} (hp : shade s p = true) (h : p < q) :
    before s p < before s q := by
  refine lt_of_lt_of_le ?_ (before_mono s h)
  change before s p < before s (p + 1)
  rw [before_add, hp]
  exact Nat.lt_succ_self _

variable [Fintype I] [DecidableEq I]

/-- A slice below a row of `c` end points is local. -/
theorem isLocal_sliceOp (t t' : K) (s : Bool) {c : ℕ} {g : Slice (Label K I)} (hg : g.Fits s c) :
    IsLocal (before s (c + 1)) (before s (c - g.top + g.bot + 1)) (sliceOp t t' s g) := by
  obtain ⟨i, (_ | _) | ⟨k, x, hk⟩⟩ := g
  · obtain ⟨c, rfl⟩ : ∃ d, c = d + 2 := ⟨c - 2, by have : i + 2 ≤ c := hg; omega⟩
    have hi : i ≤ c := by
      have : i + 2 ≤ c + 2 := hg
      omega
    change IsLocal (before s (c + 1 + 2)) (before s (c + 1)) (if shade s i then _ else _)
    rw [before_add_two]
    split_ifs with h
    · exact isLocal_joinOp _ (before_lt s h (by omega))
    · exact isLocal_endOp _ (before_mono s (by omega))
  · have hi : i ≤ c := hg
    change IsLocal (before s (c + 1)) (before s (c + 1 + 2)) (if shade s i then _ else _)
    rw [before_add_two]
    split_ifs with h
    · exact isLocal_cutOp _ (before_lt s h (by omega))
    · exact isLocal_startOp _ (before_mono s (by omega))
  · obtain rfl : k = 1 := hk
    have hi : i + 1 ≤ c := hg.1
    have h : shade s (i + 1) = true := congrArg (!·) hg.2
    change IsLocal _ (before s (c - 1 + 1 + 1)) (boxOp x (before s (i + 1)))
    rw [Nat.sub_add_cancel (by omega)]
    exact isLocal_boxOp _ (before_lt s h (by omega))

/-- A slice below a row keeps the spin of the region on the far right. -/
theorem keepsLast_sliceOp (t t' : K) (s : Bool) {c : ℕ} {g : Slice (Label K I)} (hg : g.Fits s c) :
    KeepsLast (before s c) (before s (c - g.top + g.bot)) (sliceOp t t' s g) := by
  obtain ⟨i, (_ | _) | ⟨k, x, hk⟩⟩ := g
  · obtain ⟨c, rfl⟩ : ∃ d, c = d + 2 := ⟨c - 2, by have : i + 2 ≤ c := hg; omega⟩
    have hi : i ≤ c := by
      have : i + 2 ≤ c + 2 := hg
      omega
    change KeepsLast (before s (c + 2)) (before s c) (if shade s i then _ else _)
    rw [before_add_two]
    split_ifs with h
    · exact keepsLast_joinOp _ (before_mono s hi)
    · exact keepsLast_endOp _ (before_mono s hi)
  · have hi : i ≤ c := hg
    change KeepsLast (before s c) (before s (c + 2)) (if shade s i then _ else _)
    rw [before_add_two]
    split_ifs with h
    · exact keepsLast_cutOp _ (before_mono s hi)
    · exact keepsLast_startOp _ (before_mono s hi)
  · obtain rfl : k = 1 := hk
    have hi : i + 1 ≤ c := hg.1
    change KeepsLast _ (before s (c - 1 + 1)) (boxOp x (before s (i + 1)))
    rw [Nat.sub_add_cancel (by omega)]
    exact keepsLast_boxOp _ _ _

/-- **State sums are local.** -/
theorem isLocal_wordOp (t t' : K) (s : Bool) {a b : ℕ} {w : List (Slice (Label K I))}
    (hw : Valid s a w b) : IsLocal (before s (a + 1)) (before s (b + 1)) (wordOp t t' s w) := by
  induction w generalizing a with
  | nil =>
    obtain rfl : a = b := hw
    exact fun _ _ _ => rfl
  | cons g w ih => exact (isLocal_sliceOp t t' s hw.1).comp (ih hw.2)

/-- **State sums keep the spin of the region on the far right.** -/
theorem keepsLast_wordOp (t t' : K) (s : Bool) {a b : ℕ} {w : List (Slice (Label K I))}
    (hw : Valid s a w b) : KeepsLast (before s a) (before s b) (wordOp t t' s w) := by
  induction w generalizing a with
  | nil =>
    obtain rfl : a = b := hw
    exact fun _ _ _ => rfl
  | cons g w ih => exact (keepsLast_sliceOp t t' s hw.1).comp (ih hw.2)

end FurtherTheory.SpinModel

end
