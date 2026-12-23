/-
The gap formulas do not see the heights of the crossing points.
-/
import Canon.Lemmas.GoldmanTuraev.Gap.BasedCobracket
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Linking of ends with heights

An end of a piece of a curve between two crossings is a side of a ray together with a height on
it.  The right side of a ray is run upwards and the left side downwards.  The crossing numbers of
pieces for this finer order give the gap formulas, as the corrections at two crossings of the same
ray cancel.

## Main definitions and results

* `GoldmanTuraev.endSign`: the order of two ends.
* `GoldmanTuraev.endLinking`: twice the crossing number of two pieces with given ends.
* `GoldmanTuraev.sum_endLinking_eq_bracket`, `GoldmanTuraev.sum_endLinking_eq_cobracket`.
-/

noncomputable section

namespace GoldmanTuraev

open Gap

variable {n : ℕ}

/-- The order of two ends along the boundary of the cut plane: by side, and on one side by height,
upwards on a right side and downwards on a left side. -/
def endSign (p q : ℤ × ℝ) : ℤ :=
  if p.1 = q.1 then (if Odd p.1 then 1 else -1) * (SignType.sign (p.2 - q.2) : ℤ)
  else SignType.sign (p.1 - q.1)

/-- Twice the crossing number of a piece from `a` to `b` with one from `c` to `d`. -/
def endLinking (a b c d : ℤ × ℝ) : ℤ :=
  -(endSign c a - endSign d a - endSign c b + endSign d b)

/-- The first end of the gap `P` when the letters cross at the heights `h`. -/
def startEnd (w : List (Letter n)) (h : Fin w.length → ℝ) (P : Fin w.length) : ℤ × ℝ :=
  (gapStart w P, h ⟨(P.val + (w.length - 1)) % w.length, Nat.mod_lt _ P.pos⟩)

/-- The last end of the gap `P`. -/
def lastEnd (w : List (Letter n)) (h : Fin w.length → ℝ) (P : Fin w.length) : ℤ × ℝ :=
  (gapEnd w P, h P)

/-! ### The correction of the order by the heights -/

/-- What the heights add to the order of two sides. -/
def endCorrection (p q : ℤ × ℝ) : ℤ :=
  endSign p q - SignType.sign (p.1 - q.1)

theorem endCorrection_of_ne {p q : ℤ × ℝ} (h : p.1 ≠ q.1) : endCorrection p q = 0 := by
  simp [endCorrection, endSign, h]

theorem endCorrection_of_eq {p q : ℤ × ℝ} (h : p.1 = q.1) :
    endCorrection p q = (if Odd p.1 then 1 else -1) * (SignType.sign (p.2 - q.2) : ℤ) := by
  simp [endCorrection, endSign, h]

theorem endCorrection_swap (p q : ℤ × ℝ) : endCorrection q p = -endCorrection p q := by
  by_cases h : p.1 = q.1
  · rw [endCorrection_of_eq h, endCorrection_of_eq h.symm, h, ← neg_sub p.2 q.2, Left.sign_neg]
    cases SignType.sign (p.2 - q.2) <;> simp
  · rw [endCorrection_of_ne h, endCorrection_of_ne (Ne.symm h), neg_zero]

theorem endLinking_eq (a b c d : ℤ × ℝ) :
    endLinking a b c d = linking a.1 b.1 c.1 d.1 - endCorrection c a + endCorrection d a +
      endCorrection c b - endCorrection d b := by
  simp only [endLinking, linking, endCorrection]
  ring

theorem exit_eq_exit_iff {l m : Letter n} : exit l = exit m ↔ l = m := by
  obtain ⟨i, b⟩ := l
  obtain ⟨j, c⟩ := m
  cases b <;> cases c <;> simp [exit, Fin.ext_iff] <;> omega

theorem entry_eq_entry_iff {l m : Letter n} : entry l = entry m ↔ l = m := by
  obtain ⟨i, b⟩ := l
  obtain ⟨j, c⟩ := m
  cases b <;> cases c <;> simp [entry, Fin.ext_iff] <;> omega

theorem entry_eq_exit_iff {l m : Letter n} : entry l = exit m ↔ l = (m.1, !m.2) := by
  obtain ⟨i, b⟩ := l
  obtain ⟨j, c⟩ := m
  cases b <;> cases c <;> simp [entry, exit, Fin.ext_iff] <;> omega

theorem entry_ne_exit (l : Letter n) : entry l ≠ exit l := by
  obtain ⟨i, b⟩ := l
  cases b <;> simp [entry, exit]

theorem odd_exit_iff (l : Letter n) : Odd (exit l) ↔ ¬Odd (entry l) := by
  obtain ⟨i, b⟩ := l
  cases b <;> simp [entry, exit, Int.odd_iff]

/-- The ends of two crossings on their two sides get opposite corrections. -/
theorem endCorrection_exit_exit (l m : Letter n) (s t : ℝ) :
    endCorrection (exit l, s) (exit m, t) = -endCorrection (entry l, s) (entry m, t) := by
  by_cases h : l = m
  · subst h
    rw [endCorrection_of_eq (p := (exit l, s)) (q := (exit l, t)) rfl,
      endCorrection_of_eq (p := (entry l, s)) (q := (entry l, t)) rfl]
    by_cases ho : Odd (entry l) <;> simp [odd_exit_iff, ho]
  · rw [endCorrection_of_ne (p := (exit l, s)) (exit_eq_exit_iff.not.2 h),
      endCorrection_of_ne (p := (entry l, s)) (entry_eq_entry_iff.not.2 h), neg_zero]

/-- The mixed ends of two crossings get opposite corrections. -/
theorem endCorrection_exit_entry (l m : Letter n) (s t : ℝ) :
    endCorrection (exit l, s) (entry m, t) = -endCorrection (entry l, s) (exit m, t) := by
  by_cases h : l = (m.1, !m.2)
  · have h' : m = (l.1, !l.2) := by subst h; simp
    rw [endCorrection_of_eq (p := (exit l, s)) (entry_eq_exit_iff.2 h').symm,
      endCorrection_of_eq (p := (entry l, s)) (entry_eq_exit_iff.2 h)]
    by_cases ho : Odd (entry l) <;> simp [odd_exit_iff, ho]
  · have h' : m ≠ (l.1, !l.2) := fun h' => h (by subst h'; simp)
    rw [endCorrection_of_ne (p := (exit l, s)) fun e => h' (entry_eq_exit_iff.1 e.symm),
      endCorrection_of_ne (p := (entry l, s)) fun e => h (entry_eq_exit_iff.1 e), neg_zero]

theorem endCorrection_entry_exit_self (l : Letter n) (s t : ℝ) :
    endCorrection (entry l, s) (exit l, t) = 0 :=
  endCorrection_of_ne (entry_ne_exit l)

/-! ### Conjugate splittings -/

theorem wordClass_append_comm (u v : List (Letter n)) :
    wordClass (u ++ v) = wordClass (v ++ u) := by
  rw [wordClass, wordClass, ← FreeGroup.mul_mk, conjClasses_mk_mul_comm, FreeGroup.mul_mk]

theorem wordClass_cancel (x : Letter n) (u : List (Letter n)) :
    wordClass (x :: (x.1, !x.2) :: u) = wordClass u := by
  rw [wordClass, wordClass, mk_cons, mk_cons, ← letter_inv, mul_inv_cancel_left]

theorem wordClass_cons_append_singleton (x : Letter n) (u : List (Letter n)) :
    wordClass (x :: u ++ [(x.1, !x.2)]) = wordClass u := by
  rw [wordClass_append_comm]
  simpa using wordClass_cancel (x.1, !x.2) u

theorem wordClass_rotate (w : List (Letter n)) (i : ℕ) :
    wordClass (w.rotate i) = wordClass w := by
  rw [← List.rotate_mod]
  rcases w.eq_nil_or_concat with rfl | ⟨u, a, rfl⟩
  · simp
  · rw [List.rotate_eq_drop_append_take (Nat.mod_lt _ (by simp)).le, wordClass_append_comm,
      List.take_append_drop]

/-- The gap after the gap `P`. -/
def nextGap {k : ℕ} (P : Fin k) (d : ℕ) : Fin k :=
  ⟨(P.val + d) % k, Nat.mod_lt _ P.pos⟩

theorem nextGap_nextGap {k : ℕ} (P : Fin k) (d e : ℕ) :
    nextGap (nextGap P d) e = nextGap P (d + e) := by
  simp [nextGap, add_assoc]

theorem nextGap_zero {k : ℕ} (P : Fin k) : nextGap P 0 = P := by
  simp [nextGap, Nat.mod_eq_of_lt P.isLt]

theorem nextGap_length {k : ℕ} (P : Fin k) : nextGap P k = P := by
  simp [nextGap, Nat.mod_eq_of_lt P.isLt]

/-- A sum over gaps is a sum over the shifted gaps. -/
theorem sum_nextGap {k : ℕ} {M : Type*} [AddCommMonoid M] (d : ℕ) (g : Fin k → M) :
    ∑ P, g (nextGap P d) = ∑ P, g P := by
  refine Function.Bijective.sum_comp (Finite.injective_iff_bijective.1 fun P Q h => ?_) g
  have hk : 0 < k := P.pos
  have e := congrArg (fun R : Fin k => nextGap R (k - d % k)) h
  have hd : ∀ R : Fin k, nextGap (nextGap R d) (k - d % k) = R := fun R => by
    rw [nextGap_nextGap]
    refine Fin.ext ?_
    simp only [nextGap]
    have := Nat.mod_add_div d k
    have := Nat.mod_lt d hk
    rw [show R.val + (d + (k - d % k)) = R.val + (d / k + 1) * k by
      rw [add_mul, one_mul, mul_comm (d / k) k]; omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt R.isLt]
  simpa only [hd] using e

/-- A sum over gaps is a sum over their distances from a given gap. -/
theorem sum_eq_sum_range_nextGap {k : ℕ} {M : Type*} [AddCommMonoid M] (P : Fin k)
    (g : Fin k → M) : ∑ Q, g Q = ∑ d ∈ Finset.range k, g (nextGap P d) := by
  rw [Finset.sum_range fun d => g (nextGap P d)]
  refine (Function.Bijective.sum_comp
    (Finite.injective_iff_bijective.1 fun a b h => ?_) g).symm
  have h' : (P.val + a.val) % k = (P.val + b.val) % k := congrArg Fin.val h
  have e := Nat.ModEq.add_left_cancel' P.val h'
  rwa [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt, ← Fin.ext_iff] at e

variable (w : List (Letter n)) (h : Fin w.length → ℝ)

theorem startEnd_nextGap_one (P : Fin w.length) :
    startEnd w h (nextGap P 1) = (exit w[P.val], h P) := by
  have hk := P.isLt
  have e : ((nextGap P 1).val + (w.length - 1)) % w.length = P.val := by
    simp only [nextGap]
    rw [Nat.mod_add_mod, show P.val + 1 + (w.length - 1) = P.val + w.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  simp only [startEnd, gapStart, e]

theorem rotate_nextGap_one (P : Fin w.length) :
    w.rotate (nextGap P 1).val = (w.rotate P.val).rotate 1 := by
  rw [List.rotate_rotate]
  exact List.rotate_mod w _

theorem rotate_eq_cons (P : Fin w.length) :
    ∃ R, w.rotate P.val = w[P.val] :: R ∧ w.rotate (nextGap P 1).val = R ++ [w[P.val]] := by
  have hd : w.rotate P.val = w[P.val] :: (w.rotate P.val).tail := by
    rw [List.rotate_eq_drop_append_take P.isLt.le, List.drop_eq_getElem_cons P.isLt]
    rfl
  refine ⟨_, hd, ?_⟩
  rw [rotate_nextGap_one]
  conv_lhs => rw [hd]
  rw [show 1 = 0 + 1 from rfl, List.rotate_cons_succ, List.rotate_zero]

/-- The two words from the gap `P` to the gap `d` later and back. -/
def splitPair (P : Fin w.length) (d : ℕ) :
    ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n)) :=
  (wordClass ((w.rotate P.val).take d), wordClass ((w.rotate P.val).drop d))

variable {w}

theorem exists_rotate_decomposition (i : Fin w.length) {d : ℕ} (hd : d + 1 < w.length) :
    ∃ M N : List (Letter n), M.length = d ∧
      w.rotate i.val = w[i.val] :: (M ++ w[(nextGap i (d + 1)).val] :: N) ∧
      w.rotate (nextGap i 1).val = M ++ w[(nextGap i (d + 1)).val] :: N ++ [w[i.val]] := by
  obtain ⟨R, h1, h2⟩ := rotate_eq_cons w i
  have hlen : R.length + 1 = w.length := by
    rw [← List.length_rotate w i.val, h1, List.length_cons]
  have hy : R[d]'(by omega) = w[(nextGap i (d + 1)).val] := by
    have e : (w.rotate i.val)[d + 1]'(by rw [List.length_rotate]; omega) = R[d]'(by omega) := by
      simp only [h1, List.getElem_cons_succ]
    rw [← e, List.getElem_rotate]
    simp only [nextGap, add_comm]
  have hR : R = R.take d ++ w[(nextGap i (d + 1)).val] :: R.drop (d + 1) := by
    rw [← hy, ← List.drop_eq_getElem_cons, List.take_append_drop]
  refine ⟨R.take d, R.drop (d + 1), by rw [List.length_take]; omega, ?_, ?_⟩
  · rw [← hR, h1]
  · rw [← hR, h2]

/-- Crossings in the same direction split the word into conjugate pairs. -/
theorem splitPair_nextGap_of_eq (i : Fin w.length) {d : ℕ} (hd : d + 1 < w.length)
    (he : w[(nextGap i (d + 1)).val] = w[i.val]) :
    splitPair w (nextGap i 1) (d + 1) = splitPair w i (d + 1) := by
  obtain ⟨M, N, rfl, h1, h2⟩ := exists_rotate_decomposition i hd
  rw [he] at h1 h2
  rw [splitPair, splitPair, h1, h2]
  simp only [List.append_assoc, List.cons_append, List.take_succ_cons, List.drop_succ_cons,
    List.take_left, List.drop_left, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [show M.length + 1 = (M ++ [w[i.val]]).length by simp,
      show M ++ w[i.val] :: (N ++ [w[i.val]]) = (M ++ [w[i.val]]) ++ (N ++ [w[i.val]]) by simp,
      List.take_left, wordClass_append_comm]
    rfl
  · rw [show M.length + 1 = (M ++ [w[i.val]]).length by simp,
      show M ++ w[i.val] :: (N ++ [w[i.val]]) = (M ++ [w[i.val]]) ++ (N ++ [w[i.val]]) by simp,
      List.drop_left, wordClass_append_comm]
    rfl

/-- Crossings in opposite directions split the word into conjugate pairs. -/
theorem splitPair_nextGap_of_inv (i : Fin w.length) {d : ℕ} (hd : d + 1 < w.length)
    (he : w[(nextGap i (d + 1)).val] = ((w[i.val]).1, !(w[i.val]).2)) :
    splitPair w (nextGap i 1) d = splitPair w i (d + 2) := by
  obtain ⟨M, N, rfl, h1, h2⟩ := exists_rotate_decomposition i hd
  rw [he] at h1 h2
  set x := w[i.val]
  have e1 : (x :: (M ++ (x.1, !x.2) :: N)) = (x :: M ++ [(x.1, !x.2)]) ++ N := by simp
  have e2 : M.length + 2 = (x :: M ++ [(x.1, !x.2)]).length := by simp
  rw [splitPair, splitPair, h1, h2, List.append_assoc, List.take_left, List.drop_left, e1, e2,
    List.take_left, List.drop_left, wordClass_cons_append_singleton]
  refine Prod.ext rfl ?_
  simpa using wordClass_cons_append_singleton (x.1, !x.2) N

/-- Two gaps at distance `d + 1` bound the two words cut off after `d + 1` letters. -/
theorem between_nextGap_eq_splitPair (P : Fin w.length) {d : ℕ} (hd : d + 1 < w.length) :
    (wordClass (between w P (nextGap P (d + 1))), wordClass (between w (nextGap P (d + 1)) P)) =
        splitPair w P (d + 1) ∧ P ≠ nextGap P (d + 1) := by
  have hP := P.isLt
  have hl : (w.rotate P.val).length = w.length := List.length_rotate ..
  have e1 : ((nextGap P (d + 1)).val + (w.length - P.val)) % w.length = d + 1 := by
    simp only [nextGap]
    rw [Nat.mod_add_mod, show P.val + (d + 1) + (w.length - P.val) = d + 1 + w.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  have e2 : (P.val + (w.length - (nextGap P (d + 1)).val)) % w.length = w.length - (d + 1) := by
    simp only [nextGap]
    rcases Nat.lt_or_ge (P.val + (d + 1)) w.length with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt, show P.val + (w.length - (P.val + (d + 1))) =
        w.length - (d + 1) by omega, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (a := P.val + (d + 1) - w.length) (by omega),
        show P.val + (w.length - (P.val + (d + 1) - w.length)) =
        w.length - (d + 1) + w.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have e3 : w.rotate (nextGap P (d + 1)).val =
      (w.rotate P.val).drop (d + 1) ++ (w.rotate P.val).take (d + 1) := by
    rw [← List.rotate_eq_drop_append_take (by omega), List.rotate_rotate]
    exact List.rotate_mod w _
  refine ⟨?_, fun e => ?_⟩
  · simp only [splitPair, between, e1, e2, e3]
    rw [show w.length - (d + 1) = ((w.rotate P.val).drop (d + 1)).length by
      rw [List.length_drop, hl], List.take_left]
  · rw [← e, show P.val + (w.length - P.val) = w.length by omega, Nat.mod_self] at e1
    omega

variable (K : Type*) [Field K]

/-- The crossing numbers with heights give the gap formula of the bracket. -/
theorem sum_endLinking_eq_bracket (w v : List (Letter n)) (hw : Fin w.length → ℝ)
    (hv : Fin v.length → ℝ) :
    (∑ P : Fin w.length, ∑ Q : Fin v.length,
      Finsupp.single (wordClass (w.rotate P.val ++ v.rotate Q.val))
        ((endLinking (startEnd w hw P) (lastEnd w hw P) (startEnd v hv Q) (lastEnd v hv Q) : K) /
          2)) = bracket K w v := by
  classical
  set c : Fin w.length → Fin v.length → ℤ × ℝ → ℤ × ℝ →
      ConjClasses (FreeGroup (Fin n)) →₀ K := fun P Q p q =>
    Finsupp.single (wordClass (w.rotate P.val ++ v.rotate Q.val)) ((endCorrection q p : K) / 2)
    with hc
  have hzero : ∀ i j, c (nextGap i 1) (nextGap j 1) (exit w[i.val], hw i) (exit v[j.val], hv j) +
      c i j (lastEnd w hw i) (lastEnd v hv j) = 0 := fun i j => by
    simp only [hc, lastEnd, gapEnd]
    by_cases he : v[j.val] = w[i.val]
    · obtain ⟨R, h1, h2⟩ := rotate_eq_cons w i
      obtain ⟨R', h1', h2'⟩ := rotate_eq_cons v j
      have e : wordClass (w.rotate (nextGap i 1).val ++ v.rotate (nextGap j 1).val) =
          wordClass (w.rotate i.val ++ v.rotate j.val) := by
        rw [h1, h2, h1', h2', he, show R ++ [w[i.val]] ++ (R' ++ [w[i.val]]) =
          (R ++ w[i.val] :: R') ++ [w[i.val]] by simp, wordClass_append_comm]
        simp
      rw [e, endCorrection_exit_exit, ← Finsupp.single_add]
      simp [neg_div]
    · rw [endCorrection_of_ne (exit_eq_exit_iff.not.2 he),
        endCorrection_of_ne (entry_eq_entry_iff.not.2 he)]
      simp
  have hzero' : ∀ i j, c (nextGap i 1) j (exit w[i.val], hw i) (lastEnd v hv j) +
      c i (nextGap j 1) (lastEnd w hw i) (exit v[j.val], hv j) = 0 := fun i j => by
    simp only [hc, lastEnd, gapEnd]
    by_cases he : v[j.val] = ((w[i.val]).1, !(w[i.val]).2)
    · obtain ⟨R, h1, h2⟩ := rotate_eq_cons w i
      obtain ⟨R', h1', h2'⟩ := rotate_eq_cons v j
      have e : wordClass (w.rotate (nextGap i 1).val ++ v.rotate j.val) =
          wordClass (w.rotate i.val ++ v.rotate (nextGap j 1).val) := by
        rw [h1, h2, h1', h2', he, show w[i.val] :: R ++ (R' ++ [((w[i.val]).1, !(w[i.val]).2)]) =
          w[i.val] :: (R ++ R') ++ [((w[i.val]).1, !(w[i.val]).2)] by simp,
          wordClass_cons_append_singleton, wordClass_append_comm R R',
          show R ++ [w[i.val]] ++ (((w[i.val]).1, !(w[i.val]).2) :: R') =
            R ++ (w[i.val] :: ((w[i.val]).1, !(w[i.val]).2) :: R') by simp,
          wordClass_append_comm, List.cons_append, List.cons_append, wordClass_cancel]
      rw [e, endCorrection_exit_entry, ← Finsupp.single_add]
      simp [neg_div]
    · rw [endCorrection_of_ne (p := (entry v[j.val], hv j)) fun e => he (entry_eq_exit_iff.1 e),
        endCorrection_of_ne (p := (exit v[j.val], hv j)) fun e => he ?_]
      · simp
      · have := entry_eq_exit_iff.1 e.symm
        rw [this]
        simp
  have key : ∀ P Q,
      Finsupp.single (wordClass (w.rotate P.val ++ v.rotate Q.val))
        ((endLinking (startEnd w hw P) (lastEnd w hw P) (startEnd v hv Q) (lastEnd v hv Q) : K) /
          2) =
      Finsupp.single (wordClass (w.rotate P.val ++ v.rotate Q.val))
        ((linking (gapStart w P) (gapEnd w P) (gapStart v Q) (gapEnd v Q) : K) / 2) -
      (c P Q (startEnd w hw P) (startEnd v hv Q) + c P Q (lastEnd w hw P) (lastEnd v hv Q)) +
      (c P Q (startEnd w hw P) (lastEnd v hv Q) + c P Q (lastEnd w hw P) (startEnd v hv Q)) :=
    fun P Q => by
      simp only [hc, ← Finsupp.single_add, ← Finsupp.single_sub, endLinking_eq]
      congr 1
      simp only [startEnd, lastEnd]
      push_cast
      ring
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← sum_nextGap 1 fun P => ∑ Q, c P Q (startEnd w hw P) (startEnd v hv Q),
    ← sum_nextGap 1 fun P => ∑ Q, c P Q (startEnd w hw P) (lastEnd v hv Q)]
  have s1 : ∀ P, ∑ Q, c (nextGap P 1) Q (startEnd w hw (nextGap P 1)) (startEnd v hv Q) =
      ∑ Q, c (nextGap P 1) (nextGap Q 1) (exit w[P.val], hw P) (exit v[Q.val], hv Q) := fun P => by
    rw [← sum_nextGap 1]
    simp only [startEnd_nextGap_one]
  have s2 : ∀ P, ∑ Q, c P Q (lastEnd w hw P) (startEnd v hv Q) =
      ∑ Q, c P (nextGap Q 1) (lastEnd w hw P) (exit v[Q.val], hv Q) := fun P => by
    rw [← sum_nextGap 1]
    simp only [startEnd_nextGap_one]
  simp only [s1, s2]
  simp only [startEnd_nextGap_one]
  simp only [← Finset.sum_add_distrib, hzero, hzero', Finset.sum_const_zero, sub_zero, add_zero]
  rfl

/-- The crossing numbers with heights give the gap formula of the framed cobracket. -/
theorem sum_endLinking_eq_cobracket (w : List (Letter n)) (h : Fin w.length → ℝ) :
    (∑ P : Fin w.length, ∑ Q : Fin w.length, if P = Q then 0 else
      Finsupp.single (wordClass (between w P Q), wordClass (between w Q P))
        ((endLinking (startEnd w h P) (lastEnd w h P) (startEnd w h Q) (lastEnd w h Q) : K) / 2)) +
    (((∑ P : Fin w.length, endSign (lastEnd w h P) (startEnd w h P)) - exponentSum w : ℤ) / 2
        : K) • (Finsupp.single (ConjClasses.mk (1 : FreeGroup (Fin n)), wordClass w) (1 : K) -
          Finsupp.single (wordClass w, ConjClasses.mk (1 : FreeGroup (Fin n))) 1) =
      cobracket K w := by
  classical
  rcases Nat.eq_zero_or_pos w.length with hk | hk
  · have : IsEmpty (Fin w.length) := hk ▸ inferInstanceAs (IsEmpty (Fin 0))
    simp [cobracket]
  set m := w.length - 1 with hm
  set c : Fin w.length → ℕ → ℤ × ℝ → ℤ × ℝ →
      ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n)) →₀ K :=
    fun P d p q => Finsupp.single (splitPair w P d) ((endCorrection q p : K) / 2) with hc
  set S := startEnd w h with hS
  set L := lastEnd w h with hL
  -- the pairs of gaps, by distance
  have hrow : ∀ (g : Fin w.length → Fin w.length → K) (P : Fin w.length),
      (∑ Q, if P = Q then 0 else
        Finsupp.single (wordClass (between w P Q), wordClass (between w Q P)) (g P Q)) =
      ∑ d ∈ Finset.range m, Finsupp.single (splitPair w P (d + 1)) (g P (nextGap P (d + 1))) :=
    fun g P => by
    rw [sum_eq_sum_range_nextGap P,
      congrArg Finset.range (show w.length = m + 1 by omega), Finset.sum_range_succ',
      nextGap_zero, if_pos rfl, add_zero]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨e, hne⟩ := between_nextGap_eq_splitPair P (d := d) (by rw [Finset.mem_range] at hd; omega)
    rw [if_neg hne, e]
  have hz1 : ∀ i, ∀ d < m,
      c (nextGap i 1) (d + 1) (S (nextGap i 1)) (S (nextGap (nextGap i 1) (d + 1))) +
        c i (d + 1) (L i) (L (nextGap i (d + 1))) = 0 := fun i d hd => by
    rw [nextGap_nextGap, add_comm 1, ← nextGap_nextGap, hS, startEnd_nextGap_one,
      startEnd_nextGap_one]
    simp only [hc, hL, lastEnd, gapEnd]
    by_cases he : w[(nextGap i (d + 1)).val] = w[i.val]
    · rw [splitPair_nextGap_of_eq i (by omega) he, endCorrection_exit_exit, ← Finsupp.single_add]
      simp [neg_div]
    · rw [endCorrection_of_ne (exit_eq_exit_iff.not.2 he),
        endCorrection_of_ne (entry_eq_entry_iff.not.2 he)]
      simp
  have hz2 : ∀ i, ∀ d < m,
      c (nextGap i 1) d (S (nextGap i 1)) (L (nextGap i (d + 1))) +
        c i (d + 2) (L i) (S (nextGap i (d + 2))) = 0 := fun i d hd => by
    rw [show d + 2 = d + 1 + 1 from rfl, ← nextGap_nextGap i (d + 1) 1, hS, startEnd_nextGap_one,
      startEnd_nextGap_one]
    simp only [hc, hL, lastEnd, gapEnd]
    by_cases he : w[(nextGap i (d + 1)).val] = ((w[i.val]).1, !(w[i.val]).2)
    · rw [splitPair_nextGap_of_inv i (by omega) he, endCorrection_exit_entry,
        ← Finsupp.single_add]
      simp [neg_div]
    · rw [endCorrection_of_ne (p := (entry w[(nextGap i (d + 1)).val], _))
          fun e => he (entry_eq_exit_iff.1 e),
        endCorrection_of_ne (p := (exit w[(nextGap i (d + 1)).val], _)) fun e => he ?_]
      · simp
      · have := entry_eq_exit_iff.1 e.symm
        rw [this]
        simp
  have hlink : ∀ P d, Finsupp.single (splitPair w P d)
      ((endLinking (S P) (L P) (S (nextGap P d)) (L (nextGap P d)) : K) / 2) =
      Finsupp.single (splitPair w P d) ((linking (gapStart w P) (gapEnd w P)
          (gapStart w (nextGap P d)) (gapEnd w (nextGap P d)) : K) / 2) -
      (c P d (S P) (S (nextGap P d)) + c P d (L P) (L (nextGap P d))) +
      (c P d (S P) (L (nextGap P d)) + c P d (L P) (S (nextGap P d))) := fun P d => by
    simp only [hc, ← Finsupp.single_add, ← Finsupp.single_sub, endLinking_eq]
    congr 1
    simp only [hS, hL, startEnd, lastEnd]
    push_cast
    ring
  -- the first family of corrections
  have h1 : ∑ d ∈ Finset.range m, ∑ P,
      (c P (d + 1) (S P) (S (nextGap P (d + 1))) + c P (d + 1) (L P) (L (nextGap P (d + 1)))) =
        0 := by
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Finset.sum_add_distrib,
      ← sum_nextGap 1 fun P => c P (d + 1) (S P) (S (nextGap P (d + 1))), ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => hz1 i d (Finset.mem_range.1 hd)
  -- the second family, with the crossings inside the gaps
  have h2 : (∑ d ∈ Finset.range m, ∑ P,
      (c P (d + 1) (S P) (L (nextGap P (d + 1))) + c P (d + 1) (L P) (S (nextGap P (d + 1))))) +
      (∑ P, (c P 0 (S P) (L P) + c P w.length (L P) (S P))) = 0 := by
    have hS1 : ∑ d ∈ Finset.range (m + 1), ∑ P, c P d (S P) (L (nextGap P d)) =
        ∑ d ∈ Finset.range m, ∑ P, c (nextGap P 1) d (S (nextGap P 1)) (L (nextGap P (d + 1))) := by
      have e : ∀ d, ∑ P, c P d (S P) (L (nextGap P d)) =
          ∑ P, c (nextGap P 1) d (S (nextGap P 1)) (L (nextGap P (d + 1))) := fun d => by
        rw [← sum_nextGap 1]
        simp only [nextGap_nextGap, add_comm 1]
      rw [Finset.sum_congr rfl fun d _ => e d, Finset.sum_range_succ,
        show m + 1 = w.length by omega]
      refine add_eq_left.2 (Finset.sum_eq_zero fun P _ => ?_)
      rw [nextGap_length, hS, startEnd_nextGap_one]
      simp [hc, hL, lastEnd, gapEnd, endCorrection_entry_exit_self]
    have hS2 : ∑ d ∈ Finset.range (m + 1), ∑ P, c P (d + 1) (L P) (S (nextGap P (d + 1))) =
        ∑ d ∈ Finset.range m, ∑ P, c P (d + 2) (L P) (S (nextGap P (d + 2))) := by
      rw [Finset.sum_range_succ']
      refine add_eq_left.2 (Finset.sum_eq_zero fun P _ => ?_)
      rw [hS, zero_add, startEnd_nextGap_one]
      simp only [hc, hL, lastEnd, gapEnd]
      rw [endCorrection_exit_entry, endCorrection_entry_exit_self]
      simp
    calc _ = (∑ d ∈ Finset.range (m + 1), ∑ P, c P d (S P) (L (nextGap P d))) +
          ∑ d ∈ Finset.range (m + 1), ∑ P, c P (d + 1) (L P) (S (nextGap P (d + 1))) := by
          rw [Finset.sum_range_succ' _ m,
            Finset.sum_range_succ (fun d => ∑ P, c P (d + 1) (L P) (S (nextGap P (d + 1)))),
            show m + 1 = w.length by omega]
          simp only [Finset.sum_add_distrib, nextGap_zero, nextGap_length]
          abel
      _ = _ := by
          rw [hS1, hS2, ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun d hd => ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_eq_zero fun i _ => hz2 i d (Finset.mem_range.1 hd)
  have hdiag : ∀ P, (((endCorrection (L P) (S P) : ℤ) : K) / 2) •
      (Finsupp.single (ConjClasses.mk (1 : FreeGroup (Fin n)), wordClass w) (1 : K) -
        Finsupp.single (wordClass w, ConjClasses.mk (1 : FreeGroup (Fin n))) 1) =
      c P 0 (S P) (L P) + c P w.length (L P) (S P) := fun P => by
    have hl : (w.rotate P.val).length = w.length := List.length_rotate ..
    simp only [hc, splitPair, List.take_zero, List.drop_zero, wordClass_rotate,
      List.take_of_length_le hl.le, List.drop_of_length_le hl.le,
      endCorrection_swap (L P) (S P)]
    rw [smul_sub, Finsupp.smul_single_one, Finsupp.smul_single_one, Int.cast_neg, neg_div,
      Finsupp.single_neg, sub_eq_add_neg]
    rfl
  have hsgn : (∑ P, endSign (L P) (S P)) =
      (∑ P, (SignType.sign (gapEnd w P - gapStart w P) : ℤ)) +
        ∑ P, endCorrection (L P) (S P) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp [endCorrection, hS, hL, startEnd, lastEnd]
  rw [cobracket]
  simp only [hrow (fun P Q =>
    ((endLinking (S P) (L P) (S Q) (L Q) : ℤ) : K) / 2),
    hrow (fun P Q => ((linking (gapStart w P) (gapEnd w P) (gapStart w Q) (gapEnd w Q) : ℤ) : K) /
      2), hlink, hsgn]
  rw [add_sub_right_comm, Int.cast_add, add_div, add_smul, Int.cast_sum, Finset.sum_div,
    Finset.sum_smul, Finset.sum_congr rfl fun P _ => hdiag P]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1 h2 ⊢
  rw [Finset.sum_comm (f := fun d P => c P (d + 1) (S P) (S (nextGap P (d + 1)))),
    Finset.sum_comm (f := fun d P => c P (d + 1) (L P) (L (nextGap P (d + 1))))] at h1
  rw [Finset.sum_comm (f := fun d P => c P (d + 1) (S P) (L (nextGap P (d + 1)))),
    Finset.sum_comm (f := fun d P => c P (d + 1) (L P) (S (nextGap P (d + 1))))] at h2
  rw [h1, sub_zero]
  have h2' := eq_neg_of_add_eq_zero_left h2
  rw [h2']
  abel

end GoldmanTuraev

end
