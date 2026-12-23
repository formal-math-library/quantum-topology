/-
Exchanges of like parallels disappear modulo cups.
-/
import Mathlib.Algebra.Module.LinearMap.Basic

/-!
# Braids modulo cups

Alternately directed parallels carry cups, caps, dots and the exchange of the two like parallels
next to one parallel.  Suppose that these satisfy the isotopies and the neck relation between
neighbours.  A map from all numbers of parallels that kills the cups and absorbs dotted cups is
then unchanged by the exchanges.

The neck between neighbours, conjugated by an exchange, is the neck between parallels with two in
between.  It shows that a dotted arc over two parallels is absorbed and that the arc is killed
after a dot inside it, hence always; the same neck beside a further pair exchanges two parallels.

## Main results

* `FoamCat.KirbyColour.Strands.cupKiller_exchange`.
-/

namespace FoamCat.KirbyColour

/-- Cups, caps, dots and exchanges of like parallels on spaces indexed by a number of alternately
directed parallels, with their isotopies and the neck relation. -/
structure Strands (R : Type*) [CommRing R] (V : ℕ → Type*) [∀ N, AddCommGroup (V N)]
    [∀ N, Module R (V N)] where
  /-- The cup with `j` parallels on its left. -/
  cup : ∀ N : ℕ, ℕ → V N →ₗ[R] V (N + 2)
  /-- The cap with `j` parallels on its left. -/
  cap : ∀ N : ℕ, ℕ → V (N + 2) →ₗ[R] V N
  /-- The dot on a parallel. -/
  dot : ∀ N : ℕ, ℕ → V N →ₗ[R] V N
  /-- The exchange of the parallels `a` and `a + 2`. -/
  exchange : ∀ N : ℕ, ℕ → V N →ₗ[R] V N
  neck : ∀ {N j : ℕ}, j ≤ N → ∀ v, dot (N + 2) j v + dot (N + 2) (j + 1) v =
    dot (N + 2) j (cup N j (cap N j v)) + cup N j (cap N j (dot (N + 2) j v))
  dot_cup : ∀ {N j : ℕ}, j ≤ N → ∀ v, dot (N + 2) (j + 1) (cup N j v) = dot (N + 2) j (cup N j v)
  dot_cup_left : ∀ {N i j : ℕ}, j ≤ N → i < j → ∀ v,
    dot (N + 2) i (cup N j v) = cup N j (dot N i v)
  dot_cup_right : ∀ {N i j : ℕ}, j ≤ i → i < N → ∀ v,
    dot (N + 2) (i + 2) (cup N j v) = cup N j (dot N i v)
  cap_cup_left : ∀ {N j : ℕ}, j < N → ∀ v, cap N (j + 1) (cup N j v) = v
  cap_cup_right : ∀ {N j : ℕ}, j < N → ∀ v, cap N j (cup N (j + 1) v) = v
  cap_dot_left : ∀ {N i j : ℕ}, j ≤ N → i < j → ∀ v,
    cap N j (dot (N + 2) i v) = dot N i (cap N j v)
  exchange_exchange : ∀ {N a : ℕ}, a + 2 < N → ∀ v, exchange N a (exchange N a v) = v
  dot_exchange : ∀ {N a : ℕ}, a + 2 < N → ∀ v,
    dot N a (exchange N a v) = exchange N a (dot N (a + 2) v)
  dot_exchange_other : ∀ {N a i : ℕ}, a + 2 < N → i < N → i ≠ a → i ≠ a + 2 → ∀ v,
    dot N i (exchange N a v) = exchange N a (dot N i v)
  exchange_cup_far : ∀ {N a : ℕ}, a + 2 < N → ∀ v,
    exchange (N + 2) a (cup N (a + 3) v) = cup N (a + 3) (exchange N a v)
  exchange_cup_left : ∀ {N a : ℕ}, a < N → ∀ v, exchange (N + 2) a (cup N a v) = cup N (a + 1) v
  exchange_cup_right : ∀ {N a : ℕ}, a + 2 ≤ N → ∀ v,
    exchange (N + 2) (a + 1) (cup N (a + 2) v) = cup N (a + 1) v
  exchange_cup_arc : ∀ {N a : ℕ}, a + 2 ≤ N → ∀ v,
    exchange (N + 2) a (cup N (a + 2) v) = exchange (N + 2) (a + 1) (cup N a v)
  exchange_cup_nested : ∀ {N a : ℕ}, a ≤ N → ∀ v,
    exchange (N + 2 + 2) (a + 1) (cup (N + 2) a (cup N a v)) = cup (N + 2) (a + 1) (cup N a v)
  exchange_cup_cup : ∀ {N a : ℕ}, a + 2 ≤ N → ∀ v,
    exchange (N + 2 + 2) (a + 1) (cup (N + 2) a (exchange (N + 2) (a + 1) (cup N a v))) =
      exchange (N + 2 + 2) (a + 3) (cup (N + 2) (a + 2) (exchange (N + 2) (a + 1) (cup N a v)))

namespace Strands

variable {R : Type*} [CommRing R] {V : ℕ → Type*} [∀ N, AddCommGroup (V N)]
  [∀ N, Module R (V N)] (S : Strands R V)

/-- The arc from the parallel `a` to the parallel `a + 3`. -/
def arc (N a : ℕ) : V N →ₗ[R] V (N + 2) :=
  (S.exchange (N + 2) (a + 1)).comp (S.cup N a)

theorem arc_apply (N a : ℕ) (v : V N) :
    S.arc N a v = S.exchange (N + 2) (a + 1) (S.cup N a v) :=
  rfl

variable {N a : ℕ}

/-- An exchange takes a dot on the first parallel to the second. -/
theorem exchange_dot {v : V N} (h : a + 2 < N) :
    S.exchange N a (S.dot N a v) = S.dot N (a + 2) (S.exchange N a v) := by
  have e := congrArg (S.exchange N a) (S.dot_exchange h (S.exchange N a v))
  rw [S.exchange_exchange h, S.exchange_exchange h] at e
  exact e

/-- The dot at the left end of an arc. -/
theorem dot_arc (h : a + 2 ≤ N) (v : V N) :
    S.dot (N + 2) a (S.arc N a v) =
      S.exchange (N + 2) (a + 1) (S.dot (N + 2) a (S.cup N a v)) :=
  S.dot_exchange_other (by omega) (by omega) (by omega) (by omega) _

/-- The dot at the right end of an arc is that at the left end. -/
theorem dot_arc_end (h : a + 2 ≤ N) (v : V N) :
    S.dot (N + 2) (a + 3) (S.arc N a v) = S.dot (N + 2) a (S.arc N a v) := by
  rw [S.dot_arc h, arc_apply, ← S.exchange_dot (by omega), S.dot_cup (by omega)]

/-- A dot inside an arc, on the second parallel. -/
theorem dot_arc_second (h : a + 2 ≤ N) (v : V N) :
    S.dot (N + 2) (a + 1) (S.arc N a v) = S.arc N a (S.dot N (a + 1) v) := by
  rw [arc_apply, S.dot_exchange (by omega), arc_apply,
    S.dot_cup_right (by omega) (by omega)]

/-- A dot inside an arc, on the third parallel. -/
theorem dot_arc_third (h : a + 2 ≤ N) (v : V N) :
    S.dot (N + 2) (a + 2) (S.arc N a v) = S.arc N a (S.dot N a v) := by
  rw [arc_apply, S.dot_exchange_other (by omega) (by omega) (by omega) (by omega), arc_apply,
    S.dot_cup_right le_rfl (by omega)]

variable {Z : Type*} [AddCommGroup Z] [Module R Z] (f : ∀ N, V N →ₗ[R] Z)

/-- The maps kill cups and absorb cups with a dot. -/
def IsCupKiller : Prop :=
  (∀ {N j : ℕ}, j ≤ N → ∀ v, f (N + 2) (S.cup N j v) = 0) ∧
    ∀ {N j : ℕ}, j ≤ N → ∀ v, f (N + 2) (S.dot (N + 2) j (S.cup N j v)) = f N v

variable {S} {f} (hf : S.IsCupKiller f)

include hf in
/-- The neck from `a` to `a + 3` on a cup at `a`. -/
private theorem split_left (h : a + 2 ≤ N) (y : V N) :
    f N y = f (N + 2) (S.dot (N + 2) a (S.arc N a y)) +
      f (N + 2) (S.arc N a (S.dot N (a + 1) y)) := by
  have hn := congrArg (S.exchange (N + 2) a) (S.neck (N := N) (j := a + 2) h
    (S.exchange (N + 2) a (S.cup N a y)))
  rw [map_add, map_add, ← S.dot_exchange (by omega), S.exchange_exchange (by omega),
    ← S.dot_exchange_other (by omega) (by omega) (by omega) (by omega),
    S.exchange_exchange (by omega)] at hn
  rw [← S.dot_exchange (by omega), S.exchange_cup_left (by omega),
    S.cap_cup_left (j := a + 1) (by omega), S.dot_cup (j := a + 1) (by omega),
    S.cap_dot_left h (by omega), S.cap_cup_left (j := a + 1) (by omega), S.exchange_cup_arc h,
    S.exchange_cup_arc h, S.dot_cup_right (i := a + 1) (by omega) (by omega)] at hn
  have e := congrArg (f (N + 2)) hn
  rw [map_add, map_add, hf.2 (by omega), hf.1 (by omega), add_zero] at e
  exact e

include hf in
/-- The neck from `a` to `a + 3` on a cup at `a + 2`. -/
private theorem split_right (h : a + 2 ≤ N) (y : V N) :
    f N y = f (N + 2) (S.dot (N + 2) a (S.arc N a y)) +
      f (N + 2) (S.arc N a (S.dot N a y)) := by
  have hn := congrArg (S.exchange (N + 2) (a + 1)) (S.neck (N := N) (j := a) (by omega)
    (S.exchange (N + 2) (a + 1) (S.cup N (a + 2) y)))
  rw [map_add, map_add, ← S.dot_exchange_other (by omega) (by omega) (by omega) (by omega),
    S.exchange_exchange (by omega), S.exchange_dot (by omega),
    S.exchange_exchange (by omega)] at hn
  rw [← S.dot_exchange_other (by omega) (by omega) (by omega) (by omega),
    S.exchange_cup_right h, S.cap_cup_right (by omega), S.dot_cup_left (by omega) (by omega),
    S.dot_cup_left (N := N) (j := a + 1) (by omega) (by omega), S.cap_cup_right (by omega)] at hn
  have e := congrArg (f (N + 2)) hn
  rw [map_add, map_add, S.dot_cup h, hf.2 h, hf.1 h, zero_add] at e
  exact e

include hf in
/-- An arc after a dot inside it is killed. -/
private theorem arc_dot (h2 : IsUnit (2 : R)) (h : a + 2 ≤ N) (y : V N) :
    f (N + 2) (S.arc N a (S.dot N (a + 1) y)) = 0 := by
  have e : f (N + 2) (S.arc N a (S.dot N a y)) = f (N + 2) (S.arc N a (S.dot N (a + 1) y)) :=
    add_left_cancel ((split_right hf h y).symm.trans (split_left hf h y))
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have hn := congrArg (fun v => f (M + 2 + 2) (S.arc (M + 2) a v))
    (S.neck (N := M) (j := a) (by omega) y)
  simp only [map_add] at hn
  rw [e, ← S.dot_arc_third (by omega), arc_apply S (M + 2) a (S.cup M a (S.cap M a y)),
    arc_apply S (M + 2) a (S.cup M a (S.cap M a (S.dot (M + 2) a y))),
    S.exchange_cup_nested (by omega), S.exchange_cup_nested (by omega),
    S.dot_cup (j := a + 1) (by omega), hf.2 (by omega), hf.1 (by omega), hf.1 (by omega),
    add_zero] at hn
  rwa [← two_smul R, h2.smul_eq_zero] at hn

include hf in
/-- A dotted arc is absorbed. -/
private theorem dot_arc_eq (h2 : IsUnit (2 : R)) (h : a + 2 ≤ N) (y : V N) :
    f (N + 2) (S.dot (N + 2) a (S.arc N a y)) = f N y := by
  conv_rhs => rw [split_left hf h y, arc_dot hf h2 h, add_zero]

include hf in
/-- **An arc over two parallels is killed.** -/
theorem cupKiller_arc (h2 : IsUnit (2 : R)) (h : a + 2 ≤ N) (y : V N) :
    f (N + 2) (S.arc N a y) = 0 := by
  rw [← dot_arc_eq hf h2 (a := a) (N := N + 2) (by omega) (S.arc N a y),
    ← S.dot_arc_end (by omega)]
  have e : S.arc (N + 2) a (S.arc N a y) = S.arc (N + 2) (a + 2) (S.arc N a y) :=
    S.exchange_cup_cup h y
  rw [e, S.dot_arc_second (a := a + 2) (by omega)]
  exact arc_dot hf h2 (by omega) _

include hf in
/-- **The maps do not see the exchange of like parallels.** -/
theorem cupKiller_exchange (h2 : IsUnit (2 : R)) (h : a + 2 < N) (v : V N) :
    f N (S.exchange N a v) = f N v := by
  have hn := congrArg (S.exchange (N + 2) a) (S.neck (N := N) (j := a + 2) (by omega)
    (S.exchange (N + 2) a (S.cup N (a + 3) v)))
  rw [map_add, map_add, ← S.dot_exchange (by omega), S.exchange_exchange (by omega),
    ← S.dot_exchange_other (by omega) (by omega) (by omega) (by omega),
    S.exchange_exchange (by omega)] at hn
  rw [← S.dot_exchange (by omega), S.exchange_cup_far h, S.cap_cup_right (by omega),
    S.exchange_cup_arc h.le, S.exchange_cup_arc h.le, S.dot_cup_left (by omega) (by omega)] at hn
  have e := congrArg (f (N + 2)) hn
  rw [map_add, map_add] at e
  change _ = f (N + 2) (S.dot (N + 2) a (S.arc N a (S.exchange N a v))) +
    f (N + 2) (S.arc N a _) at e
  rw [hf.1 (by omega), hf.2 (by omega), cupKiller_arc hf h2 h.le, dot_arc_eq hf h2 h.le,
    zero_add, add_zero] at e
  exact e.symm

end Strands

end FoamCat.KirbyColour
