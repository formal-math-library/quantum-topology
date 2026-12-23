/-
Graphs on classes with slopes.
-/
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Graphs on classes with slopes

A slope is a pair of coprime integers up to sign.  The graph on the slopes in which those of
determinant one are joined, the Farey graph, is connected and has infinite diameter.  Both facts are
stated here for the graphs on classes of curves that have slopes.

## Main results

* `FurtherTheorems.CurveGraphDiameter.connected_of_slopes`: such a graph is connected.
* `FurtherTheorems.CurveGraphDiameter.exists_lt_dist_of_slopes`: it has infinite diameter.
-/

namespace FurtherTheorems.CurveGraphDiameter

/-- The determinant of two vectors of the plane lattice. -/
def det (v w : ℤ × ℤ) : ℤ := !![v.1, v.2; w.1, w.2].det

/-- The determinant of two vectors in their entries. -/
theorem det_eq (v w : ℤ × ℤ) : det v w = v.1 * w.2 - v.2 * w.1 := Matrix.det_fin_two_of _ _ _ _

/-- A coprime pair whose second entry is not zero is joined by a determinant one to a pair with a
smaller second entry. -/
theorem exists_det_eq_one {v : ℤ × ℤ} (hv : IsCoprime v.1 v.2) (h0 : v.2 ≠ 0) :
    ∃ w : ℤ × ℤ, det v w = 1 ∧ w.2.natAbs < v.2.natAbs := by
  obtain ⟨a, b, hab⟩ := hv
  refine ⟨(-(v.1 * (a / v.2)) - b, a % v.2), ?_, ?_⟩
  · have h := Int.emod_add_mul_ediv a v.2
    simp only [det_eq]
    linear_combination hab + v.1 * h
  · have h1 := Int.emod_nonneg a h0
    have h2 := Int.emod_lt_abs a h0
    rw [Int.abs_eq_natAbs] at h2
    show (a % v.2).natAbs < _
    omega

/-- A pair joined by a determinant one is coprime. -/
theorem isCoprime_of_det_eq_one {v w : ℤ × ℤ} (h : det v w = 1) : IsCoprime w.1 w.2 :=
  ⟨-v.2, v.1, by simp only [det_eq] at h; linarith⟩

/-- Coprime pairs of determinant zero agree up to sign. -/
theorem eq_or_eq_neg_of_det_eq_zero {v w : ℤ × ℤ} (hv : IsCoprime v.1 v.2)
    (hw : IsCoprime w.1 w.2) (h : det v w = 0) : w = v ∨ w = -v := by
  obtain ⟨a, b, hab⟩ := hv
  simp only [det_eq] at h
  have h1 : w.1 = (a * w.1 + b * w.2) * v.1 := by linear_combination -w.1 * hab - b * h
  have h2 : w.2 = (a * w.1 + b * w.2) * v.2 := by linear_combination -w.2 * hab + a * h
  refine (Int.isUnit_eq_one_or (hw.isUnit_of_dvd' ⟨v.1, h1⟩ ⟨v.2, h2⟩)).imp (fun hu => ?_)
    fun hu => ?_ <;> rw [hu] at h1 h2
  · exact Prod.ext (h1.trans (one_mul _)) (h2.trans (one_mul _))
  · exact Prod.ext (h1.trans (neg_one_mul _)) (h2.trans (neg_one_mul _))

variable {V : Type*} {G : SimpleGraph V} {R : V → ℤ × ℤ → Prop}

/-- A graph on classes with coprime slopes is connected when a slope determines the class and
slopes of determinant one belong to neighbours: this is Euclid's algorithm. -/
theorem connected_of_slopes (hex : ∀ a, ∃ v, IsCoprime v.1 v.2 ∧ R a v)
    (hsurj : ∀ v : ℤ × ℤ, IsCoprime v.1 v.2 → ∃ a, R a v) (hneg : ∀ a v, R a v → R a (-v))
    (heq : ∀ a b v, R a v → R b v → a = b)
    (hadj : ∀ a b v w, R a v → R b w → det v w = 1 → G.Adj a b) : G.Connected := by
  obtain ⟨a₀, ha₀⟩ := hsurj (1, 0) isCoprime_one_left
  have key : ∀ (n : ℕ) (v : ℤ × ℤ) (a : V), v.2.natAbs = n → IsCoprime v.1 v.2 → R a v →
      G.Reachable a a₀ := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v a hn hv ha
      rcases eq_or_ne v.2 0 with h0 | h0
      · have h1 : v = (1, 0) ∨ v = -(1, 0) := by
          rw [h0, isCoprime_zero_right] at hv
          exact (Int.isUnit_eq_one_or hv).imp (fun h => Prod.ext h h0) fun h => Prod.ext h h0
        rcases h1 with rfl | rfl
        · rw [heq _ _ _ ha ha₀]
        · rw [heq _ _ _ ha (hneg _ _ ha₀)]
      · obtain ⟨w, hw, hlt⟩ := exists_det_eq_one hv h0
        obtain ⟨b, hb⟩ := hsurj w (isCoprime_of_det_eq_one hw)
        exact (hadj a b v w ha hb hw).reachable.trans
          (ih _ (hn ▸ hlt) w b rfl (isCoprime_of_det_eq_one hw) hb)
  have : Nonempty V := ⟨a₀⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨v, hv, ha⟩ := hex a
  obtain ⟨w, hw, hb⟩ := hex b
  exact (key _ v a rfl hv ha).trans (key _ w b rfl hw hb).symm

/-- A vector not zero which spans an area of at most one with a vector `(2 x + y, x + y)`, where
`x` and `y` have the same sign, has itself entries of the same sign. -/
theorem mul_pos_of_abs_det_le_one {v : ℤ × ℤ} {x y : ℤ} (hv : v ≠ 0) (hxy : 0 < x * y)
    (h : |det v (2 * x + y, x + y)| ≤ 1) : 0 < v.1 * v.2 := by
  obtain ⟨p, q⟩ := v
  rw [abs_le] at h
  simp only [det_eq] at h
  by_contra hpq
  simp only [not_lt] at hpq
  have hne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra h0
    simp only [not_or, not_not] at h0
    exact hv (Prod.ext h0.1 h0.2)
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    rcases mul_nonpos_iff.1 hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> rcases hne with h0 | h0
  all_goals
    first
    | (have := lt_of_le_of_ne hp (Ne.symm h0); nlinarith)
    | (have := lt_of_le_of_ne hp h0; nlinarith)
    | (have := lt_of_le_of_ne hq (Ne.symm h0); nlinarith)
    | (have := lt_of_le_of_ne hq h0; nlinarith)

/-- The linear map `(x, y) ↦ (x - y, 2 y - x)`, the inverse of `(x, y) ↦ (2 x + y, x + y)`. -/
def unstretch (v : ℤ × ℤ) : ℤ × ℤ := (v.1 - v.2, 2 * v.2 - v.1)

/-- The linear maps keep determinants, and vectors that are not zero. -/
theorem det_iterate_unstretch (n : ℕ) (v w : ℤ × ℤ) :
    det (unstretch^[n] v) (unstretch^[n] w) = det v w ∧ (v ≠ 0 → unstretch^[n] v ≠ 0) := by
  induction n with
  | zero => exact ⟨rfl, id⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih.1]
    refine ⟨by simp only [det_eq, unstretch]; ring, fun hv h => ih.2 hv ?_⟩
    simp only [unstretch, Prod.mk_eq_zero] at h
    exact Prod.ext (by simp only [Prod.fst_zero]; omega) (by simp only [Prod.snd_zero]; omega)

/-- A graph on classes with slopes has infinite diameter when neighbours have slopes of determinant
at most one and all slopes occur: on the way to the slope of an iterate of
`(x, y) ↦ (2 x + y, x + y)` the quadrants of the iterates are entered one after the other. -/
theorem exists_lt_dist_of_slopes (hG : G.Connected) (hex : ∀ a, ∃ v, v ≠ 0 ∧ R a v)
    (hsurj : ∀ v : ℤ × ℤ, IsCoprime v.1 v.2 → ∃ a, R a v)
    (hadj : ∀ a b v w, a = b ∨ G.Adj a b → R a v → R b w → |det v w| ≤ 1) (N : ℕ) :
    ∃ a b, N < G.dist a b := by
  let Q : ℕ → ℤ × ℤ → Prop := fun n v => 0 < (unstretch^[n] v).1 * (unstretch^[n] v).2
  have step : ∀ n v w, v ≠ 0 → |det v w| ≤ 1 → Q (n + 1) w → Q n v := fun n v w hv h hw => by
    obtain ⟨h1, h2⟩ := det_iterate_unstretch n v w
    simp only [Q, Function.iterate_succ_apply'] at hw
    refine mul_pos_of_abs_det_le_one (h2 hv) hw ?_
    rw [← h1] at h
    convert h using 3
    ext <;> simp only [unstretch] <;> ring
  have walk : ∀ {a b : V} (p : G.Walk a b) (n : ℕ) (v w : ℤ × ℤ), v ≠ 0 → R a v → R b w →
      Q (n + p.length + 1) w → Q n v := fun {a b} p => by
    induction p with
    | nil => exact fun n v w hv ha hb => step n v w hv (hadj _ _ _ _ (.inl rfl) ha hb)
    | @cons a c b hac p ih =>
      intro n v w hv ha hb hw
      obtain ⟨z, hz, hc⟩ := hex c
      refine step n v z hv (hadj _ _ _ _ (.inr hac) ha hc) (ih (n + 1) z w hz hc hb ?_)
      rwa [SimpleGraph.Walk.length_cons, ← add_assoc, add_right_comm n] at hw
  -- the slopes `(1, 0)` and `Aᴺ⁺¹ (1, 1)`
  have far : ∀ M, ∃ u : ℤ × ℤ, IsCoprime u.1 u.2 ∧ ∀ n ≤ M, Q n u := fun M => by
    induction M with
    | zero => exact ⟨(1, 1), isCoprime_one_left, fun n hn => by simp [Q, Nat.le_zero.1 hn]⟩
    | succ M ih =>
      obtain ⟨u, ⟨a, b, hab⟩, hu⟩ := ih
      refine ⟨(2 * u.1 + u.2, u.1 + u.2), ⟨a - b, 2 * b - a, by linear_combination hab⟩, ?_⟩
      rintro (_ | n) hn
      · have h : 0 < u.1 * u.2 := hu 0 (Nat.zero_le _)
        show 0 < (2 * u.1 + u.2) * (u.1 + u.2)
        nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      · have h : unstretch (2 * u.1 + u.2, u.1 + u.2) = u := by
          ext <;> simp only [unstretch] <;> ring
        simp only [Q, Function.iterate_succ_apply, h]
        exact hu n (Nat.succ_le_succ_iff.1 hn)
  obtain ⟨u, hu, hQ⟩ := far (N + 1)
  obtain ⟨a, ha⟩ := hsurj (1, 0) isCoprime_one_left
  obtain ⟨b, hb⟩ := hsurj u hu
  refine ⟨a, b, not_le.1 fun hle => ?_⟩
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
  have := walk p 0 (1, 0) u (by simp) ha hb (hQ _ (by omega))
  simp [Q] at this

end FurtherTheorems.CurveGraphDiameter
