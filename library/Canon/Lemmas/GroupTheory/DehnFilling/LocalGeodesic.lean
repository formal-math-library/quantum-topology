/-
Chains that are geodesic on short windows, in spaces with the four-point condition.
-/
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local geodesics

Let `X` satisfy the four-point condition with constant `δ` and let `c` be a chain that is
geodesic on windows of `2 r` steps, where `2 δ < r`.  Then each of its points lies between its ends
up to `2 δ`; in particular it is closed only if it is constant.

## Main results

* `Metric.FourPoint.dist_add_dist_le_of_isLocalGeodesic`: points lie between the ends.
* `Metric.FourPoint.dist_le_of_between`: points between two ends at equal distances from one of
  them are close.
* `Metric.FourPoint.length_eq_zero_of_isLocalGeodesic`: there are no local geodesic loops.
-/

namespace Metric.FourPoint

variable {X : Type*} [PseudoMetricSpace X] {δ : ℝ} {c : ℕ → X} {n r : ℕ}

/-- A point of a local geodesic lies between the start and the point `r` steps later. -/
theorem dist_add_dist_le_start
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ) (hr : 2 * δ < r)
    (hc : ∀ i j, i ≤ j → j ≤ n → j ≤ i + 2 * r → dist (c i) (c j) = (j : ℝ) - i) :
    ∀ m e, m ≤ e → e ≤ n → e ≤ m + r →
      dist (c 0) (c m) + dist (c m) (c e) ≤ dist (c 0) (c e) + δ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro e hme hen her
  rcases Nat.lt_or_ge r m with h | h
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h.le
    have hr0 : 0 < r := Nat.cast_pos.1 (lt_of_le_of_lt (by linarith) hr)
    have h1 := ih a (by omega) (r + a) (by omega) (by omega) (by omega)
    have h2 := hc a (r + a) (by omega) (by omega) (by omega)
    have h3 := hc a e (by omega) hen (by omega)
    have h4 := hc (r + a) e hme hen (by omega)
    have h5 := hδ (c 0) (c a) (c (r + a)) (c e)
    push_cast at *
    rcases le_total (dist (c 0) (c a) + dist (c (r + a)) (c e))
        (dist (c 0) (c e) + dist (c a) (c (r + a))) with h' | h'
    · rw [max_eq_right h'] at h5; linarith
    · rw [max_eq_left h'] at h5; linarith
  · rw [hc 0 m (by omega) (by omega) (by omega), hc m e hme hen (by omega),
      hc 0 e (by omega) hen (by omega)]
    push_cast
    linarith

/-- Each point of a local geodesic lies between its ends up to `2 δ`. -/
theorem dist_add_dist_le_of_isLocalGeodesic
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ) (hr : 2 * δ < r)
    (hc : ∀ i j, i ≤ j → j ≤ n → j ≤ i + 2 * r → dist (c i) (c j) = (j : ℝ) - i) {m : ℕ}
    (hm : m ≤ n) : dist (c 0) (c m) + dist (c m) (c n) ≤ dist (c 0) (c n) + 2 * δ := by
  rcases Nat.lt_or_ge (m + r) n with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.le
    have h1 := dist_add_dist_le_start hδ hδ0 hr hc m (m + r) (by omega) (by omega) le_rfl
    have h2 := dist_add_dist_le_start (c := fun t => c (m + r + k - t)) (n := m + r + k)
      hδ hδ0 hr (fun i j hij hj hjr => by
        rw [dist_comm, hc (m + r + k - j) (m + r + k - i) (by omega) (by omega) (by omega),
          Nat.cast_sub (show i ≤ m + r + k by omega), Nat.cast_sub hj]
        ring) k (r + k) (by omega) (by omega) (by omega)
    simp only [Nat.sub_zero] at h2
    rw [show m + r + k - k = m + r by omega, show m + r + k - (r + k) = m by omega] at h2
    rw [hc m (m + r) (by omega) (by omega) (by omega)] at h1
    rw [dist_comm (c (m + r + k)) (c (m + r)), dist_comm (c (m + r)) (c m),
      hc m (m + r) (by omega) (by omega) (by omega), dist_comm (c (m + r + k)) (c m)] at h2
    have h3 := hδ (c 0) (c (m + r + k)) (c (m + r)) (c m)
    rw [dist_comm (c (m + r)) (c m), hc m (m + r) (by omega) (by omega) (by omega),
      dist_comm (c (m + r + k)) (c (m + r)), dist_comm (c (m + r + k)) (c m)] at h3
    push_cast at *
    rcases le_total (dist (c 0) (c (m + r + k)) + ((m : ℝ) + r - m))
        (dist (c 0) (c m) + dist (c (m + r)) (c (m + r + k))) with h' | h'
    · rw [max_eq_right h'] at h3; linarith
    · rw [max_eq_left h'] at h3; linarith
  · linarith [dist_add_dist_le_start hδ hδ0 hr hc m n hm le_rfl h]

/-- A local geodesic whose ends coincide has length zero. -/
theorem length_eq_zero_of_isLocalGeodesic
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ) (hr : 2 * δ < r)
    (hc : ∀ i j, i ≤ j → j ≤ n → j ≤ i + 2 * r → dist (c i) (c j) = (j : ℝ) - i)
    (h0 : dist (c 0) (c n) = 0) : n = 0 := by
  by_contra hn
  rcases Nat.lt_or_ge r n with h | h
  · have h1 := dist_add_dist_le_of_isLocalGeodesic hδ hδ0 hr hc (m := r) h.le
    rw [hc 0 r (by omega) h.le (by omega), h0] at h1
    have h2 := dist_triangle (c 0) (c n) (c r)
    rw [hc 0 r (by omega) h.le (by omega), h0, dist_comm (c n)] at h2
    push_cast at *
    linarith
  · rw [hc 0 n (by omega) le_rfl (by omega)] at h0
    push_cast at h0
    exact hn (Nat.cast_eq_zero.1 (by linarith : (n : ℝ) = 0))

/-- Two points between `x` and `y` at nearly the same distance from `x` are close. -/
theorem dist_le_of_between
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) {x y u v : X} {A B : ℝ}
    (hu : dist x u + dist u y ≤ dist x y + A) (hv : dist x v + dist v y ≤ dist x y + B) :
    dist u v ≤ max A B + δ + |dist x u - dist x v| := by
  have h := hδ u x v y
  rcases abs_le.1 (le_refl |dist x u - dist x v|) with ⟨h1, h2⟩
  have := le_max_left A B
  have := le_max_right A B
  rcases le_total (dist u x + dist v y) (dist u y + dist x v) with h' | h'
  · rw [max_eq_right h'] at h; linarith
  · rw [max_eq_left h'] at h; linarith [dist_comm u x]

end Metric.FourPoint
