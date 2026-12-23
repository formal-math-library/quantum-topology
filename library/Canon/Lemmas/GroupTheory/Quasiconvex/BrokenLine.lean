/-
Broken lines in hyperbolic graphs.
-/
import Mathlib.Combinatorics.SimpleGraph.Metric
import Canon.Lemmas.Geometry.Hyperbolic.Graph.Centred

/-!
# Broken lines in hyperbolic graphs

Let the distance of a connected graph obey the four-point condition with constant `δ`. A broken
line whose corners have Gromov product at most `c / 2` and whose inner segments are longer than
`c + 2 δ` behaves like a geodesic (Gitik): each inner segment is nearly at most as long as the
distance of the ends, and each vertex of a geodesic between the ends is near one of the segments.

## Main results

* `SimpleGraph.exists_mem_support_dist_le`: a vertex that is nearly between two vertices is near
  each geodesic walk joining them.
* `SimpleGraph.dist_getVert_getVert_le`: two geodesics with a common start stay together as long
  as the Gromov product of their ends.
* `SimpleGraph.dist_segment_le_of_turn`: the length bound.
* `SimpleGraph.exists_near_segment_of_turn`: the shadowing.
-/

namespace SimpleGraph

variable {V : Type*} {Γ : SimpleGraph V} {δ c n : ℕ}

/-- A vertex that is within `η` of being between two vertices is within `η + δ` of each geodesic
walk joining them. -/
theorem exists_mem_support_dist_le (hG : Γ.Connected)
    (hδ : ∀ x y z w : V, Γ.dist x z + Γ.dist y w ≤
      max (Γ.dist x y + Γ.dist z w) (Γ.dist x w + Γ.dist y z) + δ)
    {a b v : V} {η : ℕ} (q : Γ.Walk a b) (hq : q.length = Γ.dist a b)
    (hv : Γ.dist a v + Γ.dist v b ≤ Γ.dist a b + η) :
    ∃ u ∈ q.support, Γ.dist v u ≤ η + δ := by
  by_cases h : Γ.dist a v ≤ q.length
  · refine ⟨_, q.getVert_mem_support (Γ.dist a v), ?_⟩
    obtain ⟨h1, h2⟩ := q.dist_getVert_of_length_eq_dist hq hG h
    have h3 := hδ v a (q.getVert (Γ.dist a v)) b
    rw [h1, Γ.dist_comm (u := v) (v := a)] at h3
    omega
  · refine ⟨b, q.end_mem_support, ?_⟩
    omega

/-- Two geodesic walks from one vertex stay within `2 δ` as long as the Gromov product of their
ends. -/
theorem dist_getVert_getVert_le (hG : Γ.Connected)
    (hδ : ∀ x y z w : V, Γ.dist x z + Γ.dist y w ≤
      max (Γ.dist x y + Γ.dist z w) (Γ.dist x w + Γ.dist y z) + δ)
    {o a b : V} (p : Γ.Walk o a) (q : Γ.Walk o b) (hp : p.length = Γ.dist o a)
    (hq : q.length = Γ.dist o b) {t : ℕ} (ht : 2 * t + Γ.dist a b ≤ Γ.dist o a + Γ.dist o b) :
    Γ.dist (p.getVert t) (q.getVert t) ≤ 2 * δ := by
  have h1 := hG.dist_triangle (u := o) (v := a) (w := b)
  have h2 := hG.dist_triangle (u := o) (v := b) (w := a)
  rw [Γ.dist_comm (u := b) (v := a)] at h2
  obtain ⟨hu1, hu2⟩ := p.dist_getVert_of_length_eq_dist hp hG (i := t) (by omega)
  obtain ⟨hw1, hw2⟩ := q.dist_getVert_of_length_eq_dist hq hG (i := t) (by omega)
  have h3 := hδ (p.getVert t) o b a
  have h4 := hδ (p.getVert t) o (q.getVert t) b
  rw [Γ.dist_comm (u := p.getVert t) (v := o), hu1, Γ.dist_comm (u := b) (v := a)] at h3
  rw [Γ.dist_comm (u := p.getVert t) (v := o), hu1, hw1] at h4
  omega

variable {x : ℕ → V}

/-- Along a broken line the distance from the start grows by almost the length of each segment. -/
theorem dist_add_dist_succ_le_of_turn
    (hδ : ∀ x y z w : V, Γ.dist x z + Γ.dist y w ≤
      max (Γ.dist x y + Γ.dist z w) (Γ.dist x w + Γ.dist y z) + δ)
    (hturn : ∀ i, i + 2 ≤ n → Γ.dist (x i) (x (i + 1)) + Γ.dist (x (i + 1)) (x (i + 2)) ≤
      Γ.dist (x i) (x (i + 2)) + c)
    (hlong : ∀ i, i + 3 ≤ n → c + 2 * δ < Γ.dist (x (i + 1)) (x (i + 2))) :
    ∀ i, i + 2 ≤ n → Γ.dist (x 0) (x (i + 1)) + Γ.dist (x (i + 1)) (x (i + 2)) ≤
      Γ.dist (x 0) (x (i + 2)) + (c + δ) := by
  intro i
  induction i with
  | zero =>
    intro hi
    have := hturn 0 hi
    simp only [zero_add] at *
    omega
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := hturn (i + 1) hi
    have h3 := hlong i hi
    have h4 := hδ (x 0) (x (i + 1)) (x (i + 1 + 1)) (x (i + 1 + 2))
    simp only [show i + 1 + 2 = i + 3 from rfl, show i + 1 + 1 = i + 2 from rfl] at *
    omega

/-- Along a broken line the distance to the end drops by almost the length of each segment. -/
theorem dist_add_dist_end_le_of_turn
    (hδ : ∀ x y z w : V, Γ.dist x z + Γ.dist y w ≤
      max (Γ.dist x y + Γ.dist z w) (Γ.dist x w + Γ.dist y z) + δ)
    (hturn : ∀ i, i + 2 ≤ n → Γ.dist (x i) (x (i + 1)) + Γ.dist (x (i + 1)) (x (i + 2)) ≤
      Γ.dist (x i) (x (i + 2)) + c)
    (hlong : ∀ i, i + 3 ≤ n → c + 2 * δ < Γ.dist (x (i + 1)) (x (i + 2)))
    {i : ℕ} (hi : i + 1 ≤ n) :
    Γ.dist (x i) (x (i + 1)) + Γ.dist (x (i + 1)) (x n) ≤ Γ.dist (x i) (x n) + (c + δ) := by
  rcases Nat.eq_or_lt_of_le hi with h | h
  · subst h
    simp
  have := dist_add_dist_succ_le_of_turn (Γ := Γ) (x := fun j => x (n - j)) (n := n) (c := c) hδ
    (fun j hj => ?_) (fun j hj => ?_) (n - (i + 2)) (by omega)
  · simp only [Nat.sub_zero, show n - (n - (i + 2) + 1) = i + 1 by omega,
      show n - (n - (i + 2) + 2) = i by omega] at this
    rw [Γ.dist_comm (u := x n) (v := x (i + 1)), Γ.dist_comm (u := x n) (v := x i),
      Γ.dist_comm (u := x (i + 1)) (v := x i)] at this
    omega
  · have := hturn (n - (j + 2)) (by omega)
    simp only [show n - (j + 2) + 1 = n - (j + 1) by omega,
      show n - (j + 2) + 2 = n - j by omega] at this
    rw [Γ.dist_comm (u := x (n - j)) (v := x (n - (j + 1))),
      Γ.dist_comm (u := x (n - (j + 1))) (v := x (n - (j + 2))),
      Γ.dist_comm (u := x (n - j)) (v := x (n - (j + 2)))]
    omega
  · have := hlong (n - (j + 3)) (by omega)
    simp only [show n - (j + 3) + 1 = n - (j + 2) by omega,
      show n - (j + 3) + 2 = n - (j + 1) by omega] at this
    rw [Γ.dist_comm (u := x (n - (j + 1)))]
    omega

/-- Every corner of a broken line is nearly between its ends. -/
theorem dist_corner_le_of_turn
    (hδ : ∀ x y z w : V, Γ.dist x z + Γ.dist y w ≤
      max (Γ.dist x y + Γ.dist z w) (Γ.dist x w + Γ.dist y z) + δ)
    (hturn : ∀ i, i + 2 ≤ n → Γ.dist (x i) (x (i + 1)) + Γ.dist (x (i + 1)) (x (i + 2)) ≤
      Γ.dist (x i) (x (i + 2)) + c)
    (hlong : ∀ i, i + 3 ≤ n → c + 2 * δ < Γ.dist (x (i + 1)) (x (i + 2)))
    {i : ℕ} (hi : i ≤ n) :
    Γ.dist (x 0) (x i) + Γ.dist (x i) (x n) ≤ Γ.dist (x 0) (x n) + (c + 2 * δ) := by
  match i, hi with
  | 0, _ => simp
  | 1, hi =>
    have := dist_add_dist_end_le_of_turn hδ hturn hlong (i := 0) hi
    simp only [zero_add] at this
    omega
  | i + 2, hi =>
    rcases Nat.eq_or_lt_of_le hi with h | h
    · subst h
      simp
    have h1 := dist_add_dist_succ_le_of_turn hδ hturn hlong i hi
    have h2 := dist_add_dist_end_le_of_turn hδ hturn hlong (i := i + 1) hi
    have h3 := hlong i h
    have h4 := hδ (x 0) (x (i + 1)) (x (i + 2)) (x n)
    simp only [show i + 1 + 1 = i + 2 from rfl] at *
    omega

/-- No segment of a broken line but perhaps the first is much longer than the distance of its
ends. -/
theorem dist_segment_le_of_turn
    (hδ : ∀ x y z w : V, Γ.dist x z + Γ.dist y w ≤
      max (Γ.dist x y + Γ.dist z w) (Γ.dist x w + Γ.dist y z) + δ)
    (hturn : ∀ i, i + 2 ≤ n → Γ.dist (x i) (x (i + 1)) + Γ.dist (x (i + 1)) (x (i + 2)) ≤
      Γ.dist (x i) (x (i + 2)) + c)
    (hlong : ∀ i, i + 3 ≤ n → c + 2 * δ < Γ.dist (x (i + 1)) (x (i + 2)))
    {i : ℕ} (hi : i + 2 ≤ n) :
    Γ.dist (x (i + 1)) (x (i + 2)) ≤ Γ.dist (x 0) (x n) + (2 * c + 3 * δ) := by
  have h1 := dist_add_dist_succ_le_of_turn hδ hturn hlong i hi
  have h2 := dist_corner_le_of_turn hδ hturn hlong hi
  omega

/-- Every vertex between the ends of a broken line is near each geodesic walk along one of its
segments. -/
theorem exists_near_segment_of_turn (hG : Γ.Connected)
    (hδ : ∀ x y z w : V, Γ.dist x z + Γ.dist y w ≤
      max (Γ.dist x y + Γ.dist z w) (Γ.dist x w + Γ.dist y z) + δ)
    (hturn : ∀ i, i + 2 ≤ n → Γ.dist (x i) (x (i + 1)) + Γ.dist (x (i + 1)) (x (i + 2)) ≤
      Γ.dist (x i) (x (i + 2)) + c)
    (hlong : ∀ i, i + 3 ≤ n → c + 2 * δ < Γ.dist (x (i + 1)) (x (i + 2)))
    (hn : 0 < n) {v : V} (hv : Γ.dist (x 0) v + Γ.dist v (x n) ≤ Γ.dist (x 0) (x n)) :
    ∃ i < n, ∀ q : Γ.Walk (x i) (x (i + 1)), q.length = Γ.dist (x i) (x (i + 1)) →
      ∃ u ∈ q.support, Γ.dist v u ≤ 2 * c + 7 * δ := by
  classical
  have hex : ∃ i, Γ.dist (x 0) v ≤ Γ.dist (x 0) (x (i + 1)) := ⟨n - 1, by
    rw [show n - 1 + 1 = n by omega]
    omega⟩
  set i := Nat.find hex
  have hi : i < n := by
    have : i ≤ n - 1 := Nat.find_min' hex (by rw [show n - 1 + 1 = n by omega]; omega)
    omega
  have h0 : Γ.dist (x 0) v ≤ Γ.dist (x 0) (x (i + 1)) := Nat.find_spec hex
  have h1 : Γ.dist (x 0) (x i) ≤ Γ.dist (x 0) v := by
    rcases Nat.eq_zero_or_pos i with h | h
    · simp [h]
    · have := Nat.find_min hex (show i - 1 < i by omega)
      rw [show i - 1 + 1 = i by omega] at this
      omega
  refine ⟨i, hi, fun q hq => ?_⟩
  suffices h : Γ.dist (x i) v + Γ.dist v (x (i + 1)) ≤
      Γ.dist (x i) (x (i + 1)) + (2 * c + 6 * δ) by
    obtain ⟨u, hu, huv⟩ := exists_mem_support_dist_le hG hδ q hq h
    exact ⟨u, hu, by omega⟩
  have h2 := dist_corner_le_of_turn hδ hturn hlong hi.le
  have h3 := dist_corner_le_of_turn hδ hturn hlong (i := i + 1) hi
  have h4 := hδ (x i) (x 0) v (x n)
  have h5 := hδ v (x 0) (x (i + 1)) (x n)
  have h6 := hG.dist_triangle (u := x 0) (v := x i) (w := x (i + 1))
  rw [Γ.dist_comm (u := x i) (v := x 0), Γ.dist_comm (u := x i) (v := x n)] at h4
  rw [Γ.dist_comm (u := v) (v := x 0), Γ.dist_comm (u := v) (v := x n)] at h5
  rw [Γ.dist_comm (u := x i) (v := x n)] at h2
  rw [Γ.dist_comm (u := x (i + 1)) (v := x n)] at h3
  rw [Γ.dist_comm (u := v) (v := x n)] at hv h4
  rw [Γ.dist_comm (u := x (i + 1)) (v := x n)] at h5
  omega

end SimpleGraph
