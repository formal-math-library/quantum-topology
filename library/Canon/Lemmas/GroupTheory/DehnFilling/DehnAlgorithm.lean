/-
Graphs with a Dehn algorithm are hyperbolic.
-/
import Canon.Combinatorics.SimpleGraph.Hyperbolic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Linarith

/-!
# Graphs with a Dehn algorithm

If every nonempty closed walk of a connected graph contains a subwalk of at most `ρ` edges that is
not a geodesic, then the graph has centred triangles.

The proof bounds the circulation `∑ φ (u) (g v - g u)` along a closed walk, for functions `φ` and
`g` that change by at most one along an edge, linearly in its length.  A cut-off function around
the worst point of a geodesic makes this circulation quadratic in the distance to any walk that is
a quasi-geodesic with the same ends, so this distance is bounded.

## Main results

* `SimpleGraph.abs_circulation_le_mul_length`: the linear isoperimetric inequality.
* `SimpleGraph.exists_isCentredHyperbolic_of_dehn`: hyperbolicity.
-/

namespace SimpleGraph

variable {V : Type*} {Γ : SimpleGraph V}

/-- The circulation of `φ dg` along a walk. -/
def circulation (φ g : V → ℝ) : {u v : V} → Γ.Walk u v → ℝ
  | _, _, .nil => 0
  | _, _, .cons (u := u) (v := v) _ p => φ u * (g v - g u) + circulation φ g p

variable {φ g : V → ℝ}

/-- Circulation is additive along concatenation. -/
theorem circulation_append {u v w : V} (p : Γ.Walk u v) (q : Γ.Walk v w) :
    circulation φ g (p.append q) = circulation φ g p + circulation φ g q := by
  induction p with
  | nil => simp [circulation]
  | cons h p ih => simp [circulation, ih, add_assoc]

/-- A walk of length zero has no circulation. -/
theorem circulation_of_length_eq_zero {u v : V} (p : Γ.Walk u v) (h : p.length = 0) :
    circulation φ g p = 0 := by
  cases p <;> simp_all [circulation]

/-- The circulation along one edge. -/
theorem circulation_of_length_eq_one {u v : V} (p : Γ.Walk u v) (h : p.length = 1) :
    circulation φ g p = φ u * (g v - g u) := by
  match p, h with
  | .cons _ .nil, _ => simp [circulation]

/-- An initial piece of a walk is a shorter one followed by a middle piece. -/
theorem take_eq_take_append {x y : V} (p : Γ.Walk x y) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ p.length) :
    p.take b = (p.take a).append (((p.drop a).take (b - a)).copy rfl
      (show (p.drop a).getVert (b - a) = p.getVert b by
        rw [Walk.drop_getVert, Nat.add_sub_cancel' hab])) := by
  apply Walk.ext_getVert
  intro k
  simp only [Walk.getVert_append, Walk.take_length, Walk.take_getVert, Walk.getVert_copy,
    Walk.drop_getVert]
  split_ifs <;> congr 1 <;> omega

/-- Where `φ` vanishes there is no circulation. -/
theorem circulation_eq_zero {u v : V} (p : Γ.Walk u v) (h : ∀ x ∈ p.support, φ x = 0) :
    circulation φ g p = 0 := by
  induction p with
  | nil => simp [circulation]
  | cons hadj p ih =>
    rw [circulation, h _ (Walk.start_mem_support _), zero_mul, zero_add]
    exact ih fun x hx => h x (by simp [hx])

/-- A walk changes a function that is slow on edges by at most its length. -/
theorem abs_sub_le_length (hg : ∀ a b, Γ.Adj a b → |g a - g b| ≤ 1) {u v : V} (p : Γ.Walk u v) :
    |g u - g v| ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    rw [Walk.length_cons]
    push_cast
    linarith [abs_sub_le (g a) (g b) (g c), hg a b h]

/-- Along a short walk the circulation is nearly that of a constant. -/
theorem abs_circulation_sub_le (hφ : ∀ a b, Γ.Adj a b → |φ a - φ b| ≤ 1)
    (hg : ∀ a b, Γ.Adj a b → |g a - g b| ≤ 1) {u v : V} (p : Γ.Walk u v) :
    |circulation φ g p - φ u * (g v - g u)| ≤ (p.length : ℝ) ^ 2 := by
  induction p with
  | nil => simp [circulation]
  | @cons a b c h p ih =>
    have h1 := abs_sub_le_length hg p
    rw [abs_sub_comm] at h1
    have h2 : |(φ b - φ a) * (g c - g b)| ≤ 1 * (p.length : ℝ) := by
      rw [abs_mul]
      exact mul_le_mul (by rw [abs_sub_comm]; exact hφ a b h) h1 (abs_nonneg _) zero_le_one
    rw [circulation, Walk.length_cons]
    push_cast
    have h3 : φ a * (g b - g a) + circulation φ g p - φ a * (g c - g a) =
        (circulation φ g p - φ b * (g c - g b)) + (φ b - φ a) * (g c - g b) := by ring
    rw [h3]
    refine (abs_add_le _ _).trans ?_
    nlinarith [Nat.cast_nonneg (α := ℝ) p.length]

/-- Distance from a vertex changes by at most one along an edge. -/
theorem abs_dist_sub_dist_le_one (hΓ : Γ.Connected) (v a b : V) (h : Γ.Adj a b) :
    |(Γ.dist v a : ℝ) - Γ.dist v b| ≤ 1 := by
  have h1 : Γ.dist v a ≤ Γ.dist v b + 1 := hΓ.dist_triangle.trans_eq
    (by rw [dist_eq_one_iff_adj.2 h.symm])
  have h2 : Γ.dist v b ≤ Γ.dist v a + 1 := hΓ.dist_triangle.trans_eq
    (by rw [dist_eq_one_iff_adj.2 h])
  rw [abs_le]
  constructor <;> [have := (Nat.cast_le (α := ℝ)).2 h2; have := (Nat.cast_le (α := ℝ)).2 h1] <;>
    push_cast at this <;> linarith

/-- The linear isoperimetric inequality of a graph with a Dehn algorithm. -/
theorem abs_circulation_le_mul_length (hΓ : Γ.Connected) {ρ : ℕ}
    (hD : ∀ (v : V) (w : Γ.Walk v v), 0 < w.length → ∃ i j, i ≤ j ∧ j ≤ w.length ∧ j - i ≤ ρ ∧
      Γ.dist (w.getVert i) (w.getVert j) < j - i)
    (hφ : ∀ a b, Γ.Adj a b → |φ a - φ b| ≤ 1) (hg : ∀ a b, Γ.Adj a b → |g a - g b| ≤ 1) :
    ∀ (n : ℕ) (v : V) (w : Γ.Walk v v), w.length = n →
      |circulation φ g w| ≤ 2 * (ρ : ℝ) ^ 2 * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro v w hw
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · cases w with
    | nil => simp [circulation]
    | cons h p => simp at hw
  obtain ⟨i, j, hij, hj, hρ, hlt⟩ := hD v w (by omega)
  let s := ((w.drop i).take (j - i)).copy rfl
    (show (w.drop i).getVert (j - i) = w.getVert j by
      rw [Walk.drop_getVert, Nat.add_sub_cancel' hij])
  obtain ⟨q, hq⟩ := hΓ.exists_walk_length_eq_dist (w.getVert i) (w.getVert j)
  have hs : s.length ≤ ρ := by
    simp only [s, Walk.length_copy, Walk.take_length]
    omega
  have e : w = (w.take i).append (s.append (w.drop j)) := by
    apply Walk.ext_getVert
    intro k
    simp only [Walk.getVert_append, Walk.take_length, Walk.take_getVert, s, Walk.length_copy,
      Walk.getVert_copy, Walk.drop_getVert, Walk.drop_length]
    split_ifs <;> congr 1 <;> omega
  have hlen : ((w.take i).append (q.append (w.drop j))).length < n := by
    simp only [Walk.length_append, Walk.take_length, Walk.drop_length]
    omega
  have h1 := ih _ hlen v _ rfl
  have h2 : ((w.take i).append (q.append (w.drop j))).length + 1 ≤ n := hlen
  have h3 := abs_circulation_sub_le hφ hg s
  have h4 := abs_circulation_sub_le hφ hg q
  have hq' : q.length ≤ ρ := by omega
  have h5 : (s.length : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 2 := by gcongr
  have h6 : (q.length : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 2 := by gcongr
  rw [e]
  simp only [circulation_append] at h1 ⊢
  have h7 : 2 * (ρ : ℝ) ^ 2 * (((w.take i).append (q.append (w.drop j))).length : ℕ) +
      2 * (ρ : ℝ) ^ 2 ≤ 2 * (ρ : ℝ) ^ 2 * n := by
    have : (((w.take i).append (q.append (w.drop j))).length : ℝ) + 1 ≤ n := by exact_mod_cast h2
    nlinarith [sq_nonneg (ρ : ℝ)]
  rw [abs_le] at h1 h3 h4 ⊢
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2, h4.1, h4.2]

/-- A cut-off around the middle of a geodesic gives it a circulation that is quadratic in the
radius. -/
theorem le_circulation_take (hΓ : Γ.Connected) {x y : V} (p : Γ.Walk x y)
    (hp : p.length = Γ.dist x y) {m D : ℕ} :
    ∀ b ≤ p.length, (∑ t ∈ Finset.range b, max 0 ((D : ℝ) - Γ.dist (p.getVert m) (p.getVert t))) =
      circulation (fun z => max 0 ((D : ℝ) - Γ.dist (p.getVert m) z)) (fun z => (Γ.dist x z : ℝ))
        (p.take b) := by
  intro b hb
  induction b with
  | zero =>
    rw [circulation_of_length_eq_zero (p.take 0) (by simp)]
    simp
  | succ b ih =>
    have hd : ∀ t ≤ p.length, Γ.dist x (p.getVert t) = t := fun t ht => by
      refine le_antisymm ((SimpleGraph.dist_le (p.take t)).trans (by simp)) ?_
      have h1 : Γ.dist (p.getVert t) y ≤ p.length - t :=
        (SimpleGraph.dist_le (p.drop t)).trans (by simp)
      have := hΓ.dist_triangle (u := x) (v := p.getVert t) (w := y)
      omega
    rw [Finset.sum_range_succ, ih (by omega),
      take_eq_take_append p (show b ≤ b + 1 by omega) hb, circulation_append,
      circulation_of_length_eq_one (u := p.getVert b) (v := p.getVert (b + 1)) _ (by simp; omega)]
    rw [hd b (by omega), hd (b + 1) hb]
    push_cast
    ring

/-- The vertices of a geodesic are near every walk with the same ends whose subwalks are at most
three times longer than geodesics. -/
theorem exists_dist_le_of_dehn (hΓ : Γ.Connected) {ρ : ℕ}
    (hD : ∀ (v : V) (w : Γ.Walk v v), 0 < w.length → ∃ i j, i ≤ j ∧ j ≤ w.length ∧ j - i ≤ ρ ∧
      Γ.dist (w.getVert i) (w.getVert j) < j - i)
    {x y : V} (p c : Γ.Walk x y) (hp : p.length = Γ.dist x y)
    (hc : ∀ i j, i ≤ j → j ≤ c.length → j - i ≤ 3 * Γ.dist (c.getVert i) (c.getVert j)) :
    ∀ v ∈ p.support, ∃ u ∈ c.support, Γ.dist v u ≤ 96 * ρ ^ 2 := by
  classical
  have hex : ∀ t, ∃ d, ∃ u ∈ c.support, Γ.dist (p.getVert t) u ≤ d :=
    fun t => ⟨_, x, c.start_mem_support, le_rfl⟩
  let d : ℕ → ℕ := fun t => Nat.find (hex t)
  obtain ⟨m, hm, hmax⟩ := (Finset.range (p.length + 1)).exists_max_image d (by simp)
  rw [Finset.mem_range] at hm
  set D := d m with hDdef
  suffices hDb : D ≤ 96 * ρ ^ 2 by
    intro v hv
    obtain ⟨t, rfl, ht⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    obtain ⟨u, hu, hd⟩ := Nat.find_spec (hex t)
    exact ⟨u, hu, hd.trans ((hmax t (Finset.mem_range.2 (by omega))).trans hDb)⟩
  have hfar : ∀ u ∈ c.support, D ≤ Γ.dist (p.getVert m) u :=
    fun u hu => Nat.find_min' (hex m) ⟨u, hu, le_rfl⟩
  have hpp : ∀ s t, s ≤ t → t ≤ p.length → Γ.dist (p.getVert s) (p.getVert t) = t - s := by
    intro s t hst ht
    have h1 : Γ.dist x (p.getVert s) ≤ s := (SimpleGraph.dist_le (p.take s)).trans (by simp)
    have h2 : Γ.dist (p.getVert t) y ≤ p.length - t :=
      (SimpleGraph.dist_le (p.drop t)).trans (by simp)
    have h3 := hΓ.dist_triangle (u := x) (v := p.getVert s) (w := y)
    have h4 := hΓ.dist_triangle (u := p.getVert s) (v := p.getVert t) (w := y)
    have h5 : Γ.dist (p.getVert s) (p.getVert t) ≤ t - s := by
      refine (SimpleGraph.dist_le (((p.drop s).take (t - s)).copy rfl
        (show (p.drop s).getVert (t - s) = p.getVert t by
          rw [Walk.drop_getVert, Nat.add_sub_cancel' hst]))).trans ?_
      simp
    omega
  -- an end of the piece, and the walk leading from it to `c`
  have hend : ∀ a ≤ p.length, (a = 0 ∨ a = p.length ∨ 2 * D ≤ Γ.dist (p.getVert m) (p.getVert a)) →
      ∃ k ≤ c.length, ∃ q : Γ.Walk (p.getVert a) (c.getVert k), q.length ≤ D ∧
        ∀ z ∈ q.support, D ≤ Γ.dist (p.getVert m) z := by
    intro a ha h
    rcases h with h | h | h
    · subst h
      refine ⟨0, Nat.zero_le _, Walk.nil.copy rfl (by simp), by simp, fun z hz => hfar z ?_⟩
      simp only [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hz
      subst hz
      simp
    · subst h
      refine ⟨c.length, le_rfl, Walk.nil.copy rfl (by simp), by simp, fun z hz => hfar z ?_⟩
      simp only [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hz
      subst hz
      simp
    · obtain ⟨u, hu, hd⟩ := Nat.find_spec (hex a)
      have hd' : Γ.dist (p.getVert a) u ≤ D :=
        hd.trans (hmax a (Finset.mem_range.2 (by omega)))
      obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hu
      obtain ⟨q, hq⟩ := hΓ.exists_walk_length_eq_dist (p.getVert a) (c.getVert k)
      refine ⟨k, hk, q, by omega, fun z hz => ?_⟩
      have h1 : Γ.dist (p.getVert a) z ≤ D :=
        ((SimpleGraph.dist_le (q.takeUntil z hz)).trans (q.length_takeUntil_le_length hz)).trans (by omega)
      have h2 := hΓ.dist_triangle (u := p.getVert m) (v := z) (w := p.getVert a)
      rw [Γ.dist_comm (u := z)] at h2
      omega
  set a := m - 2 * D with hadef
  set b := min (m + 2 * D) p.length with hbdef
  have hmD : D ≤ p.length - m := by
    have := hfar y c.end_mem_support
    have e := hpp m p.length (by omega) le_rfl
    rw [Walk.getVert_length] at e
    omega
  obtain ⟨ka, hka, qa, hqa, hqa'⟩ := hend a (by omega) (by
    by_cases h : m ≤ 2 * D
    · left; omega
    · right; right; rw [Γ.dist_comm, hpp a m (by omega) (by omega)]; omega)
  obtain ⟨kb, hkb, qb, hqb, hqb'⟩ := hend b (by omega) (by
    by_cases h : p.length ≤ m + 2 * D
    · right; left; omega
    · right; right; rw [hpp m b (by omega) (by omega)]; omega)
  have hgap : Γ.dist (c.getVert ka) (c.getVert kb) ≤ 6 * D := by
    have h1 := SimpleGraph.dist_le qa
    have h2 := SimpleGraph.dist_le qb
    have h3 := hpp a b (by omega) (by omega)
    have h4 := hΓ.dist_triangle (u := c.getVert ka) (v := p.getVert a) (w := c.getVert kb)
    have h5 := hΓ.dist_triangle (u := p.getVert a) (v := p.getVert b) (w := c.getVert kb)
    rw [Γ.dist_comm (u := c.getVert ka) (v := p.getVert a)] at h4
    omega
  obtain ⟨mid, hmid, hmid'⟩ : ∃ mid : Γ.Walk (c.getVert kb) (c.getVert ka),
      mid.length ≤ 18 * D ∧ ∀ z ∈ mid.support, z ∈ c.support := by
    rcases le_total ka kb with h | h
    · have h1 := hc ka kb h hkb
      refine ⟨(((c.drop ka).take (kb - ka)).copy rfl
        (by rw [Walk.drop_getVert, Nat.add_sub_cancel' h])).reverse, by simp; omega, fun z hz => ?_⟩
      simp only [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz
      exact (c.isSubwalk_drop ka).support_subset (((c.drop ka).isSubwalk_take _).support_subset hz)
    · have h1 := hc kb ka h hka
      rw [Γ.dist_comm] at hgap
      refine ⟨((c.drop kb).take (ka - kb)).copy rfl
        (by rw [Walk.drop_getVert, Nat.add_sub_cancel' h]), by simp; omega, fun z hz => ?_⟩
      simp only [Walk.support_copy] at hz
      exact (c.isSubwalk_drop kb).support_subset (((c.drop kb).isSubwalk_take _).support_subset hz)
  let φ : V → ℝ := fun z => max 0 ((D : ℝ) - Γ.dist (p.getVert m) z)
  let g : V → ℝ := fun z => (Γ.dist x z : ℝ)
  have hzero : ∀ z, D ≤ Γ.dist (p.getVert m) z → φ z = 0 := fun z hz => by
    have : (D : ℝ) ≤ Γ.dist (p.getVert m) z := by exact_mod_cast hz
    simp [φ, this]
  have hφ : ∀ u v, Γ.Adj u v → |φ u - φ v| ≤ 1 := fun u v h => by
    refine le_trans (abs_max_sub_max_le_max _ _ _ _) (max_le (by simp) ?_)
    have := abs_dist_sub_dist_le_one hΓ (p.getVert m) u v h
    rw [abs_le] at this ⊢
    constructor <;> linarith [this.1, this.2]
  let pab := ((p.drop a).take (b - a)).copy rfl
    (show (p.drop a).getVert (b - a) = p.getVert b by
      rw [Walk.drop_getVert, Nat.add_sub_cancel' (by omega)])
  have hbound := abs_circulation_le_mul_length hΓ hD hφ
    (fun u v h => abs_dist_sub_dist_le_one hΓ x u v h) _ _
    (pab.append (qb.append (mid.append qa.reverse))) rfl
  have hlen : (pab.append (qb.append (mid.append qa.reverse))).length ≤ 24 * D := by
    simp only [pab, Walk.length_append, Walk.length_reverse, Walk.length_copy, Walk.take_length,
      Walk.drop_length]
    omega
  simp only [circulation_append] at hbound
  rw [circulation_eq_zero qb fun z hz => hzero z (hqb' z hz),
    circulation_eq_zero mid fun z hz => hzero z (hfar z (hmid' z hz)),
    circulation_eq_zero qa.reverse fun z hz => hzero z (hqa' z (by simpa using hz)),
    add_zero, add_zero, add_zero] at hbound
  have hsum : (D : ℝ) ^ 2 / 2 ≤ circulation φ g pab := by
    have e1 := le_circulation_take hΓ p hp (m := m) (D := D) a (by omega)
    have e2 := le_circulation_take hΓ p hp (m := m) (D := D) b (by omega)
    have e3 : circulation φ g (p.take b) = circulation φ g (p.take a) + circulation φ g pab := by
      rw [take_eq_take_append p (show a ≤ b by omega) (by omega), circulation_append]
    rw [← Finset.sum_range_add_sum_Ico _ (show a ≤ b by omega), e1] at e2
    have e4 : circulation φ g pab =
        ∑ t ∈ Finset.Ico a b, max 0 ((D : ℝ) - Γ.dist (p.getVert m) (p.getVert t)) := by
      linarith
    rw [e4]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico (show a ≤ m by omega) (show m + D ≤ b by omega))
      fun t _ _ => le_max_left _ _)
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have e6 : ∀ k : ℕ, (D : ℝ) * k - (k : ℝ) ^ 2 / 2 ≤ ∑ t ∈ Finset.range k, ((D : ℝ) - t) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        push_cast
        nlinarith
    refine (le_of_eq (by ring)).trans ((e6 D).trans (Finset.sum_le_sum fun t ht => ?_))
    rw [Finset.mem_range] at ht
    rw [hpp m (m + t) (by omega) (by omega)]
    simp
  have h1 : 2 * (ρ : ℝ) ^ 2 * ((pab.append (qb.append (mid.append qa.reverse))).length : ℕ) ≤
      2 * (ρ : ℝ) ^ 2 * (24 * D) := by
    gcongr
    exact_mod_cast hlen
  have h2 := le_abs_self (circulation φ g pab)
  rcases Nat.eq_zero_or_pos D with h0 | h0
  · omega
  have h3 : (D : ℝ) ≤ 96 * (ρ : ℝ) ^ 2 := by
    have : (0 : ℝ) < D := by exact_mod_cast h0
    nlinarith
  exact_mod_cast h3

/-- A graph in which every nonempty closed walk has a short subwalk that is not a geodesic has
centred triangles. -/
theorem exists_isCentredHyperbolic_of_dehn (hΓ : Γ.Connected) {ρ : ℕ}
    (hD : ∀ (v : V) (w : Γ.Walk v v), 0 < w.length → ∃ i j, i ≤ j ∧ j ≤ w.length ∧ j - i ≤ ρ ∧
      Γ.dist (w.getVert i) (w.getVert j) < j - i) :
    ∃ k : ℝ, Γ.IsCentredHyperbolic k := by
  set D := 96 * ρ ^ 2
  refine ⟨(D + 3 * (2 * D + 1) : ℕ), hΓ, fun x y z p q r hp hq hr => ?_⟩
  classical
  obtain ⟨z', hz', hmin⟩ := p.support.toFinset.exists_min_image (fun v => Γ.dist v z)
    ⟨x, by simp⟩
  simp only [List.mem_toFinset] at hz' hmin
  obtain ⟨s, hs⟩ := hΓ.exists_walk_length_eq_dist z' z
  -- from an end of `p` by `z'` to `z`
  have side : ∀ {u : V} (p₁ : Γ.Walk u z') (r₁ : Γ.Walk u z),
      p₁.length = Γ.dist u z' → r₁.length = Γ.dist u z → (∀ v ∈ p₁.support, v ∈ p.support) →
      ∃ v ∈ r₁.support, Γ.dist z' v ≤ D + 3 * (2 * D + 1) := by
    intro u p₁ r₁ hp₁ hr₁ hsub
    have key : ∀ a ∈ p₁.support, ∀ b ∈ s.support,
        Γ.dist a z' + Γ.dist z' b ≤ 3 * Γ.dist a b := by
      intro a ha b hb
      have h1 := hmin a (hsub a ha)
      have h2 := hΓ.dist_triangle (u := a) (v := b) (w := z)
      have h3 := hΓ.dist_triangle (u := a) (v := b) (w := z')
      obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hb
      have h4 : Γ.dist z' (s.getVert k) ≤ k := (SimpleGraph.dist_le (s.take k)).trans (by simp)
      have h5 : Γ.dist (s.getVert k) z ≤ s.length - k :=
        (SimpleGraph.dist_le (s.drop k)).trans (by simp)
      rw [Γ.dist_comm (u := s.getVert k) (v := z')] at h3
      omega
    have geo : ∀ {a b : V} (w : Γ.Walk a b), w.length = Γ.dist a b → ∀ i j, i ≤ j →
        j ≤ w.length → j - i ≤ Γ.dist (w.getVert i) (w.getVert j) := by
      intro a b w hw i j hij hj
      have h1 : Γ.dist a (w.getVert i) ≤ i := (SimpleGraph.dist_le (w.take i)).trans (by simp)
      have h2 : Γ.dist (w.getVert j) b ≤ w.length - j :=
        (SimpleGraph.dist_le (w.drop j)).trans (by simp)
      have h3 := hΓ.dist_triangle (u := a) (v := w.getVert i) (w := b)
      have h4 := hΓ.dist_triangle (u := w.getVert i) (v := w.getVert j) (w := b)
      omega
    have hc : ∀ i j, i ≤ j → j ≤ (p₁.append s).length →
        j - i ≤ 3 * Γ.dist ((p₁.append s).getVert i) ((p₁.append s).getVert j) := by
      intro i j hij hj
      rw [Walk.length_append] at hj
      simp only [Walk.getVert_append]
      split_ifs with h1 h2 h2
      · have := geo p₁ hp₁ i j hij h2.le
        omega
      · have h3 := key _ (p₁.getVert_mem_support i) _ (s.getVert_mem_support (j - p₁.length))
        have h4 := geo p₁ hp₁ i p₁.length h1.le le_rfl
        have h5 := geo s hs 0 (j - p₁.length) (Nat.zero_le _) (by omega)
        rw [Walk.getVert_length] at h4
        rw [Walk.getVert_zero] at h5
        omega
      · omega
      · have := geo s hs (i - p₁.length) (j - p₁.length) (by omega) (by omega)
        omega
    have hnear := exists_dist_le_of_dehn hΓ hD r₁ (p₁.append s) hr₁ hc
    have hex : ∃ i, r₁.length ≤ i ∨ ∃ b ∈ s.support, Γ.dist (r₁.getVert i) b ≤ D :=
      ⟨r₁.length, Or.inl le_rfl⟩
    have hfirst : ∃ b ∈ s.support, Γ.dist (r₁.getVert (Nat.find hex)) b ≤ D := by
      rcases Nat.find_spec hex with h | h
      · exact ⟨z, s.end_mem_support, by rw [Walk.getVert_of_length_le _ h]; simp⟩
      · exact h
    obtain ⟨b, hb, hbd⟩ := hfirst
    obtain ⟨a, ha, had⟩ : ∃ a ∈ p₁.support, Γ.dist (r₁.getVert (Nat.find hex)) a ≤ D + 1 := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
      · exact ⟨u, p₁.start_mem_support, by simp [h]⟩
      · have hlt := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
        simp only [not_or, not_exists, not_and, not_le] at hlt
        obtain ⟨a, ha, had⟩ := hnear _ (r₁.getVert_mem_support (Nat.find hex - 1))
        rw [Walk.mem_support_append_iff] at ha
        refine ⟨a, ha.resolve_right fun h' => absurd (hlt.2 a h') (by omega), ?_⟩
        have h1 := r₁.adj_getVert_succ hlt.1
        rw [Nat.sub_add_cancel h] at h1
        have h2 := hΓ.dist_triangle (u := r₁.getVert (Nat.find hex))
          (v := r₁.getVert (Nat.find hex - 1)) (w := a)
        rw [dist_eq_one_iff_adj.2 h1.symm] at h2
        omega
    refine ⟨_, r₁.getVert_mem_support (Nat.find hex), ?_⟩
    have h1 := key a ha b hb
    have h2 := hΓ.dist_triangle (u := a) (v := r₁.getVert (Nat.find hex)) (w := b)
    have h3 := hΓ.dist_triangle (u := z') (v := b) (w := r₁.getVert (Nat.find hex))
    rw [Γ.dist_comm (u := a) (v := r₁.getVert _)] at h2
    rw [Γ.dist_comm (u := b) (v := r₁.getVert _)] at h3
    omega
  obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hz'
  have hx : (p.take k).length = Γ.dist x (p.getVert k) ∧
      (p.drop k).length = Γ.dist (p.getVert k) y := by
    have h1 := SimpleGraph.dist_le (p.take k)
    have h2 := SimpleGraph.dist_le (p.drop k)
    have h3 := hΓ.dist_triangle (u := x) (v := p.getVert k) (w := y)
    simp only [Walk.take_length, Walk.drop_length] at h1 h2 ⊢
    omega
  obtain ⟨v, hv, hvd⟩ := side (p.take k) r.reverse hx.1
    (by rw [Walk.length_reverse, hr, Γ.dist_comm]) (fun v hv => (p.isSubwalk_take k).support_subset hv)
  obtain ⟨u, hu, hud⟩ := side (p.drop k).reverse q
    (by rw [Walk.length_reverse, hx.2, Γ.dist_comm]) hq
    (fun v hv => (p.isSubwalk_drop k).support_subset (by simpa using hv))
  exact ⟨p.getVert k, ⟨_, hz', by simp [-Nat.cast_add]⟩, ⟨u, hu, by exact_mod_cast hud⟩,
    ⟨v, by simpa using hv, by exact_mod_cast hvd⟩⟩

end SimpleGraph
