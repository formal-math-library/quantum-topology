import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Trees with at most one branch vertex

In a tree, seen from a vertex `c`, every other vertex has a unique neighbour nearer to `c`. If
no vertex other than `c` has three different neighbours, the tree consists of arms at `c`: each
other vertex is given by the neighbour of `c` on its arm and by its distance from `c`.

* `SmallNormGraph.IsBranch`: a vertex has three different neighbours.
* `SmallNormGraph.exists_parent`, `SmallNormGraph.parent_unique`: the nearer neighbour.
* `SmallNormGraph.exists_geodesic`: the vertices on the way from `c`.
* `SmallNormGraph.exists_spider`: the coordinates of a tree with at most one branch vertex.
-/

namespace SmallNormGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The vertex has three different neighbours. -/
def IsBranch (G : SimpleGraph V) (v : V) : Prop :=
  ∃ a b e, a ≠ b ∧ a ≠ e ∧ b ≠ e ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v e

/-- In a tree two neighbours of `v` that are nearer to `c` are equal. -/
theorem parent_unique (hG : G.IsTree) (c : V) {u u' v : V} (hu : G.Adj u v) (hu' : G.Adj u' v)
    (hd : G.dist c u + 1 = G.dist c v) (hd' : G.dist c u' + 1 = G.dist c v) : u = u' := by
  obtain ⟨p, -, hp'⟩ := hG.connected.exists_path_of_dist c u
  obtain ⟨q, -, hq'⟩ := hG.connected.exists_path_of_dist c u'
  have h1 : (p.concat hu).IsPath :=
    SimpleGraph.Walk.isPath_of_length_eq_dist _ (by rw [SimpleGraph.Walk.length_concat, hp', hd])
  have h2 : (q.concat hu').IsPath :=
    SimpleGraph.Walk.isPath_of_length_eq_dist _ (by rw [SimpleGraph.Walk.length_concat, hq', hd'])
  have h3 := (hG.existsUnique_path c v).unique h1 h2
  obtain ⟨h4, -⟩ := SimpleGraph.Walk.concat_inj h3
  exact h4

/-- In a connected graph a vertex other than `c` has a neighbour nearer to `c`. -/
theorem exists_parent (hG : G.Connected) {c v : V} (h : v ≠ c) :
    ∃ u, G.Adj u v ∧ G.dist c u + 1 = G.dist c v := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist c v
  have hpos : 0 < G.dist c v := hG.pos_dist_of_ne (Ne.symm h)
  have hnil : ¬ p.Nil := by
    rw [← SimpleGraph.Walk.length_eq_zero_iff]
    omega
  refine ⟨p.penultimate, p.adj_penultimate hnil, ?_⟩
  have h1 := SimpleGraph.dist_le p.dropLast
  have h2 : p.dropLast.length + 1 = p.length := by
    rw [← SimpleGraph.Walk.length_concat _ (p.adj_penultimate hnil),
      p.concat_dropLast (p.adj_penultimate hnil)]
  have h3 := (p.adj_penultimate hnil).diff_dist_adj (u := c)
  omega

/-- In a connected graph there is, from `c` to any vertex, a sequence of vertices at the
distances `0, 1, …` in which successive vertices are joined. -/
theorem exists_geodesic (hG : G.Connected) (c : V) {n : ℕ} :
    ∀ {v : V}, G.dist c v = n → ∃ p : ℕ → V, p 0 = c ∧ p n = v ∧
      (∀ i ≤ n, G.dist c (p i) = i) ∧ ∀ i < n, G.Adj (p i) (p (i + 1)) := by
  induction n with
  | zero =>
    intro v hv
    have : c = v := hG.dist_eq_zero_iff.1 hv
    exact ⟨fun _ => v, this.symm, rfl, fun i hi => by rw [hv]; omega, fun i hi => by omega⟩
  | succ n ih =>
    intro v hv
    have hvc : v ≠ c := fun h => by simp [h] at hv
    obtain ⟨u, hu, hud⟩ := exists_parent hG hvc
    obtain ⟨p, hp0, hpn, hpd, hpa⟩ := ih (v := u) (by omega)
    refine ⟨fun i => if i ≤ n then p i else v, by simpa using hp0, by simp, fun i hi => ?_,
      fun i hi => ?_⟩
    · dsimp only
      split_ifs with h
      · exact hpd i h
      · omega
    · dsimp only
      by_cases h : i + 1 ≤ n
      · rw [if_pos h, if_pos (by omega)]
        exact hpa i (by omega)
      · rw [if_neg h, if_pos (by omega), show i = n by omega, hpn]
        exact hu

/-- In a tree a branch vertex other than `c` has two different neighbours farther from `c`. -/
theorem exists_two_children (hG : G.IsTree) {c w : V} (hb : IsBranch G w) :
    ∃ e₁ e₂, e₁ ≠ e₂ ∧ G.Adj w e₁ ∧ G.Adj w e₂ ∧ G.dist c e₁ = G.dist c w + 1 ∧
      G.dist c e₂ = G.dist c w + 1 := by
  obtain ⟨a, b, e, hab, hae, hbe, ha, hb, he⟩ := hb
  rcases hG.dist_eq_dist_add_one_of_adj c ha with h1 | h1 <;>
    rcases hG.dist_eq_dist_add_one_of_adj c hb with h2 | h2 <;>
    rcases hG.dist_eq_dist_add_one_of_adj c he with h3 | h3
  all_goals first
    | exact ⟨a, b, hab, ha, hb, h1, h2⟩
    | exact ⟨a, e, hae, ha, he, h1, h3⟩
    | exact ⟨b, e, hbe, hb, he, h2, h3⟩
    | exact absurd (parent_unique hG c ha.symm hb.symm h1.symm h2.symm) hab
    | exact absurd (parent_unique hG c ha.symm he.symm h1.symm h3.symm) hae
    | exact absurd (parent_unique hG c hb.symm he.symm h2.symm h3.symm) hbe

/-- The adjacency of the coordinates of a tree with at most one branch vertex: `none` is joined
to the first vertex of each arm, and successive vertices of one arm are joined. -/
def SpiderAdj {ι : Type*} : Option (ι × ℕ) → Option (ι × ℕ) → Prop
  | none, none => False
  | none, some (_, k) => k = 1
  | some (_, k), none => k = 1
  | some (i, k), some (j, l) => i = j ∧ (k + 1 = l ∨ l + 1 = k)

/-- The coordinates of a tree with at most one branch vertex: `none` for the centre and, for any
other vertex, the arm and the distance from the centre. -/
structure Spider (G : SimpleGraph V) {ι : Type*} (c : V) (a : ι → V)
    (κ : V → Option (ι × ℕ)) : Prop where
  /-- Different vertices have different coordinates. -/
  inj : Function.Injective κ
  /-- The centre has the coordinate `none`. -/
  center : κ c = none
  /-- The first vertex of an arm. -/
  first : ∀ i, κ (a i) = some (i, 1)
  /-- Positions on an arm are positive. -/
  pos : ∀ v i k, κ v = some (i, k) → 1 ≤ k
  /-- Adjacency is read on the coordinates. -/
  adj : ∀ v w, G.Adj v w ↔ SpiderAdj (κ v) (κ w)
  /-- An arm has a vertex at each positive position below an occupied one. -/
  down : ∀ v i k, κ v = some (i, k) → ∀ l, 1 ≤ l → l ≤ k → ∃ w, κ w = some (i, l)

/-- **Trees with at most one branch vertex.** Let `a` list without repetition the neighbours of
`c` in a tree in which no other vertex has three different neighbours. Then there are
coordinates that make the tree a spider with centre `c` and arms beginning at the `a i`. -/
theorem exists_spider (hG : G.IsTree) {ι : Type*} (c : V) (a : ι → V) (ha : Function.Injective a)
    (hcover : ∀ v, G.Adj c v ↔ ∃ i, v = a i) (hnb : ∀ v, v ≠ c → ¬ IsBranch G v) :
    ∃ κ : V → Option (ι × ℕ), Spider G c a κ := by
  classical
  set d := fun v => G.dist c v with hd
  have hconn := hG.connected
  have hpar : ∀ v, ∃ u, v ≠ c → G.Adj u v ∧ d u + 1 = d v := fun v => by
    by_cases h : v = c
    · exact ⟨v, fun h' => absurd h h'⟩
    · obtain ⟨u, hu⟩ := exists_parent hconn h
      exact ⟨u, fun _ => hu⟩
  choose π hπ using hpar
  have d0 : ∀ v, d v = 0 → v = c := fun v h => (hconn.dist_eq_zero_iff.1 h).symm
  have dc : d c = 0 := SimpleGraph.dist_self
  have hne : ∀ v, 1 ≤ d v → v ≠ c := fun v h h' => by rw [h', dc] at h; omega
  have hiter : ∀ n v, n ≤ d v → d (π^[n] v) + n = d v := by
    intro n
    induction n with
    | zero => intro v _; rfl
    | succ n ih =>
      intro v h
      have hv := hne v (by omega)
      have h1 := (hπ v hv).2
      rw [Function.iterate_succ_apply]
      have := ih (π v) (by omega)
      omega
  set anc : V → V := fun v => π^[d v - 1] v with hanc
  have anc_step : ∀ v, 2 ≤ d v → anc (π v) = anc v := fun v h => by
    have h1 := (hπ v (hne v (by omega))).2
    simp only [hanc]
    rw [show d v - 1 = (d (π v) - 1) + 1 by omega, Function.iterate_succ_apply]
  have anc_adj : ∀ v, v ≠ c → G.Adj c (anc v) := fun v hv => by
    have h1 : 1 ≤ d v := Nat.pos_of_ne_zero fun h => hv (d0 v h)
    have h2 : d (anc v) = 1 := by
      have := hiter (d v - 1) v (by omega)
      simp only [hanc]
      omega
    obtain ⟨h3, h4⟩ := hπ (anc v) (hne _ (by omega))
    rwa [d0 (π (anc v)) (by omega)] at h3
  have child_unique : ∀ u v w, u ≠ c → G.Adj u v → G.Adj u w → d v = d u + 1 → d w = d u + 1 →
      v = w := by
    intro u v w hu hv hw hdv hdw
    by_contra hvw
    obtain ⟨h1, h2⟩ := hπ u hu
    refine hnb u hu ⟨π u, v, w, fun h => ?_, fun h => ?_, hvw, h1.symm, hv, hw⟩
    · rw [h] at h2; omega
    · rw [h] at h2; omega
  have key_inj : ∀ n v w, d v = n → d w = n → 1 ≤ n → anc v = anc w → v = w := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro v w hv hw _ h
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        simpa [hanc, hv, hw] using h
      · obtain ⟨hv1, hv2⟩ := hπ v (hne v (by omega))
        obtain ⟨hw1, hw2⟩ := hπ w (hne w (by omega))
        have h1 : π v = π w := ih _ _ (by omega) (by omega) hn
          (by rw [anc_step v (by omega), anc_step w (by omega), h])
        exact child_unique (π v) v w (hne _ (by omega)) hv1 (h1 ▸ hw1) (by omega)
          (by rw [h1]; omega)
  have hex : ∀ v, v ≠ c → ∃ i, anc v = a i := fun v hv => (hcover _).1 (anc_adj v hv)
  let κ : V → Option (ι × ℕ) :=
    fun v => if h : v = c then none else some ((hex v h).choose, d v)
  have κs : ∀ v, v ≠ c → ∀ i, anc v = a i → κ v = some (i, d v) := fun v hv i hi => by
    simp only [κ, dif_neg hv]
    rw [ha ((hex v hv).choose_spec.symm.trans hi)]
  have κn : ∀ v i k, κ v = some (i, k) → v ≠ c ∧ anc v = a i ∧ d v = k := fun v i k h => by
    by_cases hv : v = c
    · simp [κ, dif_pos hv] at h
    · simp only [κ, dif_neg hv, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨hv, h.1 ▸ (hex v hv).choose_spec, h.2⟩
  have κc : κ c = none := dif_pos rfl
  have first : ∀ i, κ (a i) = some (i, 1) := fun i => by
    have h1 : G.Adj c (a i) := (hcover _).2 ⟨i, rfl⟩
    have h2 : d (a i) = 1 := SimpleGraph.dist_eq_one_iff_adj.2 h1
    rw [κs (a i) h1.ne' i (by simp [hanc, h2]), h2]
  refine ⟨κ, ⟨fun v w h => ?_, κc, first, fun v i k h => ?_, fun v w => ?_,
    fun v i k h l hl hlk => ?_⟩⟩
  · by_cases hv : v = c <;> by_cases hw : w = c
    · rw [hv, hw]
    · simp [κ, hv, hw] at h
    · simp [κ, hv, hw] at h
    · obtain ⟨i, hi⟩ := hex w hw
      rw [κs w hw i hi] at h
      obtain ⟨-, h1, h2⟩ := κn v i _ h
      exact key_inj _ v w h2 rfl (Nat.pos_of_ne_zero fun h => hw (d0 w h)) (h1.trans hi.symm)
  · obtain ⟨hv, -, rfl⟩ := κn v i k h
    exact Nat.pos_of_ne_zero fun h => hv (d0 v h)
  · by_cases hv : v = c <;> by_cases hw : w = c
    · subst hv hw
      simp [κc, SpiderAdj]
    · obtain ⟨i, hi⟩ := hex w hw
      subst hv
      rw [κs w hw i hi, κc]
      exact SimpleGraph.dist_eq_one_iff_adj.symm
    · obtain ⟨i, hi⟩ := hex v hv
      subst hw
      rw [κs v hv i hi, κc, G.adj_comm]
      exact SimpleGraph.dist_eq_one_iff_adj.symm
    · obtain ⟨i, hi⟩ := hex v hv
      obtain ⟨j, hj⟩ := hex w hw
      rw [κs v hv i hi, κs w hw j hj]
      have hvpos : 1 ≤ d v := Nat.pos_of_ne_zero fun h => hv (d0 v h)
      have hwpos : 1 ≤ d w := Nat.pos_of_ne_zero fun h => hw (d0 w h)
      constructor
      · intro h
        rcases hG.dist_eq_dist_add_one_of_adj c h with h1 | h1
        · have h2 := parent_unique hG c h.symm (hπ v hv).1 h1.symm (hπ v hv).2
          refine ⟨ha (hi.symm.trans (?_ : anc v = a j)), .inr h1.symm⟩
          rw [← anc_step v (by have := (hπ v hv).2; simp only [hd] at *; omega), ← h2, hj]
        · have h2 := parent_unique hG c h (hπ w hw).1 h1.symm (hπ w hw).2
          refine ⟨ha (hi.symm.trans (?_ : anc v = a j)), .inl h1.symm⟩
          rw [h2, anc_step w (by simp only [hd] at *; omega), hj]
      · rintro ⟨rfl, h⟩
        rcases h with h | h
        · have h2 : π w = v := key_inj _ (π w) v (by have := (hπ w hw).2; omega) rfl hvpos
            (by rw [anc_step w (by omega), hj, hi])
          exact h2 ▸ (hπ w hw).1
        · have h2 : π v = w := key_inj _ (π v) w (by have := (hπ v hv).2; omega) rfl hwpos
            (by rw [anc_step v (by omega), hj, hi])
          exact (h2 ▸ (hπ v hv).1).symm
  · obtain ⟨hv, hai, rfl⟩ := κn v i k h
    have hit := hiter (d v - l) v (by omega)
    refine ⟨π^[d v - l] v, ?_⟩
    rw [κs _ (hne _ (by omega)) i ?_, show d (π^[d v - l] v) = l by omega]
    rw [← hai]
    simp only [hanc]
    rw [show d (π^[d v - l] v) = l by omega, ← Function.iterate_add_apply,
      show l - 1 + (d v - l) = d v - 1 by omega]

end SmallNormGraph
