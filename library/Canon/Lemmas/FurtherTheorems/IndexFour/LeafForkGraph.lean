import Canon.Lemmas.SmallIndexSubfactors.Obstructions.Stability.Propagation
import Canon.Lemmas.Subfactor.Gap.ChainSucc
import Canon.Lemmas.Subfactor.Gap.ChainWeight

/-!
# The graphs of norm two that fork

Let a weighted graded graph with eigenvalue two be a chain up to the depth `n`, let the squares of
the numbers of edges from its end to the vertices of depth `n` add up to `2`, and let it have at
most one vertex of depth `n + 1`. Then one of its two branches is a leaf and the other one goes on
as a line, except that for `n = 2` the line may fork again, and then the graph ends. So the graph is
stable at every depth from `n` on, if it does not end for `n = 2`. It is also stable if it forks at
the depth three into two branches of the same weight.

## Main results

* `FurtherTheorems.IndexFour.isStableDepth_of_fork`: stability for a fork with a leaf.
* `FurtherTheorems.IndexFour.isStableDepth_of_wt_eq`: stability for two branches of the same weight.
-/

open Subfactor.Gap SmallIndexSubfactors

namespace FurtherTheorems.IndexFour

variable {V : Type*} {G : WGraph V}

/-- The weights along a chain of a graph with eigenvalue two. -/
theorem wt_chain_eq (h : G.IsGraded 2) {n : ℕ} {c : ℕ → V} (hc : G.IsChainOf n c) {k : ℕ}
    (hk : k < n) : G.wt (c k) = k + 1 := by
  rw [h.wt_chain_eq_cheb hc k hk]
  clear hk
  induction k using Nat.twoStepInduction with
  | zero => simp [GapArithmetic.cheb_zero]
  | one => rw [GapArithmetic.cheb_one]; norm_num
  | more k ih1 ih2 => rw [GapArithmetic.cheb_add_two, ih1, ih2]; push_cast; ring

/-- Above a vertex that is the only one of its depth and whose upper neighbours have a total weight
below two, or of two with one of them heavier than one, there is at most one vertex, joined by
one edge. -/
theorem eq_of_up_le (h : G.IsGraded 2) {v : V} (hv : ∀ u, G.depth u = G.depth v → u = v)
    (hup : G.up v < 2 ∨ G.up v = 2 ∧ ∃ s, G.depth s = G.depth v + 1 ∧ 1 < G.wt s) {s : V}
    (hs : G.depth s = G.depth v + 1) :
    (∀ s', G.depth s' = G.depth v + 1 → s' = s) ∧ G.adj v s = 1 ∧ G.wt s = G.up v := by
  classical
  have hadj : ∀ s, G.depth s = G.depth v + 1 → G.adj v s ≠ 0 := fun s hs => by
    obtain ⟨u, hu, hus⟩ := h.exists_parent s (by omega)
    rwa [← hv u (by omega)]
  have hpair : ∀ s s', G.depth s = G.depth v + 1 → G.depth s' = G.depth v + 1 → s ≠ s' →
      G.wt s + G.wt s' ≤ G.up v := fun s s' hs hs' hne => by
    have := h.sum_le_up v {s, s'} fun y hy => by
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ⟨hs, hadj _ hs⟩
      · rw [Finset.mem_singleton.1 hy]; exact ⟨hs', hadj _ hs'⟩
    rwa [Finset.sum_pair hne] at this
  have huniq : ∀ s', G.depth s' = G.depth v + 1 → s' = s := by
    intro s' hs'
    by_contra hne
    rcases hup with hup | ⟨hup, s₀, hs₀, hw⟩
    · linarith [hpair _ _ hs' hs hne, h.one_le_wt s, h.one_le_wt s']
    · by_cases h0 : s₀ = s
      · subst h0
        linarith [hpair _ _ hs' hs hne, h.one_le_wt s']
      · linarith [hpair _ _ hs₀ hs h0, h.one_le_wt s]
  have hlevel : G.level (G.depth v + 1) = {s} := by
    ext w
    rw [h.mem_level, Finset.mem_singleton]
    exact ⟨huniq w, fun hw => hw ▸ hs⟩
  have hsum : G.up v = G.adj v s * G.wt s := by rw [WGraph.up, hlevel, Finset.sum_singleton]
  have hone : G.adj v s = 1 := by
    by_contra hne
    have h2 : (2 : ℝ) ≤ G.adj v s := by
      have := hadj s hs
      exact_mod_cast (show 2 ≤ G.adj v s by omega)
    have h1 := h.one_le_wt s
    rcases hup with hup | ⟨hup, s₀, hs₀, hw⟩
    · nlinarith
    · rw [huniq s₀ hs₀] at hw
      nlinarith
  exact ⟨huniq, hone, by rw [hsum, hone, Nat.cast_one, one_mul]⟩

/-- If the squares of the numbers of edges from the end of a chain to the next depth add up to two,
the graph forks there. -/
theorem exists_isFork {d : ℝ} (h : G.IsGraded d) {n : ℕ} {c : ℕ → V} (hc : G.IsChainOf (n + 2) c)
    (hsum : ∑ w ∈ G.level (n + 2), G.adj (c (n + 1)) w ^ 2 = 2) : ∃ P Q, G.IsFork n c P Q := by
  classical
  have hone : ∀ w ∈ G.level (n + 2), 1 ≤ G.adj (c (n + 1)) w ^ 2 := fun w hw =>
    Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (h.adj_chain_top_ne_zero hc (h.mem_level.1 hw)))
  have hcard : (G.level (n + 2)).card = 2 := by
    have h1 := Finset.card_nsmul_le_sum _ _ 1 hone
    rw [smul_eq_mul, mul_one, hsum] at h1
    interval_cases hk : (G.level (n + 2)).card
    · rw [Finset.card_eq_zero.1 hk, Finset.sum_empty] at hsum
      omega
    · obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hk
      rw [hw, Finset.sum_singleton] at hsum
      have : G.adj (c (n + 1)) w ≤ 1 ∨ 2 ≤ G.adj (c (n + 1)) w := by omega
      rcases this with h2 | h2 <;> nlinarith
    · rfl
  obtain ⟨P, Q, hPQ, hl⟩ := Finset.card_eq_two.1 hcard
  have hP := hone P (by simp [hl])
  have hQ := hone Q (by simp [hl])
  rw [hl, Finset.sum_pair hPQ] at hsum
  exact ⟨P, Q, hc, hPQ, fun w => by
    rw [← h.mem_level, hl, Finset.mem_insert, Finset.mem_singleton],
    (Nat.pow_eq_one.1 (by omega)).resolve_right two_ne_zero,
    (Nat.pow_eq_one.1 (by omega)).resolve_right two_ne_zero⟩

/-- The depth of a fork consists of its two branches. -/
theorem level_eq_of_isFork {d : ℝ} [DecidableEq V] (h : G.IsGraded d) {n : ℕ} {c : ℕ → V} {P Q : V}
    (hf : G.IsFork n c P Q) : G.level (n + 2) = {P, Q} := by
  ext w
  rw [h.mem_level, Finset.mem_insert, Finset.mem_singleton, hf.depth_iff]

/-- The weights of the two branches of a fork, and those above them. -/
theorem wt_add_wt_of_isFork (h : G.IsGraded 2) {n : ℕ} {c : ℕ → V} {P Q : V}
    (hf : G.IsFork n c P Q) : G.wt P + G.wt Q = n + 3 ∧ G.up P = 2 * G.wt P - (n + 2) ∧
      G.up Q = 2 * G.wt Q - (n + 2) := by
  classical
  have w0 := wt_chain_eq h hf.chain (k := n) (by omega)
  have w1 := wt_chain_eq h hf.chain (k := n + 1) (by omega)
  have e1 := h.up_chain_top hf.chain
  rw [WGraph.up, (hf.chain.1 (n + 1) (by omega)).1, level_eq_of_isFork h hf,
    Finset.sum_pair hf.ne, hf.adj_left, hf.adj_right, w0, w1] at e1
  have e2 : ∀ R, G.depth R = n + 2 → G.adj (c (n + 1)) R = 1 →
      G.up R = 2 * G.wt R - (n + 2) := fun R hR hR1 => by
    have := h.up_add_sum_level (k := n + 1) hR
    rw [h.level_eq_of_isChainOf hf.chain (by omega), Finset.sum_singleton, h.adj_comm, hR1,
      w1] at this
    push_cast at this
    linarith
  push_cast at e1
  exact ⟨by linarith, e2 P hf.depth_left hf.adj_left, e2 Q hf.depth_right hf.adj_right⟩

/-- **The fork.** At most one vertex above a fork of two single edges is joined to one of the two
branches, by one edge, and has weight two. -/
theorem exists_fork (h : G.IsGraded 2) {n : ℕ} {c : ℕ → V} (hc : G.IsChainOf (n + 2) c)
    (hsum : ∑ w ∈ G.level (n + 2), G.adj (c (n + 1)) w ^ 2 = 2)
    (hsub : ∀ v w, G.depth v = n + 3 → G.depth w = n + 3 → v = w) :
    ∃ P Q t, G.IsFork n c P Q ∧ G.depth t = n + 3 ∧ G.adj P t = 1 ∧ G.adj Q t = 0 ∧
      G.wt t = 2 ∧ G.wt P = (n + 4) / 2 := by
  classical
  obtain ⟨P, Q, hf⟩ := exists_isFork h hc hsum
  have hl := level_eq_of_isFork h hf
  have hPQ := hf.ne
  obtain ⟨e1, eP, eQ⟩ := wt_add_wt_of_isFork h hf
  obtain ⟨t, ht⟩ : ∃ t, G.depth t = n + 3 := by
    by_contra hcon
    push Not at hcon
    have h0 : ∀ R, G.depth R = n + 2 → G.up R = 0 := fun R hR =>
      (h.up_eq_zero_iff R).2 fun y hy => absurd (hy.trans (by rw [hR])) (hcon y)
    rw [h0 P hf.depth_left] at eP
    rw [h0 Q hf.depth_right] at eQ
    linarith
  have hlt : G.level (n + 3) = {t} := by
    ext w
    rw [h.mem_level, Finset.mem_singleton]
    exact ⟨fun hw => hsub w t hw ht, fun hw => hw ▸ ht⟩
  have e3 : ∀ R, G.depth R = n + 2 → G.up R = G.adj R t * G.wt t := fun R hR => by
    rw [WGraph.up, hR, hlt, Finset.sum_singleton]
  rw [e3 P hf.depth_left] at eP
  rw [e3 Q hf.depth_right] at eQ
  have et := h.up_add_sum_level (k := n + 2) ht
  rw [hl, Finset.sum_pair hPQ, h.adj_comm t P, h.adj_comm t Q] at et
  have ht1 := h.one_le_wt t
  have hut := h.up_nonneg t
  have hab : ((G.adj P t + G.adj Q t : ℕ) : ℝ) * G.wt t = 2 := by push_cast; linarith
  have hle : G.adj P t + G.adj Q t ≤ 2 := by
    have : ((G.adj P t + G.adj Q t : ℕ) : ℝ) ≤ 2 := by nlinarith
    exact_mod_cast this
  have key : ∀ a b : ℕ, a + b ≤ 2 → ((a + b : ℕ) : ℝ) * G.wt t = 2 →
      a * G.wt t = 2 * G.wt P - (n + 2) → b * G.wt t = 2 * G.wt Q - (n + 2) →
      a * G.wt P + b * G.wt Q ≤ 2 * G.wt t → a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 1 := by
    intro a b hle hab hP hQ hlt
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have ha : a ≤ 2 := by omega
    have hb : b ≤ 2 := by omega
    interval_cases a <;> interval_cases b <;> first
      | exact .inl ⟨rfl, rfl⟩
      | exact .inr ⟨rfl, rfl⟩
      | exact absurd hle (by decide)
      | (exfalso; push_cast at hab hP hQ hlt; nlinarith)
  rcases key _ _ hle hab eP eQ (by linarith) with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb] at hab
    rw [ha] at eP
    norm_num at hab eP
    exact ⟨P, Q, t, hf, ht, ha, hb, hab, by linarith⟩
  · rw [ha, hb] at hab
    rw [hb] at eQ
    norm_num at hab eQ
    exact ⟨Q, P, t, hf.symm, ht, hb, ha, hab, by linarith⟩

/-- **Stability.** Above a fork of two single edges with at most one vertex at the next depth, the
graph is a line, unless the fork has depth two and the graph ends. -/
theorem isStableDepth_of_fork (h : G.IsGraded 2) {n : ℕ} {c : ℕ → V} (hc : G.IsChainOf (n + 2) c)
    (hsum : ∑ w ∈ G.level (n + 2), G.adj (c (n + 1)) w ^ 2 = 2)
    (hsub : ∀ v w, G.depth v = n + 3 → G.depth w = n + 3 → v = w)
    (hinf : n = 0 → ∀ k, ∃ v, G.depth v = k) {k : ℕ} (hk : n + 2 ≤ k) : IsStableDepth G k := by
  classical
  obtain ⟨P, Q, t, hf, ht, hP, hQ, wt, wP⟩ := exists_fork h hc hsum hsub
  -- the vertices above the fork
  have line : ∀ k, n + 3 ≤ k → ∀ v, G.depth v = k → (∀ u, G.depth u = k → u = v) ∧
      G.up v = G.wt v - n / 2 ∧ G.wt v ≤ 2 ∧ (n = 0 → G.wt v = 2) ∧
      (n + 4 ≤ k → ∀ u, G.depth u + 1 = k → G.adj u v = 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro v hv
      obtain rfl := hsub v t hv ht
      refine ⟨fun u hu => hsub u v hu ht, ?_, wt.le, fun _ => wt, fun h => absurd h (by omega)⟩
      have e := h.up_add_sum_level (k := n + 2) ht
      rw [level_eq_of_isFork h hf, Finset.sum_pair hf.ne, h.adj_comm v P, h.adj_comm v Q, hP, hQ,
        wt, wP] at e
      push_cast at e
      rw [wt]
      linarith
    | succ k hk ih =>
      intro s hs
      obtain ⟨v, hv, hvs⟩ := h.exists_parent s (by omega)
      have hv' : G.depth v = k := by omega
      obtain ⟨huniq, hup, hw, hw0, -⟩ := ih v hv'
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hcase : G.up v < 2 ∨ G.up v = 2 ∧ ∃ s, G.depth s = G.depth v + 1 ∧ 1 < G.wt s := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · obtain ⟨r, hr⟩ := hinf rfl (k + 2)
          obtain ⟨s₀, hs₀, hsr⟩ := h.exists_parent r (by omega)
          obtain ⟨u, hu, hus⟩ := h.exists_parent s₀ (by omega)
          rw [huniq u (by omega)] at hus
          have e := h.sum_adj_mul_wt_le s₀ {v, r}
          rw [Finset.sum_pair (fun hvr => by rw [hvr] at hv'; omega), h.adj_comm s₀ v, hw0 rfl] at e
          have a1 : (1 : ℝ) ≤ G.adj v s₀ := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hus)
          have a2 : (1 : ℝ) ≤ G.adj s₀ r := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hsr)
          exact .inr ⟨by rw [hup, hw0 rfl]; simp, s₀, by omega, by nlinarith [h.one_le_wt r]⟩
        · refine .inl ?_
          have : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
          linarith
      obtain ⟨h1, h2, h3⟩ := eq_of_up_le h (fun u hu => huniq u (hu.trans hv')) hcase
        (hs.trans (by rw [hv']))
      have hl : G.level k = {v} := by
        ext w
        rw [h.mem_level, Finset.mem_singleton]
        exact ⟨huniq w, fun hw => hw ▸ hv'⟩
      have e := h.up_add_sum_level (k := k) hs
      rw [hl, Finset.sum_singleton, h.adj_comm, h2, Nat.cast_one, one_mul] at e
      refine ⟨fun u hu => h1 u (hu.trans (by rw [hv'])), by linarith, by linarith, fun h0 => ?_,
        fun _ u hu => by rw [huniq u (by omega), h2]⟩
      rw [h3, hup, hw0 h0, h0]
      simp
  intro v v' w w' hv hv' hw hw' h1 h2
  rcases Nat.eq_or_lt_of_le hk with rfl | hk'
  · obtain rfl := hsub w t hw ht
    obtain rfl := hsub w' w hw' ht
    have key : ∀ v, G.depth v = n + 2 → G.adj v w' ≠ 0 → v = P := fun v hv hvw =>
      ((hf.depth_iff v).1 hv).resolve_right fun hv => hvw (by rw [hv, hQ])
    rw [key v hv h1, key v' hv' h2, hP]
    simp
  · obtain ⟨huniq, -⟩ := line k hk' v hv
    obtain ⟨huniq', -, -, -, hadj⟩ := line (k + 1) (by omega) w hw
    exact ⟨iff_of_true (huniq v' hv').symm (huniq' w' hw').symm, hadj (by omega) v (by omega)⟩

/-- **Two branches of the same weight.** A fork of depth three into two branches of the same weight
has one leaf above each of them, so the graph is stable from there on. -/
theorem isStableDepth_of_wt_eq (h : G.IsGraded 2) {c : ℕ → V} {P Q : V} (hf : G.IsFork 1 c P Q)
    (hw : G.wt P = G.wt Q) : (∃ t, G.depth t = 4) ∧ ∀ k, 3 ≤ k → IsStableDepth G k := by
  classical
  obtain ⟨e1, eP, eQ⟩ := wt_add_wt_of_isFork h hf
  norm_num at e1 eP eQ
  have hwt : ∀ R, G.depth R = 3 → G.wt R = 2 ∧ G.up R = 1 := fun R hR => by
    rcases (hf.depth_iff R).1 hR with rfl | rfl <;> constructor <;> linarith
  -- the vertices of depth four
  have hfour : ∀ t, G.depth t = 4 → G.up t = 0 ∧ ∀ R, G.depth R = 3 → G.adj R t ≠ 0 →
      G.adj R t = 1 ∧ ∀ R', G.depth R' = 3 → G.adj R' t ≠ 0 → R' = R := by
    intro t ht
    have et := h.up_add_sum_level (k := 3) ht
    have h1 := h.one_le_wt t
    have h0 := h.up_nonneg t
    have hle : ∀ R, G.depth R = 3 → G.adj R t ≠ 0 → G.adj R t * G.wt t ≤ 1 := fun R hR hRt => by
      have e := Finset.single_le_sum (f := fun w => (G.adj R w : ℝ) * G.wt w)
        (fun w _ => mul_nonneg (Nat.cast_nonneg _) (h.wt_pos w).le)
        (h.mem_level.2 (show G.depth t = G.depth R + 1 by omega))
      exact e.trans_eq (hwt R hR).2
    obtain ⟨R, hR, hRt⟩ := h.exists_parent t (by omega)
    have hR3 : G.depth R = 3 := by omega
    have hwt1 : G.wt t = 1 := by
      have e := hle R hR3 hRt
      have : (1 : ℝ) ≤ G.adj R t := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hRt)
      nlinarith
    have hadj : ∀ R, G.depth R = 3 → G.adj R t ≠ 0 → G.adj R t = 1 := fun R hR hRt => by
      have e := hle R hR hRt
      rw [hwt1, mul_one] at e
      have e' : G.adj R t ≤ 1 := by exact_mod_cast e
      omega
    have hsum : ∀ F : Finset V, (∀ R ∈ F, G.depth R = 3 ∧ G.adj R t ≠ 0) →
        G.up t + 2 * F.card ≤ 2 := fun F hF => by
      have e := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z => (G.adj t z : ℝ) * G.wt z)
        (s := F) (t := G.level 3) (fun R hR => h.mem_level.2 (hF R hR).1)
        fun w _ _ => mul_nonneg (Nat.cast_nonneg _) (h.wt_pos w).le
      rw [Finset.sum_congr rfl fun R hR => by
        rw [h.adj_comm, hadj R (hF R hR).1 (hF R hR).2, (hwt R (hF R hR).1).1, Nat.cast_one,
          one_mul], Finset.sum_const, nsmul_eq_mul] at e
      linarith
    have hup := hsum {R} fun R' hR' => by
      rw [Finset.mem_singleton] at hR'
      exact hR' ▸ ⟨hR3, hRt⟩
    rw [Finset.card_singleton, Nat.cast_one] at hup
    refine ⟨by linarith, fun R hR hRt => ⟨hadj R hR hRt, fun R' hR' hRt' => ?_⟩⟩
    by_contra hne
    have e := hsum {R', R} fun S hS => by
      rcases Finset.mem_insert.1 hS with rfl | hS
      · exact ⟨hR', hRt'⟩
      · exact Finset.mem_singleton.1 hS ▸ ⟨hR, hRt⟩
    rw [Finset.card_pair hne] at e
    norm_num at e
    linarith
  have hfive : ∀ k, 5 ≤ k → ∀ t, G.depth t ≠ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro t ht
      obtain ⟨s, hs, hst⟩ := h.exists_parent t (by omega)
      exact hst ((h.up_eq_zero_iff s).1 (hfour s (by omega)).1 t (by omega))
    | succ k _ ih =>
      intro t ht
      obtain ⟨s, hs, -⟩ := h.exists_parent t (by omega)
      exact ih s (by omega)
  refine ⟨?_, fun k hk v v' w w' hv hv' hw hw' h1 h2 => ?_⟩
  · by_contra hcon
    push Not at hcon
    have := (h.up_eq_zero_iff P).2 fun y hy => absurd (hy.trans (by rw [hf.depth_left])) (hcon y)
    linarith [(hwt P hf.depth_left).2]
  · rcases Nat.eq_or_lt_of_le hk with rfl | hk'
    · obtain ⟨hadj, huniq⟩ := (hfour w hw).2 v hv h1
      refine ⟨⟨?_, ?_⟩, hadj⟩
      · rintro rfl
        by_contra hne
        have e := h.sum_le_up v {w, w'} fun y hy => by
          rcases Finset.mem_insert.1 hy with rfl | hy
          · exact ⟨by omega, h1⟩
          · exact Finset.mem_singleton.1 hy ▸ ⟨by omega, h2⟩
        rw [Finset.sum_pair hne, (hwt v hv).2] at e
        linarith [h.one_le_wt w, h.one_le_wt w']
      · rintro rfl
        exact (huniq v' hv' h2).symm
    · exact absurd hw (hfive (k + 1) (by omega) w)

end FurtherTheorems.IndexFour
