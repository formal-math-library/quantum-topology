import Canon.Lemmas.Geometry.Hyperbolic.Graph.Centred

/-!
# Hyperbolicity from slim path families

A curve graph `CG` sits beside an arc graph `A` through a relation "misses" and a retraction.
If the arcs carry, for each pair, a finite family of vertices forming slim, centred triangles and
stable under passing to subpaths, then `CG` has `17`-centred geodesic triangles. This is the
combinatorial part of the hyperbolicity argument of Hensel, Przytycki and Webb.
-/

namespace SimpleGraph

variable {V W : Type*} {P : V → V → Set V}

/-- Splitting a chain of at most `2 ^ L` steps: a member of the family of the two ends is within
`L` of a member of the family of two consecutive points. -/
theorem exists_mem_family_dist_le {D : V → V → ℕ} (hself : ∀ u, D u u = 0)
    (htriangle : ∀ u v w, D u w ≤ D u v + D v w)
    (htri : ∀ a b d, ∀ f ∈ P a b, ∃ g ∈ P a d ∪ P d b, D f g ≤ 1) :
    ∀ (L n : ℕ) (y : ℕ → V), 0 < n → n ≤ 2 ^ L → ∀ f ∈ P (y 0) (y n),
      ∃ i < n, ∃ g ∈ P (y i) (y (i + 1)), D f g ≤ L := by
  intro L
  induction L with
  | zero =>
    intro n y hn hn' f hf
    obtain rfl : n = 1 := by simp at hn'; omega
    exact ⟨0, one_pos, f, hf, (hself f).le⟩
  | succ L ih =>
    intro n y hn hn' f hf
    rcases le_or_gt n (2 ^ L) with h | h
    · obtain ⟨i, hi, g, hg, hfg⟩ := ih n y hn h f hf
      exact ⟨i, hi, g, hg, hfg.trans (L.le_succ)⟩
    · obtain ⟨g, hg, hfg⟩ := htri _ _ (y (2 ^ L)) f hf
      rcases hg with hg | hg
      · obtain ⟨i, hi, e, he, hge⟩ := ih (2 ^ L) y (by positivity) le_rfl g hg
        exact ⟨i, by omega, e, he, by linarith [htriangle f g e]⟩
      · have hpow : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by ring
        obtain ⟨i, hi, e, he, hge⟩ := ih (n - 2 ^ L) (fun t => y (2 ^ L + t)) (by omega)
          (by omega) g (by simpa [Nat.add_sub_cancel' h.le] using hg)
        exact ⟨2 ^ L + i, by omega, e, by simpa [add_assoc] using he,
          by linarith [htriangle f g e]⟩

/-- The arithmetic of the chain estimate. -/
theorem fourteen_mul_le_two_pow : ∀ d : ℕ, 14 * (d + 9) ≤ 2 ^ (d + 7)
  | 0 => by norm_num
  | d + 1 => by
    have := fourteen_mul_le_two_pow d
    rw [show d + 1 + 7 = (d + 7) + 1 by omega, pow_succ]
    omega

/-- The core estimate: in a graph on arcs and curves, members of the family of two arcs next to
the ends of a curve walk that is a `2`-quasigeodesic are within `8` of that walk. -/
theorem exists_dist_le_eight (J : SimpleGraph (V ⊕ W)) (hJ : J.Connected)
    (hfin : ∀ a b, (P a b).Finite)
    (hadj : ∀ a b, J.dist (.inl a) (.inl b) ≤ 1 → P a b ⊆ {a, b})
    (hmiss : ∀ (a b : V) (w : W), J.Adj (.inl a) (.inr w) → J.Adj (.inl b) (.inr w) →
      ∀ f ∈ P a b, J.Adj (.inl f) (.inr w))
    (htri : ∀ a b d, ∀ f ∈ P a b, ∃ g ∈ P a d ∪ P d b, J.dist (.inl f) (.inl g) ≤ 1)
    (hsub : ∀ K, 4 ≤ K → ∀ a b, ∀ f ∈ P a b, ∃ a' b', f ∈ P a' b' ∧
      ((a' = a ∧ J.dist (.inl f) (.inl a) ≤ K) ∨
        (a' ∈ P a b ∧ J.dist (.inl f) (.inl a') = K)) ∧
      ((b' = b ∧ J.dist (.inl f) (.inl b) ≤ K) ∨
        (b' ∈ P a b ∧ J.dist (.inl f) (.inl b') = K)))
    (hcommon : ∀ u v : W, J.Adj (.inr u) (.inr v) →
      ∃ e : V, J.Adj (.inl e) (.inr u) ∧ J.Adj (.inl e) (.inr v))
    {a b : V} {x y : V ⊕ W} (ha : J.dist (.inl a) x ≤ 1) (hb : J.dist (.inl b) y ≤ 1)
    (g : J.Walk x y)
    (hg : ∀ i j, i ≤ j → j ≤ g.length → j - i ≤ 2 * J.dist (g.getVert i) (g.getVert j))
    {f : V} (hf : f ∈ P a b) : ∃ v ∈ g.support, J.dist (.inl f) v ≤ 8 := by
  classical
  have hex : ∃ k, ∀ f ∈ P a b, ∃ v ∈ g.support, J.dist (.inl f) v ≤ k :=
    ⟨(hfin a b).toFinset.sup fun f => J.dist (.inl f) x, fun f hf =>
      ⟨x, g.start_mem_support,
        Finset.le_sup (f := fun f => J.dist (.inl f) x) ((hfin a b).mem_toFinset.mpr hf)⟩⟩
  set k := Nat.find hex with hkdef
  have hk := Nat.find_spec hex
  rw [← hkdef] at hk
  suffices k ≤ 8 by
    obtain ⟨v, hv, hfv⟩ := hk f hf
    exact ⟨v, hv, hfv.trans this⟩
  by_contra! hk9
  obtain ⟨c, hc, hfar⟩ : ∃ c ∈ P a b, ∀ v ∈ g.support, k ≤ J.dist (.inl c) v := by
    have := Nat.find_min hex (show k - 1 < k by omega)
    push Not at this
    obtain ⟨c, hc, h⟩ := this
    exact ⟨c, hc, fun v hv => by have := h v hv; omega⟩
  obtain ⟨a', b', hc', ha', hb'⟩ := hsub (2 * k) (by omega) a b c hc
  -- For either end `e'` of the subpath we find a vertex of `g` and a short walk to it.
  have key : ∀ {e e' : V} {z : V ⊕ W}, z ∈ g.support → J.dist (.inl e) z ≤ 1 →
      ((e' = e ∧ J.dist (.inl c) (.inl e) ≤ 2 * k) ∨
        (e' ∈ P a b ∧ J.dist (.inl c) (.inl e') = 2 * k)) →
      ∃ v ∈ g.support, ∃ s : J.Walk (.inl e') v, s.length ≤ k ∧
        J.dist (.inl c) (.inl e') ≤ 2 * k ∧ e' ≠ c ∧
        ∀ t, 0 < t → t ≤ s.length → k ≤ J.dist (.inl c) (s.getVert t) := by
    intro e e' z hz hez h
    rcases h with ⟨rfl, hd⟩ | ⟨he', hd⟩
    · obtain ⟨s, hs⟩ := hJ.exists_walk_length_eq_dist (Sum.inl e') z
      refine ⟨z, hz, s, by omega, hd, ?_, fun t ht hts => ?_⟩
      · rintro rfl
        have := hfar z hz
        omega
      · rw [s.getVert_of_length_le (by omega)]
        exact hfar z hz
    · obtain ⟨v, hv, hev⟩ := hk e' he'
      obtain ⟨s, hs⟩ := hJ.exists_walk_length_eq_dist (Sum.inl e') v
      refine ⟨v, hv, s, by omega, by omega, ?_, fun t ht hts => ?_⟩
      · rintro rfl
        simp at hd
        omega
      · have h1 := dist_le (s.take t)
        rw [Walk.take_length] at h1
        have h2 := hJ.dist_triangle (u := .inl c) (v := s.getVert t) (w := .inl e')
        rw [J.dist_comm (u := s.getVert t)] at h2
        omega
  obtain ⟨a'', ha'', sa, hsa, hca, hane, hsafar⟩ := key g.start_mem_support ha ha'
  obtain ⟨b'', hb'', sb, hsb, hcb, hbne, hsbfar⟩ := key g.end_mem_support hb hb'
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp ha''
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hb''
  -- The piece of `g` between the two chosen vertices.
  obtain ⟨m, hmlen, hmfar⟩ : ∃ m : J.Walk (g.getVert i) (g.getVert j),
      m.length ≤ 2 * J.dist (g.getVert i) (g.getVert j) ∧
        ∀ t ≤ m.length, k ≤ J.dist (.inl c) (m.getVert t) := by
    rcases le_total i j with hij | hji
    · refine ⟨((g.take j).drop i).copy (by rw [Walk.take_getVert, min_eq_right hij]) rfl, ?_, ?_⟩
      · have := hg i j hij hj
        simp only [Walk.length_copy, Walk.drop_length, Walk.take_length]
        omega
      · intro t _
        simp only [Walk.getVert_copy, Walk.drop_getVert, Walk.take_getVert]
        exact hfar _ (g.getVert_mem_support _)
    · refine ⟨(((g.take i).drop j).copy (by rw [Walk.take_getVert, min_eq_right hji]) rfl).reverse,
        ?_, ?_⟩
      · have := hg j i hji hi
        simp only [Walk.length_reverse, Walk.length_copy, Walk.drop_length, Walk.take_length]
        rw [J.dist_comm]
        omega
      · intro t _
        simp only [Walk.getVert_reverse, Walk.getVert_copy, Walk.drop_getVert, Walk.take_getVert]
        exact hfar _ (g.getVert_mem_support _)
  have hmid : J.dist (g.getVert i) (g.getVert j) ≤ 6 * k := by
    have h1 := dist_le sa
    have h2 := dist_le sb
    have h3 := hJ.dist_triangle (u := g.getVert i) (v := .inl a') (w := g.getVert j)
    have h4 := hJ.dist_triangle (u := .inl a') (v := .inl c) (w := g.getVert j)
    have h5 := hJ.dist_triangle (u := .inl c) (v := .inl b') (w := g.getVert j)
    rw [J.dist_comm (u := .inl a') (v := .inl c)] at h4
    rw [J.dist_comm (u := g.getVert i) (v := .inl a')] at h3
    omega
  set S := sa.append (m.append sb.reverse) with hS
  have hSlen : S.length ≤ 14 * k := by simp [hS]; omega
  -- All inner vertices of the concatenation are far from `c`.
  have hSfar : ∀ t, 0 < t → t < S.length → k ≤ J.dist (.inl c) (S.getVert t) := by
    intro t ht htS
    simp only [hS, Walk.length_append, Walk.length_reverse] at htS
    simp only [hS, Walk.getVert_append, Walk.getVert_reverse]
    split_ifs with h1 h2
    · exact hsafar t ht h1.le
    · exact hmfar _ h2.le
    · exact hsbfar _ (by omega) (Nat.sub_le _ _)
  rcases le_or_gt S.length 1 with hshort | hlong
  · rcases hadj a' b' ((dist_le S).trans hshort) hc' with h | h
    · exact hane h.symm
    · exact hbne (Set.mem_singleton_iff.mp h).symm
  -- Replace the edges of the concatenation by arcs next to both their ends.
  have hbar : ∀ t, ∃ e : V, t < S.length → J.dist (.inl e) (S.getVert t) ≤ 1 ∧
      J.dist (.inl e) (S.getVert (t + 1)) ≤ 1 ∧
      ∀ e', S.getVert (t + 1) = .inl e' → e = e' := by
    intro t
    rcases lt_or_ge t S.length with ht | ht
    swap
    · exact ⟨a', fun h => absurd h (by omega)⟩
    suffices ∃ e : V, J.dist (.inl e) (S.getVert t) ≤ 1 ∧
        J.dist (.inl e) (S.getVert (t + 1)) ≤ 1 ∧
        ∀ e', S.getVert (t + 1) = .inl e' → e = e' by
      obtain ⟨e, he⟩ := this
      exact ⟨e, fun _ => he⟩
    have hadjt := S.adj_getVert_succ ht
    revert hadjt
    generalize S.getVert t = p, S.getVert (t + 1) = q
    intro hpq
    rcases q with e | w
    · exact ⟨e, by rw [dist_comm, dist_eq_one_iff_adj.mpr hpq], by simp, fun e' h => by simp_all⟩
    · rcases p with e | u
      · exact ⟨e, by simp, (dist_eq_one_iff_adj.mpr hpq).le, fun e' h => by simp at h⟩
      · obtain ⟨e, heu, hew⟩ := hcommon u w hpq
        exact ⟨e, (dist_eq_one_iff_adj.mpr heu).le, (dist_eq_one_iff_adj.mpr hew).le,
          fun e' h => by simp at h⟩
  choose bar hbar1 hbar2 hbar3 using hbar
  let Y : ℕ → V := fun t => if t = 0 then a' else bar (t - 1)
  have hYlast : Y S.length = b' := by
    have := hbar3 (S.length - 1) (by omega) b'
      (by rw [Nat.sub_add_cancel (by omega), Walk.getVert_length])
    simpa [Y, show S.length ≠ 0 by omega] using this
  have hpow : 14 * k ≤ 2 ^ (k - 2) := by
    obtain ⟨d, hd⟩ : ∃ d, k = d + 9 := ⟨k - 9, by omega⟩
    rw [hd, show d + 9 - 2 = d + 7 by omega]
    exact fourteen_mul_le_two_pow d
  obtain ⟨t, ht, e, he, hce⟩ := exists_mem_family_dist_le (D := fun u v => J.dist (.inl u) (.inl v))
    (fun _ => dist_self) (fun _ _ _ => hJ.dist_triangle) htri (k - 2) S.length Y (by omega)
    (hSlen.trans hpow) c (by simpa [Y, hYlast] using hc')
  -- The piece reached is next to an inner vertex of the concatenation.
  obtain ⟨s, hs0, hs1, hes⟩ : ∃ s, 0 < s ∧ s < S.length ∧ J.dist (.inl e) (S.getVert s) ≤ 1 := by
    rcases Nat.eq_zero_or_pos t with rfl | htp
    · refine ⟨1, one_pos, hlong, ?_⟩
      have hd : J.dist (.inl a') (.inl (bar 0)) ≤ 1 := by
        simpa [dist_comm] using hbar1 0 (by omega)
      rcases hadj _ _ hd (by simpa [Y] using he) with h | h
      · rw [h]
        simpa using (dist_eq_one_iff_adj.mpr (S.adj_getVert_succ (show 0 < S.length by omega))).le
      · rw [Set.mem_singleton_iff.mp h]
        exact hbar2 0 (by omega)
    · refine ⟨t, htp, ht, ?_⟩
      obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have h1 := hbar2 t (by omega)
      have h2 := hbar1 (t + 1) ht
      simp only [Y, Nat.succ_ne_zero, if_false, add_tsub_cancel_right] at he
      rcases hp : S.getVert (t + 1) with e' | w
      · rw [hp] at h2
        obtain rfl := hbar3 t (by omega) e' hp
        rw [dist_comm] at h2
        rcases hadj _ _ h2 he with h | h
        · simp [h]
        · rw [Set.mem_singleton_iff.mp h, dist_comm]
          exact h2
      · rw [hp] at h1 h2
        have adj1 : ∀ u : V, J.dist (.inl u) (.inr w) ≤ 1 → J.Adj (.inl u) (.inr w) := fun u hu =>
          dist_eq_one_iff_adj.mp (le_antisymm hu (hJ.pos_dist_of_ne (by simp)))
        exact (dist_eq_one_iff_adj.mpr (hmiss _ _ _ (adj1 _ h1) (adj1 _ h2) e he)).le
  have h1 := hSfar s hs0 hs1
  have h2 := hJ.dist_triangle (u := .inl c) (v := .inl e) (w := S.getVert s)
  omega

end SimpleGraph
