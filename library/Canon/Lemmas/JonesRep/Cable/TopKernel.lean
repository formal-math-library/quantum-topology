import Canon.Lemmas.JonesRep.Cable.CoarseGen

/-!
# The kernel of the boundary Temperley–Lieb matrix in the cable space

The Temperley–Lieb matrix `E_{m (k + 1) - 1}` acts at the common boundary of the cables `k` and
`k + 1` of the path model on `m * n` strands. Inside the cable space, in the coarse basis, its
kernel is the range of the projector of the face model whose local matrices are the rank-one
projectors on the top vectors `JonesRep.Cable.topVec`:

* `JonesRep.Cable.fineTL_mulVec_coarse_eq_zero_iff`: the boundary matrix kills the image
  `coarse v` of a coarse vector exactly when the face matrix with the local matrices
  `topVec a d x * topVec a d y` fixes `v`.

A vector of the cable space killed by the boundary matrix is killed by all Temperley–Lieb
matrices of the window of the two cables. So it vanishes at the walks whose window is not
admissible (`JonesRep.eq_zero_of_not_admissible`), and on the walks that agree outside an
admissible window it is proportional to the product of the factors over the window
(`JonesRep.mul_eta_eq_mul_eta`); in the coarse coordinates this says that the coordinates of
the coarse walks that differ in the middle vertex are proportional to the top vector
(`mul_topVec_eq_mul_topVec`). Conversely the image of a column of the face matrix is a multiple
of a product of factors over the interior times and the boundary time, which the boundary matrix
kills (`JonesRep.tl_mulVec_indicator_prod_etaFactor`).

The tools are the coarse walk with another middle vertex (`CPath.update`) and the walk that
follows another walk inside a window (`JonesRep.Path.splice`).
-/

namespace JonesRep

variable {r N ℓ a K d : ℕ}

/-- The walk from `1` that follows the walk `p` up to the time `s` and from the time `s + K`
on, and the walk `t` of `K` steps in between. -/
def Path.splice (p : Path r N ℓ) (s : ℕ) (t : Seg r a K d) (hs : s + K ≤ N)
    (ha : p.vertex s = a) (hd : p.vertex (s + K) = d) : Path r N ℓ :=
  Seg.ofFun (a := 1) (fun j => if s < j ∧ j < s + K then t.vertex (j - s) else p.vertex j)
    { start := by
        rw [if_neg (by omega)]
        exact Seg.vertex_zero (a := 1) p
      stop := by
        rw [if_neg (by omega)]
        exact p.vertex_last
      ne_zero := fun j hj => by
        split_ifs with h
        · exact t.vertex_ne_zero (by omega)
        · exact p.vertex_ne_zero (by omega)
      lt := fun j hj => by
        split_ifs with h
        · exact t.vertex_lt (by omega)
        · exact p.vertex_lt (by omega)
      step := fun j hj => by
        by_cases h1 : s ≤ j ∧ j + 1 ≤ s + K
        · have hstep := t.vertex_step (j := j - s) (by omega)
          have e1 : (if s < j ∧ j < s + K then t.vertex (j - s) else p.vertex j) =
              t.vertex (j - s) := by
            by_cases h : s < j
            · rw [if_pos ⟨h, by omega⟩]
            · obtain rfl : j = s := by omega
              rw [if_neg (by omega), Nat.sub_self, t.vertex_zero, ha]
          have e2 : (if s < j + 1 ∧ j + 1 < s + K then t.vertex (j + 1 - s) else p.vertex (j + 1)) =
              t.vertex (j - s + 1) := by
            by_cases h : j + 1 < s + K
            · rw [if_pos ⟨by omega, h⟩]
              congr 1
              omega
            · have e : j + 1 = s + K := by omega
              have e' : j - s + 1 = K := by omega
              rw [if_neg (by omega), e, e', hd, t.vertex_last]
          rw [e1, e2]
          exact hstep
        · rw [if_neg (by omega), if_neg (by omega)]
          exact p.vertex_step hj }

/-- At a time `j` strictly between `s` and `s + K` a spliced walk has the vertex of `t` at the time
`j - s`; at the other times up to `N` it has the vertex of `p`. -/
theorem Path.vertex_splice (p : Path r N ℓ) (s : ℕ) (t : Seg r a K d) (hs : s + K ≤ N)
    (ha : p.vertex s = a) (hd : p.vertex (s + K) = d) {j : ℕ} (hj : j ≤ N) :
    (p.splice s t hs ha hd).vertex j =
      if s < j ∧ j < s + K then t.vertex (j - s) else p.vertex j :=
  Seg.vertex_ofFun _ hj

/-- Up to the time `s` a spliced walk has the vertices of `p`. -/
theorem Path.vertex_splice_of_le (p : Path r N ℓ) (s : ℕ) (t : Seg r a K d) (hs : s + K ≤ N)
    (ha : p.vertex s = a) (hd : p.vertex (s + K) = d) {j : ℕ} (hj : j ≤ s) :
    (p.splice s t hs ha hd).vertex j = p.vertex j := by
  rw [p.vertex_splice s t hs ha hd (by omega), if_neg (by omega)]

/-- From the time `s + K` up to the time `N` a spliced walk has the vertices of `p`. -/
theorem Path.vertex_splice_of_ge (p : Path r N ℓ) (s : ℕ) (t : Seg r a K d) (hs : s + K ≤ N)
    (ha : p.vertex s = a) (hd : p.vertex (s + K) = d) {j : ℕ} (hj : s + K ≤ j) (hjN : j ≤ N) :
    (p.splice s t hs ha hd).vertex j = p.vertex j := by
  rw [p.vertex_splice s t hs ha hd hjN, if_neg (by omega)]

/-- At the time `s + i` with `i ≤ K` a spliced walk has the vertex of `t` at the time `i`. -/
theorem Path.vertex_splice_add (p : Path r N ℓ) (s : ℕ) (t : Seg r a K d) (hs : s + K ≤ N)
    (ha : p.vertex s = a) (hd : p.vertex (s + K) = d) {i : ℕ} (hi : i ≤ K) :
    (p.splice s t hs ha hd).vertex (s + i) = t.vertex i := by
  rw [p.vertex_splice s t hs ha hd (by omega)]
  by_cases h : 0 < i ∧ i < K
  · rw [if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [if_neg (by omega)]
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [Nat.add_zero, t.vertex_zero, ha]
    · obtain rfl : i = K := by omega
      rw [t.vertex_last, hd]

/-- The spliced walk takes the values of the original walk outside the window. -/
theorem Path.splice_agree (p : Path r N ℓ) (s : ℕ) (t : Seg r a K d) (hs : s + K ≤ N)
    (ha : p.vertex s = a) (hd : p.vertex (s + K) = d) (j : Fin (N + 1))
    (hj : (j : ℕ) ≤ s ∨ s + K ≤ (j : ℕ)) : p.1 j = (p.splice s t hs ha hd).1 j := by
  apply Fin.ext
  have e : (p.splice s t hs ha hd).vertex j = p.vertex j := by
    rcases hj with hj | hj
    · exact p.vertex_splice_of_le s t hs ha hd hj
    · exact p.vertex_splice_of_ge s t hs ha hd hj (by omega)
  rw [Path.vertex_eq _ j.isLt, Path.vertex_eq _ j.isLt] at e
  exact e.symm

namespace Cable

open Matrix

variable {m n k : ℕ}

/-! ### Changing the middle vertex of a coarse walk -/

namespace CPath

/-- The coarse walk with the vertex `x` at the position `k + 1` and the vertices of `c` at the
other positions. -/
def update (c : CPath r m n ℓ) (k x : ℕ) (hk : k + 2 ≤ n) (h1 : Adm r m (c.vertex k) x)
    (h2 : Adm r m x (c.vertex (k + 2))) : CPath r m n ℓ :=
  ofFun (fun j => if j = k + 1 then x else c.vertex j)
    (by
      rw [if_neg (by omega)]
      exact c.vertex_zero)
    (by
      rw [if_neg (by omega)]
      exact c.vertex_last)
    (fun j hj => by
      split_ifs
      · exact h1.lt_right
      · exact c.vertex_lt hj)
    (fun j hj => by
      by_cases e1 : j = k
      · subst e1
        rw [if_neg (by omega), if_pos rfl]
        exact h1
      · by_cases e2 : j = k + 1
        · subst e2
          rw [if_pos rfl, if_neg (by omega)]
          exact h2
        · rw [if_neg e2, if_neg (by omega)]
          exact c.adm hj)

/-- The updated coarse walk has the vertex `x` at the position `k + 1`. -/
theorem vertex_update_self (c : CPath r m n ℓ) (k x : ℕ) (hk : k + 2 ≤ n)
    (h1 : Adm r m (c.vertex k) x) (h2 : Adm r m x (c.vertex (k + 2))) :
    (c.update k x hk h1 h2).vertex (k + 1) = x := by
  rw [update, vertex_ofFun _ _ _ _ (by omega), if_pos rfl]

/-- At every position `j ≤ n` other than `k + 1` the updated coarse walk has the vertex of `c`. -/
theorem vertex_update_of_ne (c : CPath r m n ℓ) (k x : ℕ) (hk : k + 2 ≤ n)
    (h1 : Adm r m (c.vertex k) x) (h2 : Adm r m x (c.vertex (k + 2))) {j : ℕ} (hj : j ≤ n)
    (hjk : j ≠ k + 1) : (c.update k x hk h1 h2).vertex j = c.vertex j := by
  rw [update, vertex_ofFun _ _ _ _ hj, if_neg hjk]

/-- The product of the squares of the norms of the top vectors of the cables of a coarse walk
other than the cables `k` and `k + 1`. -/
noncomputable def outerNormSq (c : CPath r m n ℓ) (k : ℕ) : ℝ :=
  ∏ j ∈ (Finset.range n).filter (fun j => j ≠ k ∧ j ≠ k + 1),
    segNorm r (c.vertex j) m (c.vertex (j + 1))

/-- The number `c.outerNormSq k` is positive. -/
theorem outerNormSq_pos (c : CPath r m n ℓ) (k : ℕ) : 0 < c.outerNormSq k :=
  Finset.prod_pos fun _ hj =>
    (c.adm (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)).segNorm_pos

/-- Coarse walks that differ in the middle vertex of the cables `k` and `k + 1` only have the
same product of the norms of the other cables. -/
theorem outerNormSq_congr {c c' : CPath r m n ℓ}
    (h : ∀ j, j ≤ n → j ≠ k + 1 → c.vertex j = c'.vertex j) :
    c.outerNormSq k = c'.outerNormSq k := by
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Finset.mem_filter, Finset.mem_range] at hj
  rw [h j (by omega) (by omega), h (j + 1) (by omega) (by omega)]

/-- The product of the norms of the cables of a coarse walk: the cables `k` and `k + 1` and
the others. -/
theorem normSq_eq_outerNormSq_mul (c : CPath r m n ℓ) (hk : k + 2 ≤ n) :
    c.normSq = c.outerNormSq k *
      (segNorm r (c.vertex k) m (c.vertex (k + 1)) *
        segNorm r (c.vertex (k + 1)) m (c.vertex (k + 2))) := by
  have hset : (Finset.range n).filter (fun j => ¬(j ≠ k ∧ j ≠ k + 1)) = {k, k + 1} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  unfold normSq outerNormSq
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range n) (fun j => j ≠ k ∧ j ≠ k + 1),
    hset, Finset.prod_pair (by omega)]

end CPath

/-! ### Products of factors -/

/-- A time strictly inside a cable is not a multiple of `m`. -/
theorem mod_ne_zero_of_lt {t q : ℕ} (h1 : m * q < t) (h2 : t < m * q + m) : t % m ≠ 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, t = m * q + i := ⟨t - m * q, by omega⟩
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The product of the factors of a walk over the interior times of the cables and the time
between the cables `k` and `k + 1` is the product over the interior times outside these two
cables times the product over their window. -/
theorem prod_interior_mul_etaFactor (hm : 0 < m) (hk : k + 2 ≤ n) (p : Path r (m * n) ℓ) :
    (∏ t ∈ interior m n, etaFactor r (p.vertex t)) * etaFactor r (p.vertex (m * k + m)) =
      (∏ t ∈ (interior m n).filter (fun t => t ≤ m * k ∨ m * k + (m + m) ≤ t),
        etaFactor r (p.vertex t)) * eta r (m * k) (m + m) p := by
  have hkn : m * k + (m + m) ≤ m * n := by
    have := Nat.mul_le_mul_left m hk
    rw [Nat.mul_add] at this
    omega
  have hmod : (m * k + m) % m = 0 := by
    rw [← Nat.mul_succ]
    exact Nat.mul_mod_right m _
  have hset : Finset.Ioo (m * k) (m * k + (m + m)) =
      insert (m * k + m)
        ((interior m n).filter fun t => ¬(t ≤ m * k ∨ m * k + (m + m) ≤ t)) := by
    ext t
    simp only [Finset.mem_Ioo, Finset.mem_insert, Finset.mem_filter, mem_interior]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases e : t = m * k + m
      · exact Or.inl e
      · refine Or.inr ⟨⟨by omega, by omega, ?_⟩, by omega⟩
        rcases Nat.lt_or_ge t (m * k + m) with h | h
        · exact mod_ne_zero_of_lt h1 h
        · exact mod_ne_zero_of_lt (q := k + 1) (by rw [Nat.mul_succ]; omega)
            (by rw [Nat.mul_succ]; omega)
    · rintro (rfl | ⟨-, h⟩)
      · omega
      · omega
  have hnot : m * k + m ∉ (interior m n).filter fun t => ¬(t ≤ m * k ∨ m * k + (m + m) ≤ t) := by
    rw [Finset.mem_filter, mem_interior]
    intro h
    exact h.1.2.2 hmod
  unfold eta
  rw [hset, Finset.prod_insert hnot,
    ← Finset.prod_filter_mul_prod_filter_not (interior m n)
      (fun t => t ≤ m * k ∨ m * k + (m + m) ≤ t)]
  ring

/-! ### Coarse vectors at walks through their coarse walk -/

/-- Every coarse walk has a walk through its vertices. -/
theorem exists_through (c : CPath r m n ℓ) : ∃ p : Path r (m * n) ℓ, Through c p := by
  by_contra h
  have h0 : ∑ p, coarseVec r m n ℓ c p ^ 2 = 0 :=
    Finset.sum_eq_zero fun p _ => by
      unfold coarseVec
      rw [if_neg fun hp => h ⟨p, hp⟩, zero_pow two_ne_zero]
  rw [sum_coarseVec_sq n c] at h0
  exact one_ne_zero h0

/-- The coarse vector of a coarse walk does not vanish at the walks through its vertices. -/
theorem coarseVec_ne_zero {c : CPath r m n ℓ} {p : Path r (m * n) ℓ} (hp : Through c p) :
    coarseVec r m n ℓ c p ≠ 0 := by
  unfold coarseVec
  rw [if_pos hp]
  refine div_ne_zero ?_ (Real.sqrt_pos.2 c.normSq_pos).ne'
  rw [Finset.prod_ne_zero_iff]
  intro t ht
  rw [mem_interior] at ht
  exact etaFactor_ne_zero (p.vertex_ne_zero (by omega)) (p.vertex_lt (by omega))

/-- At a walk through the vertices of a coarse walk `c`, the image of a vector under the coarse
isometry is its coordinate at `c` times the coarse vector of `c`. -/
theorem coarse_apply_of_through (v : CPath r m n ℓ → ℂ) {c : CPath r m n ℓ}
    {p : Path r (m * n) ℓ} (hp : Through c p) :
    coarse r m n ℓ v p = v c * (coarseVec r m n ℓ c p : ℂ) := by
  rw [coarse_apply, Finset.sum_eq_single c]
  · intro c' _ hc'
    have hT : ¬ Through c' p := fun h' =>
      hc' (CPath.ext_vertex fun j hj => by rw [← h' j hj, hp j hj])
    unfold coarseVec
    rw [if_neg hT, Complex.ofReal_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The coarse vector of a coarse walk at a walk through its vertices, times the coordinate of
the top vector of the cables `k` and `k + 1` at the middle vertex before normalisation: the
norms of the two cables cancel. -/
theorem coarseVec_mul_topRaw (hk : k + 2 ≤ n) {c : CPath r m n ℓ} {p : Path r (m * n) ℓ}
    (hp : Through c p) :
    coarseVec r m n ℓ c p * topRaw r m (c.vertex k) (c.vertex (k + 2)) (c.vertex (k + 1)) =
      (∏ t ∈ interior m n, etaFactor r (p.vertex t)) * etaFactor r (c.vertex (k + 1)) /
        Real.sqrt (c.outerNormSq k) := by
  have h1 : Adm r m (c.vertex k) (c.vertex (k + 1)) := c.adm (by omega)
  have h2 : Adm r m (c.vertex (k + 1)) (c.vertex (k + 2)) := c.adm (j := k + 1) (by omega)
  have hO := Real.sqrt_pos.2 (c.outerNormSq_pos k)
  have hM := Real.sqrt_pos.2 (mul_pos h1.segNorm_pos h2.segNorm_pos)
  unfold coarseVec topRaw
  rw [if_pos hp, if_pos ⟨h1, h2⟩, c.normSq_eq_outerNormSq_mul hk,
    Real.sqrt_mul (c.outerNormSq_pos k).le]
  field_simp

/-! ### Vectors of the cable space killed by the boundary matrix -/

/-- The window of the cables `k` and `k + 1` lies inside the walk. -/
theorem window_le (hk : k + 2 ≤ n) : m * k + (m + m) ≤ m * n := by
  have := Nat.mul_le_mul_left m hk
  rw [Nat.mul_add] at this
  omega

/-- A vector of the cable space killed by the Temperley–Lieb matrix at the boundary of the
cables `k` and `k + 1` is killed by all Temperley–Lieb matrices of the window of these two
cables. -/
theorem tl_mulVec_coarse_eq_zero {v : CPath r m n ℓ → ℂ}
    (hv : fineTL r (m * n) ℓ (m * k + m - 1) *ᵥ coarse r m n ℓ v = 0) (i : Fin (m * n - 1))
    (h1 : m * k ≤ (i : ℕ)) (h2 : (i : ℕ) + 2 ≤ m * k + (m + m)) :
    (tl r (m * n) ℓ i).map Complex.ofReal *ᵥ coarse r m n ℓ v = 0 := by
  have hi := i.isLt
  have e : fineTL r (m * n) ℓ (i : ℕ) = (tl r (m * n) ℓ i).map Complex.ofReal :=
    fineTL_of_lt hi
  rw [← e]
  by_cases hb : (i : ℕ) = m * k + m - 1
  · rw [hb]
    exact hv
  · refine mem_cableSpace.1 (coarse_mem_cableSpace v) i ?_
    rcases Nat.lt_or_ge (i : ℕ) (m * k + m) with h | h
    · obtain ⟨t, ht⟩ : ∃ t, (i : ℕ) = m * k + t := ⟨i - m * k, by omega⟩
      rw [ht]
      exact mod_ne_of_lt k (by omega)
    · obtain ⟨t, ht⟩ : ∃ t, (i : ℕ) = m * (k + 1) + t := ⟨i - (m * k + m), by
        rw [Nat.mul_succ]
        omega⟩
      rw [ht]
      rw [Nat.mul_succ] at ht
      exact mod_ne_of_lt (k + 1) (by omega)

/-- The vertices of a walk through a coarse walk at the ends of the window of the cables `k`
and `k + 1`. -/
theorem Through.vertex_window {c : CPath r m n ℓ} {p : Path r (m * n) ℓ} (hp : Through c p)
    (hk : k + 2 ≤ n) :
    p.vertex (m * k) = c.vertex k ∧ p.vertex (m * k + m) = c.vertex (k + 1) ∧
      p.vertex (m * k + (m + m)) = c.vertex (k + 2) := by
  refine ⟨hp k (by omega), ?_, ?_⟩
  · rw [← hp (k + 1) (by omega), Nat.mul_succ]
  · rw [← hp (k + 2) (by omega)]
    congr 1
    ring

/-- A vector of the cable space killed by the boundary matrix of the cables `k` and `k + 1` has
coordinate zero at the coarse walks for which the top channel does not occur between the
vertices `k` and `k + 2`. -/
theorem eq_zero_of_not_topAdm (hk : k + 2 ≤ n) {v : CPath r m n ℓ → ℂ}
    (hv : fineTL r (m * n) ℓ (m * k + m - 1) *ᵥ coarse r m n ℓ v = 0) (c : CPath r m n ℓ)
    (hT : ¬ TopAdm r m (c.vertex k) (c.vertex (k + 2))) : v c = 0 := by
  obtain ⟨p, hp⟩ := exists_through c
  obtain ⟨e0, -, e2⟩ := hp.vertex_window hk
  have h1 : Adm r m (c.vertex k) (c.vertex (k + 1)) := c.adm (by omega)
  have h2 : Adm r m (c.vertex (k + 1)) (c.vertex (k + 2)) := c.adm (j := k + 1) (by omega)
  have hz := eq_zero_of_not_admissible (coarse r m n ℓ v) (window_le hk)
    (fun i hi1 hi2 => tl_mulVec_coarse_eq_zero hv i hi1 hi2) p (by
      rw [e0, e2]
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
      unfold TopAdm at hT
      omega)
  rw [coarse_apply_of_through v hp] at hz
  exact (mul_eq_zero.1 hz).resolve_right (Complex.ofReal_ne_zero.2 (coarseVec_ne_zero hp))

/-- A walk through a coarse walk can be changed inside the window of the cables `k` and `k + 1`
to a walk through any coarse walk that differs in the vertex `k + 1` only. -/
theorem exists_through_agree (hk : k + 2 ≤ n) {c c' : CPath r m n ℓ}
    (hcc : ∀ j, j ≤ n → j ≠ k + 1 → c.vertex j = c'.vertex j) {p : Path r (m * n) ℓ}
    (hp : Through c p) :
    ∃ p' : Path r (m * n) ℓ, Through c' p' ∧
      ∀ j : Fin (m * n + 1), ((j : ℕ) ≤ m * k ∨ m * k + (m + m) ≤ (j : ℕ)) → p.1 j = p'.1 j := by
  obtain ⟨e0, -, e2⟩ := hp.vertex_window hk
  have ek : c'.vertex k = c.vertex k := (hcc k (by omega) (by omega)).symm
  have ek2 : c'.vertex (k + 2) = c.vertex (k + 2) := (hcc (k + 2) (by omega) (by omega)).symm
  have h1' : Adm r m (c.vertex k) (c'.vertex (k + 1)) := ek ▸ c'.adm (by omega)
  have h2' : Adm r m (c'.vertex (k + 1)) (c.vertex (k + 2)) :=
    ek2 ▸ c'.adm (j := k + 1) (by omega)
  obtain ⟨u⟩ := h1'.nonempty_seg
  obtain ⟨u'⟩ := h2'.nonempty_seg
  refine ⟨p.splice (m * k) (u.append u') (window_le hk) e0 e2, fun j hj => ?_,
    p.splice_agree (m * k) (u.append u') (window_le hk) e0 e2⟩
  rcases Nat.lt_trichotomy j (k + 1) with h | h | h
  · rw [Path.vertex_splice_of_le _ _ _ _ _ _ (Nat.mul_le_mul_left m (by omega : j ≤ k)),
      hp j hj, hcc j hj (by omega)]
  · subst h
    rw [Nat.mul_succ, Path.vertex_splice_add _ _ _ _ _ _ (by omega), Seg.vertex_append_mid]
  · have hle : m * (k + 2) ≤ m * j := Nat.mul_le_mul_left m (by omega : k + 2 ≤ j)
    rw [Path.vertex_splice_of_ge _ _ _ _ _ _ (by rw [Nat.mul_add] at hle; omega)
      (Nat.mul_le_mul_left m hj), hp j hj, hcc j hj (by omega)]

/-- A vector of the cable space killed by the boundary matrix of the cables `k` and `k + 1`
has, at the coarse walks that differ in the vertex `k + 1` only, coordinates proportional to
the top vector. -/
theorem mul_topVec_eq_mul_topVec (hm : 0 < m) (hk : k + 2 ≤ n) {v : CPath r m n ℓ → ℂ}
    (hv : fineTL r (m * n) ℓ (m * k + m - 1) *ᵥ coarse r m n ℓ v = 0) {c c' : CPath r m n ℓ}
    (hcc : ∀ j, j ≤ n → j ≠ k + 1 → c.vertex j = c'.vertex j)
    (hT : TopAdm r m (c.vertex k) (c.vertex (k + 2))) :
    v c * (topVec r m (c.vertex k) (c.vertex (k + 2)) (c'.vertex (k + 1)) : ℂ) =
      v c' * (topVec r m (c.vertex k) (c.vertex (k + 2)) (c.vertex (k + 1)) : ℂ) := by
  obtain ⟨p, hp⟩ := exists_through c
  obtain ⟨e0, e1, e2⟩ := hp.vertex_window hk
  obtain ⟨p', hp', hag⟩ := exists_through_agree hk hcc hp
  obtain ⟨-, e1', -⟩ := hp'.vertex_window hk
  have ek : c'.vertex k = c.vertex k := (hcc k (by omega) (by omega)).symm
  have ek2 : c'.vertex (k + 2) = c.vertex (k + 2) := (hcc (k + 2) (by omega) (by omega)).symm
  have h1 : Adm r m (c.vertex k) (c.vertex (k + 1)) := c.adm (by omega)
  have h2 : Adm r m (c.vertex (k + 1)) (c.vertex (k + 2)) := c.adm (j := k + 1) (by omega)
  -- proportionality to the product of the factors over the window
  have hP := mul_eta_eq_mul_eta (coarse r m n ℓ v) (window_le hk)
    (fun i hi1 hi2 => tl_mulVec_coarse_eq_zero hv i hi1 hi2) p p' hag (by
      rw [e0, e2]
      unfold TopAdm at hT
      omega)
  rw [coarse_apply_of_through v hp, coarse_apply_of_through v hp'] at hP
  -- the two coarse vectors in terms of the products outside the window
  have hout : ∏ t ∈ (interior m n).filter (fun t => t ≤ m * k ∨ m * k + (m + m) ≤ t),
      etaFactor r (p'.vertex t) =
        ∏ t ∈ (interior m n).filter (fun t => t ≤ m * k ∨ m * k + (m + m) ≤ t),
          etaFactor r (p.vertex t) := by
    refine Finset.prod_congr rfl fun t ht => ?_
    rw [Finset.mem_filter, mem_interior] at ht
    rw [p.vertex_eq (by omega), p'.vertex_eq (by omega), hag ⟨t, by omega⟩ ht.2]
  have hB := prod_interior_mul_etaFactor hm hk p
  have hB' := prod_interior_mul_etaFactor hm hk p'
  rw [e1] at hB
  rw [e1', hout] at hB'
  have hD := coarseVec_mul_topRaw hk hp
  have hD' := coarseVec_mul_topRaw hk hp'
  rw [ek, ek2, ← CPath.outerNormSq_congr hcc] at hD'
  rw [hB] at hD
  rw [hB'] at hD'
  have hne : coarseVec r m n ℓ c p *
      topRaw r m (c.vertex k) (c.vertex (k + 2)) (c.vertex (k + 1)) ≠ 0 :=
    mul_ne_zero (coarseVec_ne_zero hp) (topRaw_ne_zero h1 h2)
  have hE := eta_ne_zero (window_le hk) p
  have hE' := eta_ne_zero (window_le hk) p'
  have hDc := congrArg Complex.ofReal hD
  have hDc' := congrArg Complex.ofReal hD'
  push_cast at hDc hDc'
  have key : v c * (topRaw r m (c.vertex k) (c.vertex (k + 2)) (c'.vertex (k + 1)) : ℂ) =
      v c' * (topRaw r m (c.vertex k) (c.vertex (k + 2)) (c.vertex (k + 1)) : ℂ) := by
    rw [hD] at hne
    have hne' : ((coarseVec r m n ℓ c p : ℂ) *
        (topRaw r m (c.vertex k) (c.vertex (k + 2)) (c.vertex (k + 1)) : ℂ)) *
          (eta r (m * k) (m + m) p' : ℂ) ≠ 0 := by
      rw [hDc]
      exact_mod_cast mul_ne_zero hne hE'
    refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right hne')
    linear_combination
      ((topRaw r m (c.vertex k) (c.vertex (k + 2)) (c.vertex (k + 1)) : ℂ) *
        (topRaw r m (c.vertex k) (c.vertex (k + 2)) (c'.vertex (k + 1)) : ℂ)) * hP +
      (v c' * (topRaw r m (c.vertex k) (c.vertex (k + 2)) (c.vertex (k + 1)) : ℂ) *
        (eta r (m * k) (m + m) p : ℂ)) * hDc' -
      (v c' * (topRaw r m (c.vertex k) (c.vertex (k + 2)) (c.vertex (k + 1)) : ℂ) *
        (eta r (m * k) (m + m) p' : ℂ)) * hDc
  unfold topVec
  rw [if_pos hT, if_pos hT]
  push_cast
  rw [← mul_div_assoc, ← mul_div_assoc, key]

/-! ### The middle vertices under `TopAdm` -/

/-- When the top channel occurs between the vertices `a` and `d`, every walk of `2 m` steps
from `a` to `d` is at an admissible middle vertex after `m` steps. -/
theorem TopAdm.adm_vertex {a d : ℕ} (hT : TopAdm r m a d) {N : ℕ} (p : Path r N ℓ) {s : ℕ}
    (hs : s + (m + m) ≤ N) (ha : p.vertex s = a) (hd : p.vertex (s + (m + m)) = d) :
    Adm r m a (p.vertex (s + m)) ∧ Adm r m (p.vertex (s + m)) d := by
  have l1 := Seg.vertex_le_add (a := 1) p (i := s) (j := m) (by omega)
  have l2 := Seg.vertex_le_add (a := 1) p (i := s + m) (j := m) (by omega)
  have q1 := Seg.vertex_add_parity (a := 1) p (i := s) (j := m) (by omega)
  have q2 := Seg.vertex_add_parity (a := 1) p (i := s + m) (j := m) (by omega)
  have n1 := p.vertex_ne_zero (j := s + m) (by omega)
  rw [show s + m + m = s + (m + m) by omega] at l2 q2
  simp only [← Path.vertex_eq_segVertex] at l1 l2 q1 q2
  rw [ha] at l1 q1
  rw [hd] at l2 q2
  unfold TopAdm at hT
  unfold Adm
  omega

/-- The squares of the coordinates of the top vector at the middle vertices of the coarse walks
that differ from a coarse walk in the vertex `k + 1` only add up to `1`. -/
theorem sum_topVec_sq_of_agree (hk : k + 2 ≤ n) (c : CPath r m n ℓ)
    (hT : TopAdm r m (c.vertex k) (c.vertex (k + 2))) :
    ∑ c' : CPath r m n ℓ,
      (if ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → c.1 j = c'.1 j then
        topVec r m (c.vertex k) (c.vertex (k + 2)) (c'.vertex (k + 1)) ^ 2 else 0) = 1 := by
  rw [← Finset.sum_filter, ← sum_topVec_sq hT]
  refine Finset.sum_of_injOn (fun c' : CPath r m n ℓ => c'.vertex (k + 1)) ?_ ?_ ?_
    fun _ _ => rfl
  · intro c₁ h₁ c₂ h₂ e
    rw [Finset.mem_coe, Finset.mem_filter, CPath.agree_iff] at h₁ h₂
    refine CPath.ext_vertex fun j hj => ?_
    by_cases hj1 : j = k + 1
    · rw [hj1]
      exact e
    · rw [← h₁.2 j hj hj1, ← h₂.2 j hj hj1]
  · intro c' _
    exact Finset.mem_coe.2 (Finset.mem_range.2 (c'.vertex_lt (by omega)))
  · intro x _ hx
    by_contra hne
    have h := not_not.1 fun h => hne (by rw [topVec_eq_zero h, zero_pow two_ne_zero])
    refine hx ⟨c.update k x hk h.2.1 h.2.2, ?_, c.vertex_update_self k x hk h.2.1 h.2.2⟩
    rw [Finset.mem_coe, Finset.mem_filter, CPath.agree_iff]
    exact ⟨Finset.mem_univ _, fun j hj hj1 =>
      (c.vertex_update_of_ne k x hk h.2.1 h.2.2 hj hj1).symm⟩

/-! ### The columns of the projector on the top vectors -/

/-- The walk `p` passes through the vertices of the coarse walk `c` at the ends of the cables,
except possibly at the common end of the cables `k` and `k + 1`. -/
def ThroughAway (c : CPath r m n ℓ) (k : ℕ) (p : Path r (m * n) ℓ) : Prop :=
  ∀ j, j ≤ n → j ≠ k + 1 → p.vertex (m * j) = c.vertex j

/-- It is decidable whether a walk satisfies `ThroughAway c k`. -/
instance ThroughAway.instDecidablePred (c : CPath r m n ℓ) (k : ℕ) :
    DecidablePred (ThroughAway c k) := fun _ => by
  unfold ThroughAway
  infer_instance

/-- The matrix of the face model on the coarse walks whose local matrices are the projectors on
the top vectors. -/
noncomputable abbrev topGen (r m n ℓ k : ℕ) : Matrix (CPath r m n ℓ) (CPath r m n ℓ) ℂ :=
  Face.gen r (Adm r m) (fun a d x y => ((topVec r m a d x * topVec r m a d y : ℝ) : ℂ)) n ℓ k

/-- The entry of `topGen r m n ℓ k` at coarse walks `c`, `c'` is `0` unless they agree at every
position other than `k + 1`; then it is the product of the two values of the top vector of the
vertices of `c'` at `k` and `k + 2`, taken at the middle vertices of `c` and of `c'`, those at the
position `k + 1`. -/
theorem topGen_apply (c c' : CPath r m n ℓ) :
    topGen r m n ℓ k c c' =
      if ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → c.1 j = c'.1 j then
        ((topVec r m (c'.vertex k) (c'.vertex (k + 2)) (c.vertex (k + 1)) *
          topVec r m (c'.vertex k) (c'.vertex (k + 2)) (c'.vertex (k + 1)) : ℝ) : ℂ)
      else 0 :=
  rfl

/-- The image under the coarse isometry of a column of the projector on the top vectors of the
cables `k` and `k + 1`: a multiple of the product of the factors over the interior times of the
cables and the time between the two cables, on the walks through the other vertices of the
coarse walk of the column. -/
theorem coarse_topGen_apply (hk : k + 2 ≤ n) (c : CPath r m n ℓ)
    (hT : TopAdm r m (c.vertex k) (c.vertex (k + 2))) (p : Path r (m * n) ℓ) :
    coarse r m n ℓ (fun c' => topGen r m n ℓ k c' c) p =
      ((topVec r m (c.vertex k) (c.vertex (k + 2)) (c.vertex (k + 1)) /
          (Real.sqrt (∑ y ∈ Finset.range r, topRaw r m (c.vertex k) (c.vertex (k + 2)) y ^ 2) *
            Real.sqrt (c.outerNormSq k)) : ℝ) : ℂ) *
        if ThroughAway c k p then
          ((∏ t ∈ insert (m * k + m) (interior m n), etaFactor r (p.vertex t) : ℝ) : ℂ)
        else 0 := by
  rw [coarse_apply]
  by_cases hP : ThroughAway c k p
  · rw [if_pos hP]
    have e0 : p.vertex (m * k) = c.vertex k := hP k (by omega) (by omega)
    have e2 : p.vertex (m * k + (m + m)) = c.vertex (k + 2) := by
      rw [← hP (k + 2) (by omega) (by omega)]
      congr 1
      ring
    obtain ⟨h1, h2⟩ := hT.adm_vertex p (window_le hk) e0 e2
    have hc₀ : Through (c.update k (p.vertex (m * k + m)) hk h1 h2) p := by
      intro j hj
      by_cases hj1 : j = k + 1
      · subst hj1
        rw [CPath.vertex_update_self, Nat.mul_succ]
      · rw [CPath.vertex_update_of_ne _ _ _ _ _ _ hj hj1]
        exact hP j hj hj1
    have hcc : ∀ j, j ≤ n → j ≠ k + 1 →
        (c.update k (p.vertex (m * k + m)) hk h1 h2).vertex j = c.vertex j :=
      fun j hj hj1 => CPath.vertex_update_of_ne _ _ _ _ _ _ hj hj1
    rw [Finset.sum_eq_single (c.update k (p.vertex (m * k + m)) hk h1 h2)]
    · have hD := coarseVec_mul_topRaw hk hc₀
      rw [hcc k (by omega) (by omega), hcc (k + 2) (by omega) (by omega),
        CPath.vertex_update_self, CPath.outerNormSq_congr hcc] at hD
      have hnot : m * k + m ∉ interior m n := by
        rw [mem_interior, ← Nat.mul_succ, Nat.mul_mod_right]
        exact fun h => h.2.2 rfl
      have hS := Real.sqrt_pos.2 (sum_topRaw_sq_pos hT)
      have hO := Real.sqrt_pos.2 (c.outerNormSq_pos k)
      have hx : topVec r m (c.vertex k) (c.vertex (k + 2)) (p.vertex (m * k + m)) =
          topRaw r m (c.vertex k) (c.vertex (k + 2)) (p.vertex (m * k + m)) /
            Real.sqrt (∑ y ∈ Finset.range r, topRaw r m (c.vertex k) (c.vertex (k + 2)) y ^ 2) := by
        unfold topVec
        rw [if_pos hT]
      rw [topGen_apply, if_pos ((CPath.agree_iff _ c (k + 1)).2 hcc),
        CPath.vertex_update_self, Finset.prod_insert hnot, hx, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul]
      congr 1
      rw [show ∀ x y z w : ℝ, x / y * z * w = z / y * (w * x) from fun x y z w => by ring, hD]
      field_simp
    · intro c' _ hc'
      by_cases hag : ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → c'.1 j = c.1 j
      · have hT' : ¬ Through c' p := fun h' => hc' (CPath.ext_vertex fun j hj => by
          by_cases hj1 : j = k + 1
          · subst hj1
            rw [CPath.vertex_update_self, ← h' (k + 1) hj, Nat.mul_succ]
          · rw [hcc j hj hj1, (CPath.agree_iff c' c (k + 1)).1 hag j hj hj1])
        unfold coarseVec
        rw [if_neg hT', Complex.ofReal_zero, mul_zero]
      · rw [topGen_apply, if_neg hag, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hP, mul_zero]
    refine Finset.sum_eq_zero fun c' _ => ?_
    by_cases hag : ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → c'.1 j = c.1 j
    · have hT' : ¬ Through c' p := fun h' => hP fun j hj hj1 => by
        rw [h' j hj, (CPath.agree_iff c' c (k + 1)).1 hag j hj hj1]
      unfold coarseVec
      rw [if_neg hT', Complex.ofReal_zero, mul_zero]
    · rw [topGen_apply, if_neg hag, zero_mul]

/-- The boundary matrix of the cables `k` and `k + 1` kills the image under the coarse isometry
of every column of the projector on the top vectors. -/
theorem fineTL_mulVec_coarse_topGen (hm : 0 < m) (hk : k + 2 ≤ n) (c : CPath r m n ℓ) :
    fineTL r (m * n) ℓ (m * k + m - 1) *ᵥ
      coarse r m n ℓ (fun c' => topGen r m n ℓ k c' c) = 0 := by
  by_cases hT : TopAdm r m (c.vertex k) (c.vertex (k + 2))
  · have hlt : m * k + m - 1 < m * n - 1 := by
      have := window_le (m := m) hk
      omega
    have hcol : coarse r m n ℓ (fun c' => topGen r m n ℓ k c' c) =
        ((topVec r m (c.vertex k) (c.vertex (k + 2)) (c.vertex (k + 1)) /
          (Real.sqrt (∑ y ∈ Finset.range r, topRaw r m (c.vertex k) (c.vertex (k + 2)) y ^ 2) *
            Real.sqrt (c.outerNormSq k)) : ℝ) : ℂ) • fun p : Path r (m * n) ℓ =>
          if ThroughAway c k p then
            ((∏ t ∈ insert (m * k + m) (interior m n), etaFactor r (p.vertex t) : ℝ) : ℂ)
          else 0 :=
      funext fun p => coarse_topGen_apply hk c hT p
    rw [hcol, Matrix.mulVec_smul, fineTL_of_lt hlt,
      tl_mulVec_indicator_prod_etaFactor (insert (m * k + m) (interior m n)) (ThroughAway c k),
      smul_zero]
    · intro p q hpq
      have key : ∀ j, j ≤ n → j ≠ k + 1 → p.vertex (m * j) = q.vertex (m * j) := by
        intro j hj hj1
        have hjN : m * j < m * n + 1 := by
          have := Nat.mul_le_mul_left m hj
          omega
        rw [p.vertex_eq hjN, q.vertex_eq hjN, hpq ⟨m * j, hjN⟩ (by
          rw [Finset.mem_insert, mem_interior, Nat.mul_mod_right, ← Nat.mul_succ]
          rintro (e | h)
          · exact hj1 (Nat.eq_of_mul_eq_mul_left hm e)
          · exact h.2.2 rfl)]
      exact ⟨fun h j hj hj1 => by rw [← key j hj hj1, h j hj hj1],
        fun h j hj hj1 => by rw [key j hj hj1, h j hj hj1]⟩
    · intro p hp j hj hflat
      have e0 : p.vertex (m * k) = c.vertex k := hp k (by omega) (by omega)
      have e2 : p.vertex (m * k + (m + m)) = c.vertex (k + 2) := by
        rw [← hp (k + 2) (by omega) (by omega)]
        congr 1
        ring
      by_cases hw : m * k < j ∧ j < m * k + (m + m)
      · unfold TopAdm at hT
        exact ⟨p.two_le_of_window (window_le hk) hw.1 hw.2 hflat (by rw [e0, e2]; omega),
          p.add_two_le_of_window (window_le hk) hw.1 hw.2 hflat (by rw [e0, e2]; omega)⟩
      · have hji : j ∈ interior m n := by
          rcases Finset.mem_insert.1 hj with rfl | h
          · exact absurd ⟨by omega, by omega⟩ hw
          · exact h
        rw [mem_interior] at hji
        obtain ⟨hj0, hjN, hjm⟩ := hji
        have hd := Nat.div_add_mod j m
        have hlt' := Nat.mod_lt j hm
        have hq : j / m < n := by
          by_contra hcon
          have := Nat.mul_le_mul_left m (Nat.le_of_not_lt hcon)
          omega
        have hsk : m * (j / m) + m ≤ m * n := by
          have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hq)
          rw [Nat.mul_succ] at this
          exact this
        have hqk : j / m ≠ k := by
          intro e
          rw [e] at hd
          exact hw ⟨by omega, by omega⟩
        have hqk1 : j / m ≠ k + 1 := by
          intro e
          rw [e, Nat.mul_succ] at hd
          exact hw ⟨by omega, by omega⟩
        have ea : p.vertex (m * (j / m)) = c.vertex (j / m) := hp _ (by omega) hqk1
        have eb : p.vertex (m * (j / m) + m) = c.vertex (j / m + 1) := by
          rw [← Nat.mul_succ]
          exact hp _ (by omega) (by omega)
        obtain ⟨-, -, -, -, -, h6, h7⟩ := c.adm hq
        exact ⟨p.two_le_of_window hsk (by omega) (by omega) hflat (by rw [ea, eb]; omega),
          p.add_two_le_of_window hsk (by omega) (by omega) hflat (by rw [ea, eb]; omega)⟩
    · change m * k + m - 1 + 1 ∈ insert (m * k + m) (interior m n)
      rw [show m * k + m - 1 + 1 = m * k + m by omega]
      exact Finset.mem_insert_self _ _
  · have h0 : (fun c' => topGen r m n ℓ k c' c) = 0 := by
      funext c'
      rw [topGen_apply]
      split_ifs
      · rw [topVec_eq_zero (x := c.vertex (k + 1)) fun h => hT h.1, mul_zero,
          Complex.ofReal_zero]
        rfl
      · rfl
    rw [h0, map_zero, Matrix.mulVec_zero]

/-! ### The kernel of the boundary matrix -/

/-- **Top vectors.** Inside the cable space, in the coarse coordinates, the kernel of the
Temperley–Lieb matrix at the common boundary of the cables `k` and `k + 1` is the range of the
projector of the face model whose local matrices are the projectors on the top vectors: the
boundary matrix kills `coarse v` exactly when this projector fixes `v`. -/
theorem fineTL_mulVec_coarse_eq_zero_iff (hm : 0 < m) (hk : k + 2 ≤ n) (v : CPath r m n ℓ → ℂ) :
    fineTL r (m * n) ℓ (m * k + m - 1) *ᵥ coarse r m n ℓ v = 0 ↔
      Face.gen r (Adm r m) (fun a d x y => ((topVec r m a d x * topVec r m a d y : ℝ) : ℂ))
        n ℓ k *ᵥ v = v := by
  change _ ↔ topGen r m n ℓ k *ᵥ v = v
  constructor
  · intro hv
    funext c
    rw [Matrix.mulVec, dotProduct]
    by_cases hT : TopAdm r m (c.vertex k) (c.vertex (k + 2))
    · have hterm : ∀ c' : CPath r m n ℓ, topGen r m n ℓ k c c' * v c' =
          v c * (((if ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → c.1 j = c'.1 j then
            topVec r m (c.vertex k) (c.vertex (k + 2)) (c'.vertex (k + 1)) ^ 2
          else 0 : ℝ)) : ℂ) := by
        intro c'
        rw [topGen_apply]
        by_cases hag : ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → c.1 j = c'.1 j
        · have hcc := (CPath.agree_iff c c' (k + 1)).1 hag
          have hR := mul_topVec_eq_mul_topVec hm hk hv hcc hT
          rw [if_pos hag, if_pos hag, ← hcc k (by omega) (by omega),
            ← hcc (k + 2) (by omega) (by omega)]
          push_cast
          linear_combination
            (-(topVec r m (c.vertex k) (c.vertex (k + 2)) (c'.vertex (k + 1)) : ℂ)) * hR
        · rw [if_neg hag, if_neg hag, zero_mul, Complex.ofReal_zero, mul_zero]
      rw [Finset.sum_congr rfl fun c' _ => hterm c', ← Finset.mul_sum, ← Complex.ofReal_sum,
        sum_topVec_sq_of_agree hk c hT, Complex.ofReal_one, mul_one]
    · rw [eq_zero_of_not_topAdm hk hv c hT]
      refine Finset.sum_eq_zero fun c' _ => ?_
      rw [topGen_apply]
      by_cases hag : ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → c.1 j = c'.1 j
      · have hcc := (CPath.agree_iff c c' (k + 1)).1 hag
        rw [if_pos hag, ← hcc k (by omega) (by omega), ← hcc (k + 2) (by omega) (by omega),
          topVec_eq_zero (x := c.vertex (k + 1)) fun h => hT h.1, zero_mul,
          Complex.ofReal_zero, zero_mul]
      · rw [if_neg hag, zero_mul]
  · intro hTv
    have hsum : topGen r m n ℓ k *ᵥ v = ∑ c, v c • fun c' => topGen r m n ℓ k c' c := by
      funext c'
      rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
      exact Finset.sum_congr rfl fun c _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [← hTv, hsum, map_sum, Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [map_smul, Matrix.mulVec_smul, fineTL_mulVec_coarse_topGen hm hk c, smul_zero]

end Cable

end JonesRep
