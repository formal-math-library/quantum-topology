import Canon.Lemmas.JonesRep.LastBraid

/-!
# Vectors on walks killed by the Temperley–Lieb generators of a window

A *window* of a walk of `N` steps consists of the times strictly between `s` and `s + k`. The
Temperley–Lieb generators `tl r N ℓ i` with `s ≤ i` and `i + 2 ≤ s + k` change a walk at these
times only. With `a` and `d` the vertices of a walk at the times `s` and `s + k`, the window is
*admissible* when `k + 2 ≤ a + d` and `a + d + k + 2 ≤ 2 r`; then no walk with these ends can
leave the vertices `1, …, r - 1` inside the window.

The vectors killed by all generators of a window are described:

* `JonesRep.tl_mulVec_indicator_prod_etaFactor`: the product of the factors
  `etaFactor r a = (-1) ^ (a / 2) / √(weight r a)` over a set of times, cut off by a condition on
  the other times which excludes the flips that would leave the line, is killed by the
  generators at these times;
* `JonesRep.eq_zero_of_not_admissible`: a vector killed by the generators of a window vanishes
  at every walk whose window is not admissible;
* `JonesRep.mul_eta_eq_mul_eta`: on the walks that agree outside an admissible window such a
  vector is proportional to `JonesRep.eta`, the product of the factors over the window.

So the generators of an admissible window have, for fixed vertices outside the window, a joint
kernel of dimension one, spanned by `eta`: this is the image of the Jones–Wenzl idempotent on
the strands of the window.

The proofs move a walk at one time: at a time `j` where a walk is at the same vertex `z` before
and after, it is at `z + 1` (a peak) or at `z - 1` (a valley), and a generator relates the values
of a vector at the two walks (`sqrt_weight_mul_add_eq_zero`), or kills the value when the other
walk would leave the line (`eq_zero_of_vertex_eq_one`, `eq_zero_of_vertex_add_one_eq`). A walk
without peaks inside a window first descends and then ascends; this gives the inequality
`k + 2 ≤ a + d` (`add_two_le_of_no_peak`) and the uniqueness of such a walk
(`walk_eq_of_no_peak`).
-/

namespace JonesRep

open Matrix

variable {r N ℓ : ℕ}

/-! ### The factors -/

/-- The factor of a vertex in a top vector: a sign that changes when the vertex moves by two,
divided by the square root of the weight. -/
noncomputable def etaFactor (r a : ℕ) : ℝ :=
  (-1) ^ (a / 2) / Real.sqrt (weight r a)

/-- The product of the factors of the vertices that a walk visits strictly between the times
`s` and `s + k`. -/
noncomputable def eta (r s k : ℕ) (p : Path r N ℓ) : ℝ :=
  ∏ j ∈ Finset.Ioo s (s + k), etaFactor r (p.vertex j)

/-- The factor of a vertex of the line is not zero. -/
theorem etaFactor_ne_zero {a : ℕ} (h0 : a ≠ 0) (h : a < r) : etaFactor r a ≠ 0 := by
  unfold etaFactor
  exact div_ne_zero (pow_ne_zero _ (by norm_num)) (Real.sqrt_pos.2 (weight_pos h0 h)).ne'

/-- The product of the factors over a window of a walk is not zero. -/
theorem eta_ne_zero {s k : ℕ} (hsk : s + k ≤ N) (p : Path r N ℓ) : eta r s k p ≠ 0 := by
  unfold eta
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  rw [Finset.mem_Ioo] at hj
  have hjN : j < N + 1 := by omega
  exact etaFactor_ne_zero (p.vertex_ne_zero hjN) (p.vertex_lt hjN)

/-- The factor of a vertex times the square root of its weight is the sign. -/
theorem sqrt_weight_mul_etaFactor {a : ℕ} (h0 : a ≠ 0) (h : a < r) :
    Real.sqrt (weight r a) * etaFactor r a = (-1) ^ (a / 2) := by
  unfold etaFactor
  rw [mul_div_cancel₀ _ (Real.sqrt_pos.2 (weight_pos h0 h)).ne']

/-- The sign of a vertex changes when the vertex moves by two. -/
theorem neg_one_pow_add_two_div_two (a : ℕ) :
    (-1 : ℝ) ^ ((a + 2) / 2) = -(-1) ^ (a / 2) := by
  rw [Nat.add_div_right a (by norm_num), pow_succ]
  ring

/-! ### Walks that agree away from one time -/

/-- Walks that agree away from the time `m` visit the same vertex at every other time. -/
theorem Path.vertex_eq_of_agree {p q : Path r N ℓ} {m : ℕ}
    (h : ∀ j : Fin (N + 1), (j : ℕ) ≠ m → p.1 j = q.1 j) {t : ℕ} (ht : t ≠ m) :
    p.vertex t = q.vertex t := by
  by_cases htN : t < N + 1
  · rw [p.vertex_eq htN, q.vertex_eq htN, h ⟨t, htN⟩ ht]
  · simp [Path.vertex, htN]

/-- Walks that agree away from the time `m` and visit the same vertex at the time `m` are
equal. -/
theorem Path.eq_of_agree {p q : Path r N ℓ} {m : ℕ}
    (h : ∀ j : Fin (N + 1), (j : ℕ) ≠ m → p.1 j = q.1 j) (hm : p.vertex m = q.vertex m) :
    p = q := by
  apply Path.ext_vertex
  intro j _
  by_cases hj : j = m
  · rw [hj, hm]
  · exact Path.vertex_eq_of_agree h hj

/-- A walk that is at the same vertex `z` before and after the time `j` can be moved at the
time `j` to any neighbour `x` of `z` on the line. -/
theorem Path.exists_update (p : Path r N ℓ) {j x : ℕ} (hj0 : 0 < j) (hjN : j < N)
    (h : p.vertex (j - 1) = p.vertex (j + 1)) (hx0 : x ≠ 0) (hxr : x < r)
    (hx : x + 1 = p.vertex (j - 1) ∨ p.vertex (j - 1) + 1 = x) :
    ∃ p' : Path r N ℓ, (∀ t : Fin (N + 1), (t : ℕ) ≠ j → p'.1 t = p.1 t) ∧ p'.vertex j = x := by
  have hjN' : j < N + 1 := by omega
  have hu_ne : ∀ t : Fin (N + 1), (t : ℕ) ≠ j →
      Function.update p.1 ⟨j, hjN'⟩ ⟨x, hxr⟩ t = p.1 t := by
    intro t ht
    rw [Function.update_of_ne]
    intro h'
    exact ht (by rw [h'])
  have hu_val : ∀ (t : ℕ) (ht : t < N + 1),
      (Function.update p.1 ⟨j, hjN'⟩ ⟨x, hxr⟩ ⟨t, ht⟩ : ℕ) = if t = j then x else p.vertex t := by
    intro t ht
    rw [update_mk_apply, p.vertex_eq ht]
    split_ifs <;> rfl
  have hpath : IsPath r N ℓ (Function.update p.1 ⟨j, hjN'⟩ ⟨x, hxr⟩) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hu_ne 0 (by rw [Fin.val_zero]; omega)]
      exact p.2.1
    · rw [hu_ne (Fin.last N) (by rw [Fin.val_last]; omega)]
      exact p.2.2.1
    · intro t
      have := hu_val t t.isLt
      have hp := p.vertex_ne_zero t.isLt
      rw [show (⟨(t : ℕ), t.isLt⟩ : Fin (N + 1)) = t from rfl] at this
      rw [this]
      split_ifs
      · exact hx0
      · exact hp
    · intro t
      have h1 := hu_val t (by omega)
      have h2 := hu_val (t + 1) (by omega)
      have hs := p.vertex_step t.isLt
      rw [show t.castSucc = (⟨(t : ℕ), by omega⟩ : Fin (N + 1)) from rfl,
        show t.succ = (⟨(t : ℕ) + 1, by omega⟩ : Fin (N + 1)) from rfl, h1, h2]
      by_cases ht : (t : ℕ) = j
      · rw [if_pos ht, if_neg (by omega), ht, ← h]
        omega
      · by_cases ht' : (t : ℕ) + 1 = j
        · rw [if_neg ht, if_pos ht']
          have e : p.vertex (t : ℕ) = p.vertex (j - 1) := by
            congr 1
            omega
          rw [e]
          omega
        · rw [if_neg ht, if_neg ht']
          exact hs
  have hval := hu_val j hjN'
  rw [if_pos rfl] at hval
  exact ⟨(⟨_, hpath⟩ : Path r N ℓ), hu_ne,
    (Path.vertex_eq (⟨_, hpath⟩ : Path r N ℓ) hjN').trans hval⟩

/-! ### One generator -/

/-- The entries of a Temperley–Lieb generator vanish unless the two walks agree away from its
time. -/
theorem tl_eq_zero_of_not_agree (i : Fin (N - 1)) (p q : Path r N ℓ)
    (h : ¬ ∀ j : Fin (N + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j) : tl r N ℓ i p q = 0 := by
  unfold tl
  rw [if_neg fun hh => h hh.1]

/-- The entry of a Temperley–Lieb generator at two walks that agree away from its time, at a
walk that is at the same vertex before and after. -/
theorem tl_apply_of_agree (i : Fin (N - 1)) {p p' : Path r N ℓ}
    (hag : ∀ j : Fin (N + 1), (j : ℕ) ≠ i + 1 → p'.1 j = p.1 j)
    (h : p.vertex i = p.vertex (i + 2)) :
    tl r N ℓ i p p' =
      Real.sqrt (weight r (p.vertex (i + 1)) * weight r (p'.vertex (i + 1))) /
        weight r (p.vertex i) := by
  have e0 : p'.vertex i = p.vertex i := Path.vertex_eq_of_agree hag (by omega)
  have e2 : p'.vertex (i + 2) = p.vertex (i + 2) := Path.vertex_eq_of_agree hag (by omega)
  unfold tl
  rw [if_pos ⟨fun j hj => (hag j hj).symm, by rw [e0, e2]; exact h⟩, e0]

/-- A Temperley–Lieb generator maps every vector to a vector that vanishes at the walks which
are at different vertices before and after its time. -/
theorem tl_mulVec_apply_of_vertex_ne (i : Fin (N - 1)) (v : Path r N ℓ → ℂ) (p : Path r N ℓ)
    (h : p.vertex i ≠ p.vertex (i + 2)) :
    ((tl r N ℓ i).map Complex.ofReal *ᵥ v) p = 0 := by
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro q _
  rw [Matrix.map_apply]
  by_cases hag : ∀ j : Fin (N + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j
  · have e1 : p.vertex i = q.vertex i := Path.vertex_eq_of_agree hag (by omega)
    have e2 : p.vertex (i + 2) = q.vertex (i + 2) := Path.vertex_eq_of_agree hag (by omega)
    rw [tl_eq_zero_of_vertex_ne i p q (by rw [← e1, ← e2]; exact h)]
    simp
  · rw [tl_eq_zero_of_not_agree i p q hag]
    simp

/-- At a walk `p` that has a second walk `p'` agreeing with it away from the time of a
Temperley–Lieb generator, the generator involves the values of a vector at `p` and `p'` only. -/
theorem tl_mulVec_apply_eq_add (i : Fin (N - 1)) (v : Path r N ℓ → ℂ) {p p' : Path r N ℓ}
    (hag : ∀ j : Fin (N + 1), (j : ℕ) ≠ i + 1 → p'.1 j = p.1 j)
    (hne : p'.vertex (i + 1) ≠ p.vertex (i + 1)) :
    ((tl r N ℓ i).map Complex.ofReal *ᵥ v) p =
      (tl r N ℓ i p p : ℂ) * v p + (tl r N ℓ i p p' : ℂ) * v p' := by
  have hiN := i.isLt
  have hpp' : p ≠ p' := fun h => hne (by rw [h])
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_add p p' hpp']
  · rfl
  · rintro q ⟨hq, hq'⟩
    rw [Matrix.map_apply]
    by_cases hq_ag : ∀ j : Fin (N + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j
    · exfalso
      have e0 : p.vertex i = q.vertex i := Path.vertex_eq_of_agree hq_ag (by omega)
      have e0' : p'.vertex i = p.vertex i := Path.vertex_eq_of_agree hag (by omega)
      have s1 := p.vertex_step (k := i) (by omega)
      have s2 := p'.vertex_step (k := i) (by omega)
      have s3 := q.vertex_step (k := i) (by omega)
      have hcase : q.vertex (i + 1) = p.vertex (i + 1) ∨ q.vertex (i + 1) = p'.vertex (i + 1) := by
        omega
      rcases hcase with hc | hc
      · exact hq (Path.eq_of_agree (fun j hj => (hq_ag j hj).symm) hc)
      · exact hq' (Path.eq_of_agree (fun j hj => ((hag j hj).trans (hq_ag j hj)).symm) hc)
    · rw [tl_eq_zero_of_not_agree i p q hq_ag]
      simp

/-- At a walk `p` such that no other walk agrees with it away from the time of a
Temperley–Lieb generator, the generator multiplies the value of a vector. -/
theorem tl_mulVec_apply_eq_single (i : Fin (N - 1)) (v : Path r N ℓ → ℂ) {p : Path r N ℓ}
    (huniq : ∀ q : Path r N ℓ, (∀ j : Fin (N + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j) → q = p) :
    ((tl r N ℓ i).map Complex.ofReal *ᵥ v) p = (tl r N ℓ i p p : ℂ) * v p := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single p]
  · rfl
  · intro q hq
    rw [Matrix.map_apply]
    by_cases hq_ag : ∀ j : Fin (N + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j
    · exact absurd (huniq q hq_ag) hq
    · rw [tl_eq_zero_of_not_agree i p q hq_ag]
      simp

/-- The relation that a Temperley–Lieb generator killing `v` imposes on the values of `v` at
the two walks that differ at its time: `√λ_b v(p) + √λ_b' v(p') = 0`, with `b`, `b'` the vertices
of the two walks at that time. -/
theorem sqrt_weight_mul_add_eq_zero (i : Fin (N - 1)) {v : Path r N ℓ → ℂ}
    (hv : (tl r N ℓ i).map Complex.ofReal *ᵥ v = 0) {p p' : Path r N ℓ}
    (h : p.vertex i = p.vertex (i + 2))
    (hag : ∀ j : Fin (N + 1), (j : ℕ) ≠ i + 1 → p'.1 j = p.1 j)
    (hne : p'.vertex (i + 1) ≠ p.vertex (i + 1)) :
    (Real.sqrt (weight r (p.vertex (i + 1))) : ℂ) * v p +
      (Real.sqrt (weight r (p'.vertex (i + 1))) : ℂ) * v p' = 0 := by
  have hiN := i.isLt
  have h0 : ((tl r N ℓ i).map Complex.ofReal *ᵥ v) p = 0 := by rw [hv]; rfl
  have hb : 0 < weight r (p.vertex (i + 1)) := p.weight_vertex_pos (by omega)
  have hz : 0 < weight r (p.vertex i) := p.weight_vertex_pos (by omega)
  rw [tl_mulVec_apply_eq_add i v hag hne, tl_diag i p h, tl_apply_of_agree i hag h,
    Real.sqrt_mul hb.le] at h0
  have hS : (Real.sqrt (weight r (p.vertex (i + 1))) : ℂ) *
      (Real.sqrt (weight r (p.vertex (i + 1))) : ℂ) = (weight r (p.vertex (i + 1)) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hb.le]
  have hne0 : ((Real.sqrt (weight r (p.vertex (i + 1))) / weight r (p.vertex i) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (div_pos (Real.sqrt_pos.2 hb) hz).ne'
  refine (mul_eq_zero.1 ?_).resolve_left hne0
  push_cast at h0 ⊢
  linear_combination h0 + (v p / (weight r (p.vertex i) : ℂ)) * hS

/-- A vector killed by a Temperley–Lieb generator vanishes at the walks that are at the vertex
`1` before and after its time: the peak over `1` has no valley to pair with. -/
theorem eq_zero_of_vertex_eq_one (i : Fin (N - 1)) {v : Path r N ℓ → ℂ}
    (hv : (tl r N ℓ i).map Complex.ofReal *ᵥ v = 0) {p : Path r N ℓ}
    (h : p.vertex i = p.vertex (i + 2)) (h1 : p.vertex i = 1) : v p = 0 := by
  have hiN := i.isLt
  have huniq : ∀ q : Path r N ℓ,
      (∀ j : Fin (N + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j) → q = p := by
    intro q hq
    apply Path.eq_of_agree (fun j hj => (hq j hj).symm)
    have e0 : p.vertex i = q.vertex i := Path.vertex_eq_of_agree hq (by omega)
    have s1 := p.vertex_step (k := i) (by omega)
    have s3 := q.vertex_step (k := i) (by omega)
    have n1 := p.vertex_ne_zero (j := i + 1) (by omega)
    have n3 := q.vertex_ne_zero (j := i + 1) (by omega)
    omega
  have h0 : ((tl r N ℓ i).map Complex.ofReal *ᵥ v) p = 0 := by rw [hv]; rfl
  rw [tl_mulVec_apply_eq_single i v huniq, tl_diag i p h] at h0
  have hb := p.weight_vertex_pos (j := i + 1) (by omega)
  have hz := p.weight_vertex_pos (j := i) (by omega)
  exact (mul_eq_zero.1 h0).resolve_left (Complex.ofReal_ne_zero.2 (div_pos hb hz).ne')

/-- A vector killed by a Temperley–Lieb generator vanishes at the walks that are at the vertex
`r - 1` before and after its time: the valley under `r - 1` has no peak to pair with. -/
theorem eq_zero_of_vertex_add_one_eq (i : Fin (N - 1)) {v : Path r N ℓ → ℂ}
    (hv : (tl r N ℓ i).map Complex.ofReal *ᵥ v = 0) {p : Path r N ℓ}
    (h : p.vertex i = p.vertex (i + 2)) (h1 : p.vertex i + 1 = r) : v p = 0 := by
  have hiN := i.isLt
  have huniq : ∀ q : Path r N ℓ,
      (∀ j : Fin (N + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j) → q = p := by
    intro q hq
    apply Path.eq_of_agree (fun j hj => (hq j hj).symm)
    have e0 : p.vertex i = q.vertex i := Path.vertex_eq_of_agree hq (by omega)
    have s1 := p.vertex_step (k := i) (by omega)
    have s3 := q.vertex_step (k := i) (by omega)
    have n1 := p.vertex_lt (j := i + 1) (by omega)
    have n3 := q.vertex_lt (j := i + 1) (by omega)
    omega
  have h0 : ((tl r N ℓ i).map Complex.ofReal *ᵥ v) p = 0 := by rw [hv]; rfl
  rw [tl_mulVec_apply_eq_single i v huniq, tl_diag i p h] at h0
  have hb := p.weight_vertex_pos (j := i + 1) (by omega)
  have hz := p.weight_vertex_pos (j := i) (by omega)
  exact (mul_eq_zero.1 h0).resolve_left (Complex.ofReal_ne_zero.2 (div_pos hb hz).ne')

/-! ### The product of the factors is killed -/

/-- (K) The product of the factors over a set `J` of times, cut off by a condition `P` on the
vertices at the other times under which no flip at a time of `J` leaves the line, is killed by
the Temperley–Lieb generators at the times of `J`. -/
theorem tl_mulVec_indicator_prod_etaFactor (J : Finset ℕ) (P : Path r N ℓ → Prop)
    [DecidablePred P]
    (hP : ∀ p q : Path r N ℓ, (∀ j : Fin (N + 1), (j : ℕ) ∉ J → p.1 j = q.1 j) → (P p ↔ P q))
    (hadm : ∀ p, P p → ∀ j ∈ J, p.vertex (j - 1) = p.vertex (j + 1) →
      2 ≤ p.vertex (j - 1) ∧ p.vertex (j - 1) + 2 ≤ r)
    (i : Fin (N - 1)) (hi : (i : ℕ) + 1 ∈ J) :
    (tl r N ℓ i).map Complex.ofReal *ᵥ
      (fun p => if P p then ((∏ j ∈ J, etaFactor r (p.vertex j) : ℝ) : ℂ) else 0) = 0 := by
  have hiN := i.isLt
  funext p
  rw [Pi.zero_apply]
  by_cases hflat : p.vertex i = p.vertex (i + 2)
  · by_cases hPp : P p
    · -- the walk `p'` that differs from `p` at the time `i + 1`
      obtain ⟨hz2, hzr⟩ := hadm p hPp (i + 1) hi (by simpa [Nat.add_assoc] using hflat)
      rw [Nat.add_sub_cancel] at hz2 hzr
      have s1 := p.vertex_step (k := i) (by omega)
      obtain ⟨p', hag, hx⟩ := p.exists_update (j := i + 1)
        (x := 2 * p.vertex i - p.vertex (i + 1)) (by omega) (by omega)
        (by simpa [Nat.add_assoc] using hflat) (by omega) (by omega)
        (by rw [Nat.add_sub_cancel]; omega)
      have hne : p'.vertex (i + 1) ≠ p.vertex (i + 1) := by omega
      have hPp' : P p' :=
        (hP p p' fun j hj => (hag j fun h => hj (h ▸ hi)).symm).1 hPp
      have hb : 0 < weight r (p.vertex (i + 1)) := p.weight_vertex_pos (by omega)
      have hb0 := p.vertex_ne_zero (j := i + 1) (by omega)
      have hbr := p.vertex_lt (j := i + 1) (by omega)
      have hb0' := p'.vertex_ne_zero (j := i + 1) (by omega)
      have hbr' := p'.vertex_lt (j := i + 1) (by omega)
      have hrest : ∏ j ∈ J.erase (i + 1), etaFactor r (p'.vertex j) =
          ∏ j ∈ J.erase (i + 1), etaFactor r (p.vertex j) := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [Path.vertex_eq_of_agree hag (Finset.ne_of_mem_erase hj)]
      have hsign : (-1 : ℝ) ^ (p'.vertex (i + 1) / 2) = -(-1) ^ (p.vertex (i + 1) / 2) := by
        rcases (by omega : p'.vertex (i + 1) = p.vertex (i + 1) + 2 ∨
            p.vertex (i + 1) = p'.vertex (i + 1) + 2) with e | e
        · rw [e, neg_one_pow_add_two_div_two]
        · rw [e, neg_one_pow_add_two_div_two, neg_neg]
      rw [tl_mulVec_apply_eq_add i _ hag hne, tl_diag i p hflat, tl_apply_of_agree i hag hflat,
        if_pos hPp, if_pos hPp', ← Finset.mul_prod_erase J _ hi,
        ← Finset.mul_prod_erase J (fun j => etaFactor r (p'.vertex j)) hi, hrest,
        Real.sqrt_mul hb.le, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        Complex.ofReal_eq_zero]
      have e1 := sqrt_weight_mul_etaFactor hb0 hbr
      have e2 := sqrt_weight_mul_etaFactor hb0' hbr'
      rw [hsign] at e2
      have hS := Real.mul_self_sqrt hb.le
      linear_combination
        (Real.sqrt (weight r (p.vertex (i + 1))) / weight r (p.vertex i) *
          ∏ j ∈ J.erase (i + 1), etaFactor r (p.vertex j)) * (e1 + e2) -
        (etaFactor r (p.vertex (i + 1)) / weight r (p.vertex i) *
          ∏ j ∈ J.erase (i + 1), etaFactor r (p.vertex j)) * hS
    · -- the vector vanishes at all walks that agree with `p` away from the time `i + 1`
      rw [Matrix.mulVec, dotProduct]
      apply Finset.sum_eq_zero
      intro q _
      by_cases hq_ag : ∀ j : Fin (N + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j
      · have hPq : ¬ P q := fun hq =>
          hPp ((hP p q fun j hj => hq_ag j fun h => hj (h ▸ hi)).2 hq)
        rw [if_neg hPq, mul_zero]
      · rw [Matrix.map_apply, tl_eq_zero_of_not_agree i p q hq_ag]
        simp
  · exact tl_mulVec_apply_of_vertex_ne i _ p hflat

/-! ### Sequences with steps of size one -/

/-- A sequence with steps of size one changes by at most `d` in `d` steps. -/
theorem walk_le_add {f : ℕ → ℕ} {t : ℕ} (d : ℕ)
    (hstep : ∀ j, t ≤ j → j < t + d → f j + 1 = f (j + 1) ∨ f (j + 1) + 1 = f j) :
    f (t + d) ≤ f t + d ∧ f t ≤ f (t + d) + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ih := ih fun j hj hj' => hstep j hj (by omega)
    have hs := hstep (t + d) (by omega) (by omega)
    rw [← Nat.add_assoc]
    omega

/-- A sequence with steps of size one and without peaks keeps ascending after an ascending
step. -/
theorem walk_eq_add_of_no_peak {f : ℕ → ℕ} {t e : ℕ}
    (hstep : ∀ j, t ≤ j → j < e → f j + 1 = f (j + 1) ∨ f (j + 1) + 1 = f j)
    (hpeak : ∀ j, t < j → j < e → ¬ (f (j - 1) + 1 = f j ∧ f (j + 1) + 1 = f j))
    (hup : f t + 1 = f (t + 1)) (j : ℕ) (hj : t + j + 1 ≤ e) :
    f (t + j) = f t + j ∧ f (t + j + 1) = f t + j + 1 := by
  induction j with
  | zero => exact ⟨rfl, hup.symm⟩
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hs := hstep (t + j + 1) (by omega) (by omega)
    have hp := hpeak (t + j + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hp
    rw [← Nat.add_assoc]
    omega

/-- A positive sequence with steps of size one and without peaks between the times `s` and
`s + k` first descends and then ascends, so its values `a`, `d` at these times satisfy
`k + 2 ≤ a + d`. -/
theorem add_two_le_of_no_peak {f : ℕ → ℕ} (k : ℕ) : ∀ s : ℕ,
    (∀ j, s ≤ j → j < s + k → f j + 1 = f (j + 1) ∨ f (j + 1) + 1 = f j) →
    (∀ j, s ≤ j → j ≤ s + k → 1 ≤ f j) →
    (∀ j, s < j → j < s + k → ¬ (f (j - 1) + 1 = f j ∧ f (j + 1) + 1 = f j)) →
    k + 2 ≤ f s + f (s + k) := by
  induction k with
  | zero =>
    intro s _ hpos _
    have := hpos s le_rfl (by omega)
    change 0 + 2 ≤ f s + f s
    omega
  | succ k ih =>
    intro s hstep hpos hpeak
    have h1 := hpos s le_rfl (by omega)
    rcases hstep s le_rfl (by omega) with hup | hdown
    · have := (walk_eq_add_of_no_peak hstep hpeak hup k (by omega)).2
      rw [← Nat.add_assoc, this]
      omega
    · have := ih (s + 1) (fun j hj hj' => hstep j (by omega) (by omega))
        (fun j hj hj' => hpos j (by omega) (by omega))
        (fun j hj hj' => hpeak j (by omega) (by omega))
      rw [show s + (k + 1) = s + 1 + k by omega]
      omega

/-- Two sequences with steps of size one and without peaks between the times `s` and `s + k`
that agree at these two times agree in between. -/
theorem walk_eq_of_no_peak {f g : ℕ → ℕ} (k : ℕ) : ∀ s : ℕ,
    (∀ j, s ≤ j → j < s + k → f j + 1 = f (j + 1) ∨ f (j + 1) + 1 = f j) →
    (∀ j, s ≤ j → j < s + k → g j + 1 = g (j + 1) ∨ g (j + 1) + 1 = g j) →
    (∀ j, s < j → j < s + k → ¬ (f (j - 1) + 1 = f j ∧ f (j + 1) + 1 = f j)) →
    (∀ j, s < j → j < s + k → ¬ (g (j - 1) + 1 = g j ∧ g (j + 1) + 1 = g j)) →
    f s = g s → f (s + k) = g (s + k) → ∀ j, s ≤ j → j ≤ s + k → f j = g j := by
  induction k with
  | zero =>
    intro s _ _ _ _ h0 _ j hj hj'
    rw [show j = s by omega, h0]
  | succ k ih =>
    intro s hf hg pf pg h0 h1 j hj hj'
    have e : s + (k + 1) = s + k + 1 := by omega
    rw [e] at h1
    rcases hf s le_rfl (by omega) with fu | fd <;> rcases hg s le_rfl (by omega) with gu | gd
    · obtain ⟨i, rfl⟩ : ∃ i, j = s + i := ⟨j - s, by omega⟩
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact h0
      · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [← Nat.add_assoc, (walk_eq_add_of_no_peak hf pf fu i (by omega)).2,
          (walk_eq_add_of_no_peak hg pg gu i (by omega)).2, h0]
    · exfalso
      have hfk := (walk_eq_add_of_no_peak hf pf fu k (by omega)).2
      have hgk := (walk_le_add (f := g) (t := s + 1) k
        fun j hj hj' => hg j (by omega) (by omega)).1
      rw [show s + 1 + k = s + k + 1 by omega] at hgk
      omega
    · exfalso
      have hgk := (walk_eq_add_of_no_peak hg pg gu k (by omega)).2
      have hfk := (walk_le_add (f := f) (t := s + 1) k
        fun j hj hj' => hf j (by omega) (by omega)).1
      rw [show s + 1 + k = s + k + 1 by omega] at hfk
      omega
    · rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact h0
      · exact ih (s + 1) (fun j hj hj' => hf j (by omega) (by omega))
          (fun j hj hj' => hg j (by omega) (by omega))
          (fun j hj hj' => pf j (by omega) (by omega))
          (fun j hj hj' => pg j (by omega) (by omega)) (by omega)
          (by rw [show s + 1 + k = s + k + 1 by omega]; exact h1) j (by omega) (by omega)

/-! ### Windows -/

/-- In a window whose ends `a`, `d` satisfy `k + 2 ≤ a + d`, a walk has no peak over `1`. -/
theorem Path.two_le_of_window (p : Path r N ℓ) {s k j : ℕ} (hsk : s + k ≤ N) (hj : s < j)
    (hj' : j < s + k) (h : p.vertex (j - 1) = p.vertex (j + 1))
    (hadm : k + 2 ≤ p.vertex s + p.vertex (s + k)) : 2 ≤ p.vertex (j - 1) := by
  have h1 := (walk_le_add (f := p.vertex) (t := s) (j - 1 - s)
    fun t _ ht => p.vertex_step (by omega)).2
  have h2 := (walk_le_add (f := p.vertex) (t := j + 1) (s + k - (j + 1))
    fun t _ ht => p.vertex_step (by omega)).1
  rw [show s + (j - 1 - s) = j - 1 by omega] at h1
  rw [show j + 1 + (s + k - (j + 1)) = s + k by omega] at h2
  have hpos := p.vertex_ne_zero (j := j - 1) (by omega)
  omega

/-- In a window whose ends `a`, `d` satisfy `a + d + k + 2 ≤ 2 r`, a walk has no valley under
`r - 1`. -/
theorem Path.add_two_le_of_window (p : Path r N ℓ) {s k j : ℕ} (hsk : s + k ≤ N) (hj : s < j)
    (hj' : j < s + k) (h : p.vertex (j - 1) = p.vertex (j + 1))
    (hadm : p.vertex s + p.vertex (s + k) + k + 2 ≤ 2 * r) : p.vertex (j - 1) + 2 ≤ r := by
  have h1 := (walk_le_add (f := p.vertex) (t := s) (j - 1 - s)
    fun t _ ht => p.vertex_step (by omega)).1
  have h2 := (walk_le_add (f := p.vertex) (t := j + 1) (s + k - (j + 1))
    fun t _ ht => p.vertex_step (by omega)).2
  rw [show s + (j - 1 - s) = j - 1 by omega] at h1
  rw [show j + 1 + (s + k - (j + 1)) = s + k by omega] at h2
  omega

/-- The Temperley–Lieb generator that changes a walk at a time `j` inside a window. -/
theorem exists_fin_of_mem_window {s k j : ℕ} (hsk : s + k ≤ N) (hj : s < j) (hj' : j < s + k) :
    ∃ i : Fin (N - 1), (i : ℕ) + 1 = j ∧ s ≤ (i : ℕ) ∧ (i : ℕ) + 2 ≤ s + k :=
  ⟨⟨j - 1, by omega⟩, by simp only; omega, by simp only; omega, by simp only; omega⟩

/-! ### Windows that are not admissible -/

/-- A vector killed by the generators inside a window vanishes at the walks whose ends `a`,
`d` of the window have `a + d < k + 2`: moving peaks down leads to a peak over `1`. -/
theorem eq_zero_of_add_lt (v : Path r N ℓ → ℂ) {s k : ℕ} (hsk : s + k ≤ N)
    (hv : ∀ i : Fin (N - 1), s ≤ (i : ℕ) → (i : ℕ) + 2 ≤ s + k →
      (tl r N ℓ i).map Complex.ofReal *ᵥ v = 0) :
    ∀ (n : ℕ) (p : Path r N ℓ), ∑ j ∈ Finset.Ioo s (s + k), p.vertex j = n →
      p.vertex s + p.vertex (s + k) < k + 2 → v p = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hn h
    by_cases hpeak : ∃ j, s < j ∧ j < s + k ∧
        p.vertex (j - 1) + 1 = p.vertex j ∧ p.vertex (j + 1) + 1 = p.vertex j
    · obtain ⟨j, hj, hj', hl, hr⟩ := hpeak
      obtain ⟨i, rfl, his, hik⟩ := exists_fin_of_mem_window hsk hj hj'
      have hiN := i.isLt
      rw [Nat.add_sub_cancel] at hl
      replace hr : p.vertex (i + 2) + 1 = p.vertex (i + 1) := hr
      have hflat : p.vertex i = p.vertex (i + 2) := by omega
      have hvi := hv i his hik
      by_cases hz : p.vertex i = 1
      · exact eq_zero_of_vertex_eq_one i hvi hflat hz
      · have hpos := p.vertex_ne_zero (j := i) (by omega)
        have hlt := p.vertex_lt (j := i) (by omega)
        obtain ⟨p', hag, hx⟩ := p.exists_update (j := i + 1) (x := p.vertex i - 1) (by omega)
          (by omega) (by simpa [Nat.add_assoc] using hflat) (by omega) (by omega)
          (Or.inl (by rw [Nat.add_sub_cancel]; omega))
        have hne : p'.vertex (i + 1) ≠ p.vertex (i + 1) := by omega
        have hsum : ∑ t ∈ Finset.Ioo s (s + k), p'.vertex t < n := by
          rw [← hn]
          apply Finset.sum_lt_sum
          · intro t _
            by_cases htj : t = i + 1
            · rw [htj]
              omega
            · exact (Path.vertex_eq_of_agree hag htj).le
          · exact ⟨i + 1, Finset.mem_Ioo.2 ⟨hj, hj'⟩, by omega⟩
        have hs' : p'.vertex s = p.vertex s := Path.vertex_eq_of_agree hag (by omega)
        have he' : p'.vertex (s + k) = p.vertex (s + k) := Path.vertex_eq_of_agree hag (by omega)
        have hv' : v p' = 0 := ih _ hsum p' rfl (by rw [hs', he']; exact h)
        have heq := sqrt_weight_mul_add_eq_zero i hvi hflat hag hne
        rw [hv', mul_zero, add_zero] at heq
        have hw := p.weight_vertex_pos (j := i + 1) (by omega)
        exact (mul_eq_zero.1 heq).resolve_left
          (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hw).ne')
    · exfalso
      have := add_two_le_of_no_peak (f := p.vertex) k s (fun t _ ht => p.vertex_step (by omega))
        (fun t _ ht => Nat.one_le_iff_ne_zero.2 (p.vertex_ne_zero (by omega)))
        (fun t ht ht' hh => hpeak ⟨t, ht, ht', hh.1, hh.2⟩)
      omega

/-- A vector killed by the generators inside a window vanishes at the walks whose ends `a`,
`d` of the window have `2 r < a + d + k + 2`: moving valleys up leads to a valley under
`r - 1`. -/
theorem eq_zero_of_two_mul_lt (v : Path r N ℓ → ℂ) {s k : ℕ} (hsk : s + k ≤ N)
    (hv : ∀ i : Fin (N - 1), s ≤ (i : ℕ) → (i : ℕ) + 2 ≤ s + k →
      (tl r N ℓ i).map Complex.ofReal *ᵥ v = 0) :
    ∀ (n : ℕ) (p : Path r N ℓ), ∑ j ∈ Finset.Ioo s (s + k), (r - p.vertex j) = n →
      2 * r < p.vertex s + p.vertex (s + k) + k + 2 → v p = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hn h
    by_cases hvalley : ∃ j, s < j ∧ j < s + k ∧
        p.vertex j + 1 = p.vertex (j - 1) ∧ p.vertex j + 1 = p.vertex (j + 1)
    · obtain ⟨j, hj, hj', hl, hr⟩ := hvalley
      obtain ⟨i, rfl, his, hik⟩ := exists_fin_of_mem_window hsk hj hj'
      have hiN := i.isLt
      rw [Nat.add_sub_cancel] at hl
      replace hr : p.vertex (i + 1) + 1 = p.vertex (i + 2) := hr
      have hflat : p.vertex i = p.vertex (i + 2) := by omega
      have hvi := hv i his hik
      by_cases hz : p.vertex i + 1 = r
      · exact eq_zero_of_vertex_add_one_eq i hvi hflat hz
      · have hlt := p.vertex_lt (j := i) (by omega)
        obtain ⟨p', hag, hx⟩ := p.exists_update (j := i + 1) (x := p.vertex i + 1) (by omega)
          (by omega) (by simpa [Nat.add_assoc] using hflat) (by omega) (by omega)
          (Or.inr (by rw [Nat.add_sub_cancel]))
        have hne : p'.vertex (i + 1) ≠ p.vertex (i + 1) := by omega
        have hsum : ∑ t ∈ Finset.Ioo s (s + k), (r - p'.vertex t) < n := by
          rw [← hn]
          apply Finset.sum_lt_sum
          · intro t _
            by_cases htj : t = i + 1
            · rw [htj]
              omega
            · rw [Path.vertex_eq_of_agree hag htj]
          · exact ⟨i + 1, Finset.mem_Ioo.2 ⟨hj, hj'⟩, by omega⟩
        have hs' : p'.vertex s = p.vertex s := Path.vertex_eq_of_agree hag (by omega)
        have he' : p'.vertex (s + k) = p.vertex (s + k) := Path.vertex_eq_of_agree hag (by omega)
        have hv' : v p' = 0 := ih _ hsum p' rfl (by rw [hs', he']; exact h)
        have heq := sqrt_weight_mul_add_eq_zero i hvi hflat hag hne
        rw [hv', mul_zero, add_zero] at heq
        have hw := p.weight_vertex_pos (j := i + 1) (by omega)
        exact (mul_eq_zero.1 heq).resolve_left
          (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hw).ne')
    · exfalso
      have hlt : ∀ t, t ≤ N → p.vertex t < r := fun t ht => p.vertex_lt (by omega)
      have := add_two_le_of_no_peak (f := fun t => r - p.vertex t) k s
        (fun t _ ht => by
          have := p.vertex_step (k := t) (by omega)
          have := hlt t (by omega)
          have := hlt (t + 1) (by omega)
          omega)
        (fun t _ ht => by
          have := hlt t (by omega)
          omega)
        (fun t ht ht' hh => hvalley ⟨t, ht, ht', by
          have := hlt t (by omega)
          have := hlt (t - 1) (by omega)
          have := hlt (t + 1) (by omega)
          omega⟩)
      have := hlt s (by omega)
      have := hlt (s + k) (by omega)
      omega

/-- (Z) A vector killed by the generators inside a window vanishes at the walks whose window
is not admissible. -/
theorem eq_zero_of_not_admissible (v : Path r N ℓ → ℂ) {s k : ℕ} (hsk : s + k ≤ N)
    (hv : ∀ i : Fin (N - 1), s ≤ (i : ℕ) → (i : ℕ) + 2 ≤ s + k →
      (tl r N ℓ i).map Complex.ofReal *ᵥ v = 0)
    (p : Path r N ℓ)
    (h : p.vertex s + p.vertex (s + k) < k + 2 ∨ 2 * r < p.vertex s + p.vertex (s + k) + k + 2) :
    v p = 0 := by
  rcases h with h | h
  · exact eq_zero_of_add_lt v hsk hv _ p rfl h
  · exact eq_zero_of_two_mul_lt v hsk hv _ p rfl h

/-! ### Admissible windows -/

/-- For two walks that differ at one time inside a window, a vector killed by the generator at
that time is proportional to `eta`. -/
theorem mul_eta_eq_mul_eta_of_agree (i : Fin (N - 1)) {v : Path r N ℓ → ℂ}
    (hv : (tl r N ℓ i).map Complex.ofReal *ᵥ v = 0) {s k : ℕ} (his : s ≤ (i : ℕ))
    (hik : (i : ℕ) + 2 ≤ s + k) {p p' : Path r N ℓ} (h : p.vertex i = p.vertex (i + 2))
    (hag : ∀ j : Fin (N + 1), (j : ℕ) ≠ i + 1 → p'.1 j = p.1 j)
    (hne : p'.vertex (i + 1) ≠ p.vertex (i + 1)) :
    v p * eta r s k p' = v p' * eta r s k p := by
  have hiN := i.isLt
  have hmem : (i : ℕ) + 1 ∈ Finset.Ioo s (s + k) := Finset.mem_Ioo.2 ⟨by omega, by omega⟩
  have heq := sqrt_weight_mul_add_eq_zero i hv h hag hne
  have hb0 := p.vertex_ne_zero (j := i + 1) (by omega)
  have hbr := p.vertex_lt (j := i + 1) (by omega)
  have hb0' := p'.vertex_ne_zero (j := i + 1) (by omega)
  have hbr' := p'.vertex_lt (j := i + 1) (by omega)
  have e0 : p'.vertex i = p.vertex i := Path.vertex_eq_of_agree hag (by omega)
  have s1 := p.vertex_step (k := i) (by omega)
  have s2 := p'.vertex_step (k := i) (by omega)
  have hrest : ∏ j ∈ (Finset.Ioo s (s + k)).erase (i + 1), etaFactor r (p'.vertex j) =
      ∏ j ∈ (Finset.Ioo s (s + k)).erase (i + 1), etaFactor r (p.vertex j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Path.vertex_eq_of_agree hag (Finset.ne_of_mem_erase hj)]
  have hsign : (-1 : ℝ) ^ (p'.vertex (i + 1) / 2) = -(-1) ^ (p.vertex (i + 1) / 2) := by
    rcases (by omega : p'.vertex (i + 1) = p.vertex (i + 1) + 2 ∨
        p.vertex (i + 1) = p'.vertex (i + 1) + 2) with e | e
    · rw [e, neg_one_pow_add_two_div_two]
    · rw [e, neg_one_pow_add_two_div_two, neg_neg]
  have e1 := sqrt_weight_mul_etaFactor hb0 hbr
  have e2 := sqrt_weight_mul_etaFactor hb0' hbr'
  rw [hsign] at e2
  have hS : (Real.sqrt (weight r (p.vertex (i + 1))) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (weight_pos hb0 hbr)).ne'
  have hS' : (Real.sqrt (weight r (p'.vertex (i + 1))) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (weight_pos hb0' hbr')).ne'
  have e1c := congrArg (Complex.ofReal) e1
  have e2c := congrArg (Complex.ofReal) e2
  push_cast at e1c e2c
  unfold eta
  rw [← Finset.mul_prod_erase _ (fun j => etaFactor r (p.vertex j)) hmem,
    ← Finset.mul_prod_erase _ (fun j => etaFactor r (p'.vertex j)) hmem, hrest]
  push_cast
  apply mul_left_cancel₀ (mul_ne_zero hS hS')
  linear_combination
    (-(-1 : ℂ) ^ (p.vertex (i + 1) / 2) *
      ∏ j ∈ (Finset.Ioo s (s + k)).erase (i + 1), (etaFactor r (p.vertex j) : ℂ)) * heq +
    (v p * (Real.sqrt (weight r (p.vertex (i + 1))) : ℂ) *
      ∏ j ∈ (Finset.Ioo s (s + k)).erase (i + 1), (etaFactor r (p.vertex j) : ℂ)) * e2c -
    (v p' * (Real.sqrt (weight r (p'.vertex (i + 1))) : ℂ) *
      ∏ j ∈ (Finset.Ioo s (s + k)).erase (i + 1), (etaFactor r (p.vertex j) : ℂ)) * e1c

/-- Proportionality to `eta` on the walks that agree outside a window with `k + 2 ≤ a + d`, by
induction on the sum of the vertices of the two walks inside the window. -/
theorem mul_eta_eq_mul_eta_of_sum_eq (v : Path r N ℓ → ℂ) {s k : ℕ} (hsk : s + k ≤ N)
    (hv : ∀ i : Fin (N - 1), s ≤ (i : ℕ) → (i : ℕ) + 2 ≤ s + k →
      (tl r N ℓ i).map Complex.ofReal *ᵥ v = 0) :
    ∀ (n : ℕ) (p q : Path r N ℓ),
      ∑ j ∈ Finset.Ioo s (s + k), p.vertex j + ∑ j ∈ Finset.Ioo s (s + k), q.vertex j = n →
      (∀ j : Fin (N + 1), ((j : ℕ) ≤ s ∨ s + k ≤ (j : ℕ)) → p.1 j = q.1 j) →
      k + 2 ≤ p.vertex s + p.vertex (s + k) →
      v p * eta r s k q = v q * eta r s k p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    -- a peak of the first walk can be moved down
    have key : ∀ p q : Path r N ℓ,
        ∑ j ∈ Finset.Ioo s (s + k), p.vertex j + ∑ j ∈ Finset.Ioo s (s + k), q.vertex j = n →
        (∀ j : Fin (N + 1), ((j : ℕ) ≤ s ∨ s + k ≤ (j : ℕ)) → p.1 j = q.1 j) →
        k + 2 ≤ p.vertex s + p.vertex (s + k) →
        (∃ j, s < j ∧ j < s + k ∧
          p.vertex (j - 1) + 1 = p.vertex j ∧ p.vertex (j + 1) + 1 = p.vertex j) →
        v p * eta r s k q = v q * eta r s k p := by
      rintro p q hn hpq h1 ⟨j, hj, hj', hl, hr⟩
      have hz := p.two_le_of_window hsk hj hj' (by omega) h1
      obtain ⟨i, rfl, his, hik⟩ := exists_fin_of_mem_window hsk hj hj'
      have hiN := i.isLt
      rw [Nat.add_sub_cancel] at hl hz
      replace hr : p.vertex (i + 2) + 1 = p.vertex (i + 1) := hr
      have hflat : p.vertex i = p.vertex (i + 2) := by omega
      have hlt := p.vertex_lt (j := i) (by omega)
      obtain ⟨p', hag, hx⟩ := p.exists_update (j := i + 1) (x := p.vertex i - 1) (by omega)
        (by omega) (by simpa [Nat.add_assoc] using hflat) (by omega) (by omega)
        (Or.inl (by rw [Nat.add_sub_cancel]; omega))
      have hne : p'.vertex (i + 1) ≠ p.vertex (i + 1) := by omega
      have hsum : ∑ t ∈ Finset.Ioo s (s + k), p'.vertex t <
          ∑ t ∈ Finset.Ioo s (s + k), p.vertex t := by
        apply Finset.sum_lt_sum
        · intro t _
          by_cases htj : t = i + 1
          · rw [htj]
            omega
          · exact (Path.vertex_eq_of_agree hag htj).le
        · exact ⟨i + 1, Finset.mem_Ioo.2 ⟨hj, hj'⟩, by omega⟩
      have hs' : p'.vertex s = p.vertex s := Path.vertex_eq_of_agree hag (by omega)
      have he' : p'.vertex (s + k) = p.vertex (s + k) := Path.vertex_eq_of_agree hag (by omega)
      have hflip := mul_eta_eq_mul_eta_of_agree i (hv i his hik) his hik hflat hag hne
      have hIH : v p' * eta r s k q = v q * eta r s k p' :=
        ih _ (by omega) p' q rfl
          (fun t ht => (hag t (by omega)).trans (hpq t ht)) (by rw [hs', he']; exact h1)
      have hne0 : (eta r s k p' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (eta_ne_zero hsk p')
      apply mul_right_cancel₀ hne0
      linear_combination (eta r s k q : ℂ) * hflip + (eta r s k p : ℂ) * hIH
    intro p q hn hpq h1
    have es : p.vertex s = q.vertex s := by
      rw [p.vertex_eq (by omega : s < N + 1), q.vertex_eq (by omega : s < N + 1),
        hpq ⟨s, by omega⟩ (Or.inl le_rfl)]
    have ee : p.vertex (s + k) = q.vertex (s + k) := by
      rw [p.vertex_eq (by omega : s + k < N + 1), q.vertex_eq (by omega : s + k < N + 1),
        hpq ⟨s + k, by omega⟩ (Or.inr le_rfl)]
    by_cases hp : ∃ j, s < j ∧ j < s + k ∧
        p.vertex (j - 1) + 1 = p.vertex j ∧ p.vertex (j + 1) + 1 = p.vertex j
    · exact key p q hn hpq h1 hp
    · by_cases hq : ∃ j, s < j ∧ j < s + k ∧
          q.vertex (j - 1) + 1 = q.vertex j ∧ q.vertex (j + 1) + 1 = q.vertex j
      · exact (key q p (by rw [add_comm]; exact hn) (fun j hj => (hpq j hj).symm)
          (by rw [← es, ← ee]; exact h1) hq).symm
      · -- two walks without peaks in the window and with the same ends are equal
        have hpq' : p = q := by
          apply Path.ext_vertex
          intro j hjN
          by_cases hjw : j ≤ s ∨ s + k ≤ j
          · rw [p.vertex_eq hjN, q.vertex_eq hjN, hpq ⟨j, hjN⟩ hjw]
          · exact walk_eq_of_no_peak (f := p.vertex) (g := q.vertex) k s
              (fun t _ ht => p.vertex_step (by omega)) (fun t _ ht => q.vertex_step (by omega))
              (fun t ht ht' hh => hp ⟨t, ht, ht', hh.1, hh.2⟩)
              (fun t ht ht' hh => hq ⟨t, ht, ht', hh.1, hh.2⟩) es ee j (by omega) (by omega)
        rw [hpq']

/-- (P) A vector killed by the generators inside a window is proportional to `eta` on the walks
that agree outside the window, when the ends `a`, `d` of the window satisfy `k + 2 ≤ a + d`.
The other half `a + d + k + 2 ≤ 2 r` of admissibility is not needed: where it fails, both sides
vanish by `eq_zero_of_not_admissible`. -/
theorem mul_eta_eq_mul_eta (v : Path r N ℓ → ℂ) {s k : ℕ} (hsk : s + k ≤ N)
    (hv : ∀ i : Fin (N - 1), s ≤ (i : ℕ) → (i : ℕ) + 2 ≤ s + k →
      (tl r N ℓ i).map Complex.ofReal *ᵥ v = 0)
    (p q : Path r N ℓ)
    (hpq : ∀ j : Fin (N + 1), ((j : ℕ) ≤ s ∨ s + k ≤ (j : ℕ)) → p.1 j = q.1 j)
    (h1 : k + 2 ≤ p.vertex s + p.vertex (s + k)) :
    v p * eta r s k q = v q * eta r s k p :=
  mul_eta_eq_mul_eta_of_sum_eq v hsk hv _ p q rfl hpq h1

end JonesRep
