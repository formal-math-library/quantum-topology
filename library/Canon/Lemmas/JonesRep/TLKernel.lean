import Canon.Lemmas.JonesRep.JointTen

/-!
# The joint kernel of the Temperley–Lieb generators of the path model

A vector of a sector of the path model that is killed by all the Temperley–Lieb generators
vanishes at every walk that steps down somewhere (`apply_eq_zero_of_forall_tl_mulVec_eq_zero`).
The only walk of `n` steps from `1` that never steps down ends at `n + 1`
(`Path.vertex_eq_add_one`), so the joint kernel is zero on the sectors `ℓ ≠ n + 1`
(`eq_zero_of_forall_tl_mulVec_eq_zero`), and on the sector `n + 1`, which has at most one walk,
the generators are zero (`tl_last_eq_zero`).
-/

namespace JonesRep

open Matrix

variable {r n ℓ : ℕ}

/-! ### Walks that go up at every step -/

/-- After `s` steps a walk is at most at the vertex `s + 1`. -/
theorem Path.vertex_le (p : Path r n ℓ) : ∀ s, s ≤ n → p.vertex s ≤ s + 1
  | 0, _ => by rw [p.vertex_zero]
  | s + 1, h => by
    have ih := Path.vertex_le p s (by omega)
    rcases p.vertex_step (by omega : s < n) with h1 | h1 <;> omega

/-- With `d` steps to go, a walk is at least at the vertex `ℓ - d`. -/
theorem Path.le_vertex_add (p : Path r n ℓ) : ∀ d s, s + d = n → ℓ ≤ p.vertex s + d
  | 0, s, h => by
    obtain rfl : s = n := by omega
    rw [p.vertex_last, Nat.add_zero]
  | d + 1, s, h => by
    have ih := Path.le_vertex_add p d (s + 1) (by omega)
    rcases p.vertex_step (by omega : s < n) with h1 | h1 <;> omega

/-- A walk of `n` steps from `1` to `n + 1` goes up at every step. -/
theorem Path.vertex_eq_add_one (p : Path r n (n + 1)) {s : ℕ} (h : s ≤ n) :
    p.vertex s = s + 1 := by
  have h1 := p.vertex_le s h
  have h2 := p.le_vertex_add (n - s) s (by omega)
  omega

/-- There is at most one walk of `n` steps from `1` to `n + 1`. -/
instance Path.instSubsingleton : Subsingleton (Path r n (n + 1)) :=
  ⟨fun p q => Path.ext_vertex fun j hj => by
    rw [p.vertex_eq_add_one (by omega), q.vertex_eq_add_one (by omega)]⟩

/-- On the sector `n + 1` the Temperley–Lieb generators are zero: its walk has no two steps
that return to the same vertex. -/
theorem tl_last_eq_zero (i : Fin (n - 1)) : tl r n (n + 1) i = 0 := by
  ext p q
  unfold tl
  rw [if_neg]
  · rfl
  · rintro ⟨-, h⟩
    rw [q.vertex_eq_add_one (by omega), q.vertex_eq_add_one (by omega)] at h
    omega

/-! ### The joint kernel -/

/-- The diagonal entry of a Temperley–Lieb generator at a walk that returns to the same vertex
over the two steps of the generator is not zero. -/
theorem tl_apply_self_ne_zero (i : Fin (n - 1)) (p : Path r n ℓ)
    (h : p.vertex i = p.vertex (i + 2)) : tl r n ℓ i p p ≠ 0 := by
  unfold tl
  rw [if_pos ⟨fun _ _ => rfl, h⟩]
  have h1 : 0 < weight r (p.vertex (i + 1)) :=
    weight_pos (p.vertex_ne_zero (by omega)) (p.vertex_lt (by omega))
  have h2 : 0 < weight r (p.vertex i) :=
    weight_pos (p.vertex_ne_zero (by omega)) (p.vertex_lt (by omega))
  rw [Real.sqrt_mul_self h1.le]
  exact div_ne_zero h1.ne' h2.ne'

/-- A vector killed by all the Temperley–Lieb generators vanishes at every walk that goes up
for `j` steps and then steps down. -/
theorem apply_eq_zero_of_forall_tl_mulVec_eq_zero_aux (v : Path r n ℓ → ℂ)
    (hv : ∀ i : Fin (n - 1), ((tl r n ℓ i).map Complex.ofReal).mulVec v = 0) :
    ∀ (j : ℕ) (p : Path r n ℓ), j + 1 ≤ n → (∀ s, s ≤ j → p.vertex s = s + 1) →
      p.vertex (j + 1) = j → v p = 0
  | 0, p, hj, _, hd => absurd hd (p.vertex_ne_zero (by omega))
  | j + 1, p, hj, hup, hd => by
    have ih := apply_eq_zero_of_forall_tl_mulVec_eq_zero_aux v hv j
    have hrow := congrFun (hv ⟨j, by omega⟩) p
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, Finset.sum_eq_single p] at hrow
    · rw [Matrix.map_apply, mul_eq_zero] at hrow
      rcases hrow with h0 | h0
      · exfalso
        refine tl_apply_self_ne_zero ⟨j, by omega⟩ p ?_ (Complex.ofReal_eq_zero.mp h0)
        change p.vertex j = p.vertex (j + 2)
        rw [hup j (by omega), hd]
      · exact h0
    · intro q _ hqp
      rw [Matrix.map_apply]
      by_cases hq : (∀ t : Fin (n + 1), (t : ℕ) ≠ j + 1 → p.1 t = q.1 t) ∧
          q.vertex j = q.vertex (j + 2)
      · -- `q` agrees with `p` away from the position `j + 1`, where it is one step lower
        have hagree : ∀ s, s ≤ n → s ≠ j + 1 → q.vertex s = p.vertex s := by
          intro s hs hne
          rw [q.vertex_eq (Nat.lt_succ_of_le hs), p.vertex_eq (Nat.lt_succ_of_le hs),
            hq.1 ⟨s, Nat.lt_succ_of_le hs⟩ hne]
        have hqj : q.vertex j = j + 1 := by rw [hagree j (by omega) (by omega), hup j (by omega)]
        have hq1 : q.vertex (j + 1) = j := by
          rcases q.vertex_step (by omega : j < n) with h1 | h1
          · exfalso
            apply hqp
            apply Path.ext_vertex
            intro s hs
            by_cases hsj : s = j + 1
            · subst hsj
              rw [hup (j + 1) le_rfl]
              omega
            · exact hagree s (by omega) hsj
          · omega
        rw [ih q (by omega) (fun s hs => by
          rw [hagree s (by omega) (by omega), hup s (by omega)]) hq1, mul_zero]
      · have h0 : tl r n ℓ ⟨j, by omega⟩ p q = 0 := by
          unfold tl
          rw [if_neg hq]
        rw [h0, Complex.ofReal_zero, zero_mul]
    · intro hp
      exact absurd (Finset.mem_univ p) hp

/-- A vector killed by all the Temperley–Lieb generators vanishes at every walk that does not
go up at every step. -/
theorem apply_eq_zero_of_forall_tl_mulVec_eq_zero (v : Path r n ℓ → ℂ)
    (hv : ∀ i : Fin (n - 1), ((tl r n ℓ i).map Complex.ofReal).mulVec v = 0) (p : Path r n ℓ)
    (hp : ∃ s, s ≤ n ∧ p.vertex s ≠ s + 1) : v p = 0 := by
  classical
  have hfind := Nat.find_spec hp
  have hmin := fun t (ht : t < Nat.find hp) => Nat.find_min hp ht
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hp = j + 1 := by
    rcases Nat.exists_eq_succ_of_ne_zero (n := Nat.find hp) (fun h0 => by
      rw [h0] at hfind
      exact hfind.2 p.vertex_zero) with ⟨j, hj⟩
    exact ⟨j, hj⟩
  rw [hj] at hfind hmin
  have hup : ∀ s, s ≤ j → p.vertex s = s + 1 := by
    intro s hs
    by_contra hne
    exact hmin s (by omega) ⟨by omega, hne⟩
  refine apply_eq_zero_of_forall_tl_mulVec_eq_zero_aux v hv j p hfind.1 hup ?_
  rcases p.vertex_step (by omega : j < n) with h1 | h1
  · exact absurd (by rw [← h1, hup j le_rfl]) hfind.2
  · rw [hup j le_rfl] at h1
    omega

/-- On a sector `ℓ ≠ n + 1` of the path model only the zero vector is killed by all the
Temperley–Lieb generators. -/
theorem eq_zero_of_forall_tl_mulVec_eq_zero (hℓ : ℓ ≠ n + 1) (v : Path r n ℓ → ℂ)
    (hv : ∀ i : Fin (n - 1), ((tl r n ℓ i).map Complex.ofReal).mulVec v = 0) : v = 0 := by
  funext p
  refine apply_eq_zero_of_forall_tl_mulVec_eq_zero v hv p ⟨n, le_rfl, ?_⟩
  rw [p.vertex_last]
  exact hℓ

end JonesRep
