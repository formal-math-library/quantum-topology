import Canon.Jacobi.Glue
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Gluing legs of a graph: the half turn, validity, and renaming of half-edges

This file has three parts.

* Two involutions and the half turn along their orbits. Let `σ` and `γ` be involutions of a
  finite set `H`, where `σ` has no fixed point. The subgroup that they generate is dihedral, with
  rotation `σ * γ`. Think of `σ` as the edges of a graph (each point is joined to `σ x`) and of
  `γ` as a rule that glues some of the points in pairs: following alternately an edge and a
  gluing, one leaves a fixed point `x` of `γ` along a path that ends at exactly one other fixed
  point of `γ`. That end point is reached after half a period of the rotation: it is
  `(σ * γ) ^ (p / 2)` applied to `x`, where `p` is the period of `x`. This half turn is an
  involution without fixed points on the fixed points of `γ`, and it is the only other fixed
  point of `γ` in the orbit.
* Gluing legs along an involution always gives a graph. `Jacobi.Diagram.glueEnd` follows a chain
  of glued edges step by step; it agrees with the half turn of the rotation `pair ∘ legMap m`,
  so that, for an involution `m` of the legs of a finite graph, the far ends of the chains pair
  up the half-edges that are not glued legs (`Jacobi.Diagram.glueValid_of_involutive`).
* Gluing legs is compatible with renaming half-edges. A bijection `e` between the half-edges of
  two graphs that commutes with the matchings of their legs carries the chains of glued edges of
  the first graph to those of the second. Hence the glued graphs correspond under the induced
  bijection `Jacobi.Diagram.glueEquiv` of their half-edges (`Jacobi.Diagram.glue_map`). Two
  cases are made explicit: the exchange of two half-edges at trivalent vertices, and a renaming
  of the vertices and of the legs.
-/

/-! ### Two involutions and the half turn -/

namespace Jacobi

namespace HalfTurn

open Function

variable {H : Type*} {σ γ : Equiv.Perm H}

/-- An involution, written pointwise, squares to the identity permutation. -/
theorem mul_self_eq_one {τ : Equiv.Perm H} (h : ∀ x, τ (τ x) = x) : τ * τ = 1 :=
  Equiv.ext h

/-- Conjugating the rotation `σ * γ` by the involution `γ` inverts it. -/
theorem conj_rotation (hσ : ∀ x, σ (σ x) = x) (hγ : ∀ x, γ (γ x) = x) :
    γ * (σ * γ) * γ⁻¹ = (σ * γ)⁻¹ := by
  have h1 : σ⁻¹ = σ := inv_eq_of_mul_eq_one_left (mul_self_eq_one hσ)
  have h2 : γ⁻¹ = γ := inv_eq_of_mul_eq_one_left (mul_self_eq_one hγ)
  rw [mul_inv_rev, h1, h2, mul_assoc, mul_assoc, mul_self_eq_one hγ, mul_one]

/-- Conjugating a power of the rotation `σ * γ` by `γ` gives the inverse power. -/
theorem conj_rotation_zpow (hσ : ∀ x, σ (σ x) = x) (hγ : ∀ x, γ (γ x) = x) (i : ℤ) :
    γ * (σ * γ) ^ i * γ⁻¹ = (σ * γ) ^ (-i) := by
  rw [← conj_zpow, conj_rotation hσ hγ, inv_zpow']

/-- At a fixed point `x` of `γ`, applying `γ` after a power of the rotation gives the inverse
power: the orbit of `x` is symmetric about `x`. -/
theorem gamma_zpow_apply (hσ : ∀ x, σ (σ x) = x) (hγ : ∀ x, γ (γ x) = x) {x : H}
    (hx : γ x = x) (i : ℤ) : γ (((σ * γ) ^ i) x) = ((σ * γ) ^ (-i)) x := by
  have h2 : γ⁻¹ = γ := inv_eq_of_mul_eq_one_left (mul_self_eq_one hγ)
  have := congrArg (fun τ : Equiv.Perm H => τ x) (conj_rotation_zpow hσ hγ i)
  simpa [Equiv.Perm.mul_apply, h2, hx] using this

variable [Finite H]

/-- Every point is periodic under a permutation of a finite set. -/
theorem mem_periodicPts (π : Equiv.Perm H) (x : H) : x ∈ periodicPts π :=
  π.injective.mem_periodicPts x

/-- The period of a point under a permutation of a finite set is positive. -/
theorem minimalPeriod_pos (π : Equiv.Perm H) (x : H) : 0 < minimalPeriod π x :=
  minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts π x)

omit [Finite H] in
/-- A power of a permutation fixes `x` exactly when the period of `x` divides the exponent. -/
theorem zpow_apply_eq_self_iff (π : Equiv.Perm H) (x : H) (i : ℤ) :
    (π ^ i) x = x ↔ (minimalPeriod π x : ℤ) ∣ i := by
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, Int.natCast_dvd_natCast, ← isPeriodicPt_iff_minimalPeriod_dvd,
      IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow]
  · rw [zpow_neg, zpow_natCast, dvd_neg, Int.natCast_dvd_natCast,
      ← isPeriodicPt_iff_minimalPeriod_dvd, IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow,
      Equiv.Perm.inv_eq_iff_eq, eq_comm]

omit [Finite H] in
/-- The period under the rotation `σ * γ` of a fixed point of `γ` is even, as soon as `σ` has no
fixed point. -/
theorem even_minimalPeriod (hσ : ∀ x, σ (σ x) = x) (hγ : ∀ x, γ (γ x) = x)
    (hne : ∀ x, σ x ≠ x) {x : H} (hx : γ x = x) : Even (minimalPeriod (σ * γ) x) := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨m, hm⟩ := hodd
  -- the point `z = γ (π ^ m x)` is fixed by `σ`
  apply hne (γ (((σ * γ) ^ (m : ℤ)) x))
  have h1 : γ (((σ * γ) ^ (m : ℤ)) x) = ((σ * γ) ^ ((m : ℤ) + 1)) x := by
    rw [gamma_zpow_apply hσ hγ hx]
    have h2 : ((σ * γ) ^ (-(m : ℤ) - ((m : ℤ) + 1))) x = x := by
      rw [zpow_apply_eq_self_iff, hm]
      exact ⟨-1, by push_cast; ring⟩
    have h3 : ((σ * γ) ^ (-(m : ℤ))) x
        = ((σ * γ) ^ ((m : ℤ) + 1)) (((σ * γ) ^ (-(m : ℤ) - ((m : ℤ) + 1))) x) := by
      rw [← Equiv.Perm.mul_apply, ← zpow_add]; congr 2; ring
    rw [h3, h2]
  have h4 : ((σ * γ) ^ ((m : ℤ) + 1)) x = σ (γ (((σ * γ) ^ (m : ℤ)) x)) := by
    rw [add_comm, zpow_add, zpow_one]; rfl
  rw [← h4, ← h1]

omit [Finite H] in
/-- The half turn of a fixed point `x` of `γ`, that is the rotation `σ * γ` applied half a period
times, is again a fixed point of `γ`. -/
theorem halfTurn_fixed (hσ : ∀ x, σ (σ x) = x) (hγ : ∀ x, γ (γ x) = x)
    (hne : ∀ x, σ x ≠ x) {x : H} (hx : γ x = x) :
    γ (((σ * γ) ^ (minimalPeriod (σ * γ) x / 2)) x)
      = ((σ * γ) ^ (minimalPeriod (σ * γ) x / 2)) x := by
  obtain ⟨m, hm⟩ := even_minimalPeriod hσ hγ hne hx
  have hm2 : minimalPeriod (σ * γ) x / 2 = m := by omega
  rw [hm2]
  have h1 := gamma_zpow_apply hσ hγ hx (m : ℤ)
  rw [zpow_natCast] at h1
  rw [h1]
  have h2 : ((σ * γ) ^ (-(m : ℤ) - (m : ℤ))) x = x := by
    rw [zpow_apply_eq_self_iff, hm]
    exact ⟨-1, by push_cast; ring⟩
  have h3 : ((σ * γ) ^ (-(m : ℤ))) x
      = ((σ * γ) ^ (m : ℤ)) (((σ * γ) ^ (-(m : ℤ) - (m : ℤ))) x) := by
    rw [← Equiv.Perm.mul_apply, ← zpow_add]; congr 2; ring
  rw [h3, h2, zpow_natCast]

/-- The half turn of a fixed point of `γ` is a different point. -/
theorem halfTurn_ne (hσ : ∀ x, σ (σ x) = x) (hγ : ∀ x, γ (γ x) = x)
    (hne : ∀ x, σ x ≠ x) {x : H} (hx : γ x = x) :
    ((σ * γ) ^ (minimalPeriod (σ * γ) x / 2)) x ≠ x := by
  obtain ⟨m, hm⟩ := even_minimalPeriod hσ hγ hne hx
  have hpos := minimalPeriod_pos (σ * γ) x
  have hm2 : minimalPeriod (σ * γ) x / 2 = m := by omega
  rw [hm2, ← Equiv.Perm.iterate_eq_pow]
  exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega) (by omega)

/-- The period of the half turn of `x` is the period of `x`. -/
theorem minimalPeriod_halfTurn (x : H) :
    minimalPeriod (σ * γ) (((σ * γ) ^ (minimalPeriod (σ * γ) x / 2)) x)
      = minimalPeriod (σ * γ) x := by
  rw [← Equiv.Perm.iterate_eq_pow]
  exact minimalPeriod_apply_iterate (mem_periodicPts _ x) _

/-- The half turn is an involution on the fixed points of `γ`. -/
theorem halfTurn_halfTurn (hσ : ∀ x, σ (σ x) = x) (hγ : ∀ x, γ (γ x) = x)
    (hne : ∀ x, σ x ≠ x) {x : H} (hx : γ x = x) :
    ((σ * γ) ^ (minimalPeriod (σ * γ) (((σ * γ) ^ (minimalPeriod (σ * γ) x / 2)) x) / 2))
      (((σ * γ) ^ (minimalPeriod (σ * γ) x / 2)) x) = x := by
  rw [minimalPeriod_halfTurn]
  obtain ⟨m, hm⟩ := even_minimalPeriod hσ hγ hne hx
  have hm2 : minimalPeriod (σ * γ) x / 2 = m := by omega
  rw [hm2, ← Equiv.Perm.mul_apply, ← pow_add, ← hm, ← Equiv.Perm.iterate_eq_pow]
  exact isPeriodicPt_minimalPeriod _ _

/-- The half turn of `x` is the only fixed point of `γ` other than `x` in the orbit of `x` under
the rotation. -/
theorem eq_or_eq_halfTurn (hσ : ∀ x, σ (σ x) = x) (hγ : ∀ x, γ (γ x) = x)
    (hne : ∀ x, σ x ≠ x) {x y : H} (hx : γ x = x) (hy : γ y = y)
    (hxy : (σ * γ).SameCycle x y) :
    y = x ∨ y = ((σ * γ) ^ (minimalPeriod (σ * γ) x / 2)) x := by
  obtain ⟨i, rfl⟩ := hxy
  obtain ⟨m, hm⟩ := even_minimalPeriod hσ hγ hne hx
  have hpos := minimalPeriod_pos (σ * γ) x
  have hm2 : minimalPeriod (σ * γ) x / 2 = m := by omega
  rw [hm2]
  -- symmetry of the orbit gives `π ^ (2 i) x = x`
  have h1 := gamma_zpow_apply hσ hγ hx i
  rw [hy] at h1
  have h2 : ((σ * γ) ^ (i + i)) x = x := by
    rw [zpow_add, Equiv.Perm.mul_apply, h1, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel,
      zpow_zero, Equiv.Perm.one_apply]
  rw [zpow_apply_eq_self_iff, hm] at h2
  obtain ⟨c, hc⟩ := h2
  have hi : i = (m : ℤ) * c := by
    have h5 : i + i = (m : ℤ) * c + (m : ℤ) * c := by rw [hc]; push_cast; ring
    linarith
  rcases Int.even_or_odd' c with ⟨d, rfl | rfl⟩
  · left
    rw [hi, zpow_apply_eq_self_iff, hm]
    exact ⟨d, by push_cast; ring⟩
  · right
    have h3 : ((σ * γ) ^ ((m : ℤ) * (2 * d + 1) - (m : ℤ))) x = x := by
      rw [zpow_apply_eq_self_iff, hm]
      exact ⟨d, by push_cast; ring⟩
    have h4 : ((σ * γ) ^ ((m : ℤ) * (2 * d + 1))) x
        = ((σ * γ) ^ (m : ℤ)) (((σ * γ) ^ ((m : ℤ) * (2 * d + 1) - (m : ℤ))) x) := by
      rw [← Equiv.Perm.mul_apply, ← zpow_add]; congr 2; ring
    rw [hi, h4, h3, zpow_natCast]

end HalfTurn

end Jacobi

/-! ### Gluing along an involution is valid -/

namespace Jacobi

namespace Diagram

open Function

variable {V L : Type*}

/-- Moving the legs twice by an involution moves nothing. -/
theorem legMap_legMap {m : L → L} (hm : ∀ l, m (m l) = l) (x : HalfEdge V L) :
    legMap m (legMap m x) = x := by
  rcases x with a | l
  · rfl
  · exact congrArg Sum.inr (hm l)

/-- A half-edge at a trivalent vertex is not moved by a map of the legs. -/
theorem legMap_inl (m : L → L) (a : V × Fin 3) : legMap m (Sum.inl a : HalfEdge V L) = Sum.inl a :=
  rfl

/-- A leg is moved to its image. -/
theorem legMap_inr (m : L → L) (l : L) : legMap m (Sum.inr l : HalfEdge V L) = Sum.inr (m l) :=
  rfl

variable [DecidableEq V] [DecidableEq L]

/-- A chain ends at once at a half-edge that the matching does not move. -/
theorem chase_of_fixed (D : Diagram V L) (m : L → L) (n : ℕ) {y : HalfEdge V L}
    (hy : legMap m y = y) : D.chase m n y = y := by
  cases n with
  | zero => rfl
  | succ n => simp [chase, hy]

/-- From a glued leg, a chain crosses the matching and follows the next edge. -/
theorem chase_succ_of_ne (D : Diagram V L) (m : L → L) (n : ℕ) {y : HalfEdge V L}
    (hy : legMap m y ≠ y) : D.chase m (n + 1) y = D.chase m n (D.pair (legMap m y)) := by
  simp [chase, hy]

/-- If the `t`-th point of the chain from `y` is the first one that the matching does not move,
then following the chain for at least `t` steps ends there. -/
theorem chase_eq_iterate (D : Diagram V L) (m : L → L) :
    ∀ (t n : ℕ) (y : HalfEdge V L), t ≤ n →
      legMap m ((fun z => D.pair (legMap m z))^[t] y) = (fun z => D.pair (legMap m z))^[t] y →
      (∀ i < t, legMap m ((fun z => D.pair (legMap m z))^[i] y)
        ≠ (fun z => D.pair (legMap m z))^[i] y) →
      D.chase m n y = (fun z => D.pair (legMap m z))^[t] y := by
  intro t
  induction t with
  | zero =>
    intro n y _ hfix _
    exact D.chase_of_fixed m n hfix
  | succ t ih =>
    intro n y hn hfix hne
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have h0 : legMap m y ≠ y := hne 0 (Nat.succ_pos t)
    rw [D.chase_succ_of_ne m n h0, Function.iterate_succ_apply]
    apply ih n _ (by omega)
    · rw [← Function.iterate_succ_apply (fun z => D.pair (legMap m z))]
      exact hfix
    · intro i hi
      rw [← Function.iterate_succ_apply (fun z => D.pair (legMap m z))]
      exact hne (i + 1) (by omega)

variable [Fintype L] [Finite V]

/-- For an involution `m` of the legs, written as a permutation `γ` of the half-edges, the far end
of the chain from a half-edge `x` that is not a glued leg is the half turn of `x`: the rotation
`pair * γ` applied half a period times. -/
theorem glueEnd_eq_halfTurn (D : Diagram V L) {m : L → L} {γ : Equiv.Perm (HalfEdge V L)}
    (hγ : ∀ z, γ z = legMap m z) (hm : ∀ l, m (m l) = l) {x : HalfEdge V L}
    (hx : legMap m x = x) :
    D.glueEnd m x = ((D.pair * γ) ^ (minimalPeriod (D.pair * γ) x / 2)) x := by
  have hP : (fun z => D.pair (legMap m z)) = ⇑(D.pair * γ) := by
    funext z
    rw [Equiv.Perm.mul_apply, hγ]
  have hγγ : ∀ z, γ (γ z) = z := fun z => by rw [hγ, hγ, legMap_legMap hm]
  have hxγ : γ x = x := by rw [hγ, hx]
  obtain ⟨k, hk⟩ := HalfTurn.even_minimalPeriod D.pair_pair hγγ D.pair_ne hxγ
  have hpos := HalfTurn.minimalPeriod_pos (D.pair * γ) x
  have hk2 : minimalPeriod (D.pair * γ) x / 2 = k := by omega
  have hk1 : 1 ≤ k := by omega
  rw [hk2]
  -- the chain starts at the image of `x` under the rotation
  have hstart : D.pair x = (D.pair * γ) x := by
    rw [Equiv.Perm.mul_apply, hxγ]
  have hiter : ∀ i, (fun z => D.pair (legMap m z))^[i] ((D.pair * γ) x)
      = ((D.pair * γ) ^ (i + 1)) x := by
    intro i
    rw [hP, Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.mul_apply, ← pow_succ]
  -- its `(k - 1)`-st point is the half turn
  have hend : (fun z => D.pair (legMap m z))^[k - 1] ((D.pair * γ) x)
      = ((D.pair * γ) ^ k) x := by
    rw [hiter, Nat.sub_add_cancel hk1]
  have hfix := HalfTurn.halfTurn_fixed D.pair_pair hγγ D.pair_ne hxγ
  rw [hk2, hγ] at hfix
  -- the earlier points of the chain are glued legs
  have hne : ∀ i < k - 1, legMap m ((fun z => D.pair (legMap m z))^[i] ((D.pair * γ) x))
      ≠ (fun z => D.pair (legMap m z))^[i] ((D.pair * γ) x) := by
    intro i hi hfixi
    rw [hiter, ← hγ] at hfixi
    have hcyc : (D.pair * γ).SameCycle x (((D.pair * γ) ^ (i + 1)) x) :=
      ⟨(i + 1 : ℕ), by rw [zpow_natCast]⟩
    rcases HalfTurn.eq_or_eq_halfTurn D.pair_pair hγγ D.pair_ne hxγ hfixi hcyc with h | h
    · rw [← Equiv.Perm.iterate_eq_pow] at h
      exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod (Nat.succ_ne_zero i) (by omega) h
    · rw [hk2, ← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow] at h
      have := (iterate_eq_iterate_iff_of_lt_minimalPeriod (f := ⇑(D.pair * γ)) (x := x)
        (m := i + 1) (n := k) (by omega) (by omega)).mp h
      omega
  -- so there are at most as many of them as legs
  have hcard : k - 1 ≤ Fintype.card L := by
    have hleg : ∀ i : Fin (k - 1), ∃ l : L, ((D.pair * γ) ^ (i.1 + 1)) x = Sum.inr l := by
      intro i
      have := hne i.1 i.2
      rw [hiter] at this
      rcases hq : ((D.pair * γ) ^ (i.1 + 1)) x with a | l
      · rw [hq] at this
        exact absurd rfl this
      · exact ⟨l, rfl⟩
    choose f hf using hleg
    have hinj : Function.Injective f := by
      intro i j hij
      have h1 : ((D.pair * γ) ^ (i.1 + 1)) x = ((D.pair * γ) ^ (j.1 + 1)) x := by
        rw [hf i, hf j, hij]
      rw [← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow] at h1
      have := (iterate_eq_iterate_iff_of_lt_minimalPeriod (f := ⇑(D.pair * γ)) (x := x)
        (m := i.1 + 1) (n := j.1 + 1) (by omega) (by omega)).mp h1
      exact Fin.ext (by omega)
    simpa using Fintype.card_le_of_injective f hinj
  rw [glueEnd, hstart, D.chase_eq_iterate m (k - 1) _ _ hcard (by rw [hend]; exact hfix) hne,
    hend]

/-- For an involution `m` of the legs of a finite graph, the chains of glued edges pair up the
half-edges that are not glued legs, so that the glued graph exists. -/
theorem glueValid_of_involutive (D : Diagram V L) {m : L → L} (hm : ∀ l, m (m l) = l) :
    D.GlueValid m := by
  intro x hx
  have hγ : ∀ z, (Function.Involutive.toPerm (legMap m) (legMap_legMap (V := V) hm)) z
      = legMap m z := fun z => rfl
  have hγγ : ∀ z, (Function.Involutive.toPerm (legMap m) (legMap_legMap (V := V) hm))
      ((Function.Involutive.toPerm (legMap m) (legMap_legMap hm)) z) = z :=
    fun z => legMap_legMap hm z
  have h1 := HalfTurn.halfTurn_fixed D.pair_pair hγγ D.pair_ne hx
  have h2 := HalfTurn.halfTurn_halfTurn D.pair_pair hγγ D.pair_ne hx
  have h3 := HalfTurn.halfTurn_ne D.pair_pair hγγ D.pair_ne hx
  rw [← D.glueEnd_eq_halfTurn hγ hm hx] at h1 h2 h3
  rw [hγ] at h1
  refine ⟨h1, ?_, h3⟩
  rw [D.glueEnd_eq_halfTurn hγ hm h1]
  exact h2

end Diagram

end Jacobi

/-! ### Renaming half-edges -/

namespace Jacobi

namespace Diagram

variable {V L W M : Type*} [DecidableEq V] [DecidableEq L] [DecidableEq W] [DecidableEq M]

section map

variable (D : Diagram V L) {m : L → L} {m' : M → M} (e : HalfEdge V L ≃ HalfEdge W M)
  (he : ∀ x, legMap m' (e x) = e (legMap m x))

include he

/-- A bijection of half-edges that commutes with the matchings carries chains to chains. -/
theorem chase_map (n : ℕ) (y : HalfEdge V L) :
    (D.map e).chase m' n (e y) = e (D.chase m n y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    by_cases hy : legMap m y = y
    · rw [D.chase_of_fixed m _ hy, chase_of_fixed]
      rw [he, hy]
    · have hy' : legMap m' (e y) ≠ e y := by
        rw [he]
        exact fun h => hy (e.injective h)
      rw [D.chase_succ_of_ne m n hy, (D.map e).chase_succ_of_ne m' n hy', he, map_pair_apply, ih]

variable [Fintype L] [Fintype M] (hcard : Fintype.card L = Fintype.card M)

include hcard

/-- A bijection of half-edges that commutes with the matchings carries the far end of a chain to
the far end of the image chain. -/
theorem glueEnd_map (x : HalfEdge V L) :
    (D.map e).glueEnd m' (e x) = e (D.glueEnd m x) := by
  rw [glueEnd, glueEnd, map_pair_apply, ← hcard, D.chase_map e he]

/-- Validity of a gluing is carried along a bijection of half-edges that commutes with the
matchings. -/
theorem GlueValid.map {D : Diagram V L} (h : D.GlueValid m) : (D.map e).GlueValid m' := by
  intro x hx
  obtain ⟨y, rfl⟩ := e.surjective x
  have hy : legMap m y = y := e.injective (by rw [← he, hx])
  obtain ⟨h1, h2, h3⟩ := h y hy
  rw [D.glueEnd_map e he hcard]
  exact ⟨by rw [he, h1], by rw [D.glueEnd_map e he hcard, h2], fun h => h3 (e.injective h)⟩

/-- Properness of a gluing is carried along a bijection of half-edges that commutes with the
matchings. -/
theorem GlueProper.map {D : Diagram V L} (h : D.GlueProper m) : (D.map e).GlueProper m' := by
  intro l'
  obtain ⟨y, hy⟩ := e.surjective (Sum.inr l')
  rw [← hy, ← hcard, D.chase_map e he, he]
  congr 1
  rcases y with a | l
  · rw [D.chase_of_fixed m _ (legMap_inl m a)]
    rfl
  · exact h l

end map

section glueEquiv

variable {m : L → L} {m' : M → M} (e : HalfEdge V L ≃ HalfEdge W M)
  (he : ∀ x, legMap m' (e x) = e (legMap m x))

include he in
omit [DecidableEq V] [DecidableEq L] [DecidableEq W] [DecidableEq M] in
/-- The inverse of a bijection that commutes with the matchings commutes with them too. -/
theorem legMap_symm_apply (x : HalfEdge W M) : legMap m (e.symm x) = e.symm (legMap m' x) := by
  apply e.injective
  rw [← he, e.apply_symm_apply, e.apply_symm_apply]

/-- The bijection between the half-edges of two glued graphs that is induced by a bijection `e`
of the half-edges of the original graphs commuting with the matchings. -/
def glueEquiv : HalfEdge V {l : L // m l = l} ≃ HalfEdge W {l : M // m' l = l} where
  toFun x := glueRestrict m' (e (glueIncl m x)) (by rw [he, legMap_glueIncl])
  invFun x := glueRestrict m (e.symm (glueIncl m' x))
    (by rw [legMap_symm_apply e he, legMap_glueIncl])
  left_inv x := by
    apply glueIncl_injective m
    rw [glueIncl_glueRestrict, glueIncl_glueRestrict, e.symm_apply_apply]
  right_inv x := by
    apply glueIncl_injective m'
    rw [glueIncl_glueRestrict, glueIncl_glueRestrict, e.apply_symm_apply]

omit [DecidableEq V] [DecidableEq L] [DecidableEq W] [DecidableEq M] in
/-- The bijection of the half-edges of the glued graphs is the given bijection on the half-edges
that are not glued legs. -/
theorem glueIncl_glueEquiv (x : HalfEdge V {l : L // m l = l}) :
    glueIncl m' (glueEquiv e he x) = e (glueIncl m x) :=
  glueIncl_glueRestrict _ _ _

omit [DecidableEq V] [DecidableEq L] [DecidableEq W] [DecidableEq M] in
/-- The inverse of the bijection of the half-edges of the glued graphs is the inverse of the
given bijection on the half-edges that are not glued legs. -/
theorem glueIncl_glueEquiv_symm (x : HalfEdge W {l : M // m' l = l}) :
    glueIncl m ((glueEquiv e he).symm x) = e.symm (glueIncl m' x) :=
  glueIncl_glueRestrict _ _ _

variable [Fintype L] [Fintype M]

/-- The half-edge that the glued graph pairs with `x` is the far end of the chain from `x`. -/
theorem glueIncl_glue_pair (D : Diagram V L) (h : D.GlueValid m)
    (x : HalfEdge V {l : L // m l = l}) :
    glueIncl m ((D.glue m h).pair x) = D.glueEnd m (glueIncl m x) :=
  glueIncl_glueRestrict _ _ _

/-- Gluing commutes with a bijection of half-edges that commutes with the matchings. -/
theorem glue_map (D : Diagram V L) (hcard : Fintype.card L = Fintype.card M)
    (h : D.GlueValid m) (h' : (D.map e).GlueValid m') :
    (D.map e).glue m' h' = (D.glue m h).map (glueEquiv e he) := by
  ext x
  apply glueIncl_injective m'
  rw [glueIncl_glue_pair, map_pair, glueIncl_glueEquiv, glueIncl_glue_pair,
    glueIncl_glueEquiv_symm, ← D.glueEnd_map e he hcard, e.apply_symm_apply]

end glueEquiv

section swap

variable {m : L → L} (p q : V × Fin 3)

omit [DecidableEq V] [DecidableEq L] in
/-- A leg is not moved by the exchange of two half-edges at trivalent vertices. -/
theorem swap_inl_inl_inr [DecidableEq (HalfEdge V L)] (l : L) :
    Equiv.swap (Sum.inl p : HalfEdge V L) (Sum.inl q) (Sum.inr l) = Sum.inr l :=
  Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)

/-- The exchange of two half-edges at trivalent vertices acts on the half-edges at trivalent
vertices only. -/
theorem swap_inl_inl_inl (a : V × Fin 3) :
    Equiv.swap (Sum.inl p : HalfEdge V L) (Sum.inl q) (Sum.inl a) = Sum.inl (Equiv.swap p q a) := by
  rw [← Equiv.Perm.sumCongr_swap_refl]
  rfl

/-- The exchange of two half-edges at trivalent vertices commutes with every matching of the
legs. -/
theorem legMap_swap_inl_inl (x : HalfEdge V L) :
    legMap m (Equiv.swap (Sum.inl p : HalfEdge V L) (Sum.inl q) x)
      = Equiv.swap (Sum.inl p : HalfEdge V L) (Sum.inl q) (legMap m x) := by
  rcases x with a | l
  · rw [swap_inl_inl_inl, legMap_inl, legMap_inl, swap_inl_inl_inl]
  · rw [swap_inl_inl_inr, legMap_inr, swap_inl_inl_inr]

/-- On the glued graph, the bijection induced by the exchange of two half-edges at trivalent
vertices is the exchange of the same two half-edges. -/
theorem glueEquiv_swap :
    glueEquiv (m := m) (m' := m) (Equiv.swap (Sum.inl p : HalfEdge V L) (Sum.inl q))
        (legMap_swap_inl_inl p q)
      = Equiv.swap (Sum.inl p : HalfEdge V {l : L // m l = l}) (Sum.inl q) := by
  ext x
  apply glueIncl_injective m
  rw [glueIncl_glueEquiv]
  rcases x with a | l
  · rw [swap_inl_inl_inl]
    change Equiv.swap (Sum.inl p : HalfEdge V L) (Sum.inl q) (Sum.inl a) = _
    rw [swap_inl_inl_inl]
    rfl
  · rw [swap_inl_inl_inr]
    change Equiv.swap (Sum.inl p : HalfEdge V L) (Sum.inl q) (Sum.inr l.1) = _
    rw [swap_inl_inl_inr]
    rfl

end swap

section sumCongr

variable {m : L → L} {m' : M → M} (a : V × Fin 3 ≃ W × Fin 3) (g : L ≃ M)
  (hg : ∀ l, m' (g l) = g (m l))

include hg

omit [DecidableEq V] [DecidableEq L] [DecidableEq W] [DecidableEq M] in
/-- A renaming of the half-edges at trivalent vertices and of the legs commutes with the
matchings when the renaming of the legs does. -/
theorem legMap_sumCongr (x : HalfEdge V L) :
    legMap m' (Equiv.sumCongr a g x) = Equiv.sumCongr a g (legMap m x) := by
  rcases x with b | l
  · rfl
  · exact congrArg Sum.inr (hg l)

omit [DecidableEq V] [DecidableEq L] [DecidableEq W] [DecidableEq M] in
/-- A leg is fixed by the first matching exactly when its new name is fixed by the second. -/
theorem fixed_iff_of_comm (l : L) : m l = l ↔ m' (g l) = g l := by
  rw [hg]
  exact ⟨fun h => congrArg g h, fun h => g.injective h⟩

omit [DecidableEq V] [DecidableEq L] [DecidableEq W] [DecidableEq M] in
/-- On the glued graph, the bijection induced by a renaming of the half-edges at trivalent
vertices and of the legs is the renaming restricted to the legs that are not glued. -/
theorem glueEquiv_sumCongr :
    glueEquiv (Equiv.sumCongr a g) (legMap_sumCongr a g hg)
      = Equiv.sumCongr a (g.subtypeEquiv (fixed_iff_of_comm g hg)) := by
  ext x
  apply glueIncl_injective m'
  rw [glueIncl_glueEquiv]
  rcases x with b | l <;> rfl

end sumCongr

end Diagram

end Jacobi
