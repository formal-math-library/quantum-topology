import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Products along the orbits of a map

Let `f` be a map of a set `X` and `h` a function on `X` with values in a group. The product of `h`
along the orbit of a periodic point is `turn f h x = h x * h (f x) * ⋯`, with one factor for every
point of the orbit.

* `turn_apply`, `turn_reverse`: other points of the orbit and orbits in the other direction;
* `turn_merge`: two orbits that are joined to one;
* `turn_eq_one`: if `h` is the change of a function along the orbit, then the product is `1`.
-/

namespace FurtherProofs.ClosedPositivity

open Function

variable {X G : Type*} [Group G] {f g : X → X} {h : X → G} {x y : X} {n : ℕ}

/-- The product of `h x`, `h (f x)` and so on, with `n` factors. -/
def orbitProd (f : X → X) (h : X → G) : ℕ → X → G
  | 0, _ => 1
  | n + 1, x => h x * orbitProd f h n (f x)

/-- The product of `h` along the orbit of a periodic point, beginning with this point. -/
noncomputable def turn (f : X → X) (h : X → G) (x : X) : G := orbitProd f h (minimalPeriod f x) x

/-- The product over `m + n` points is that over `m` points times that over the next `n` points. -/
theorem orbitProd_add (m n : ℕ) (x : X) :
    orbitProd f h (m + n) x = orbitProd f h m x * orbitProd f h n (f^[m] x) := by
  induction m generalizing x with
  | zero => simp [orbitProd]
  | succ m ih => rw [Nat.succ_add, orbitProd, ih, orbitProd, mul_assoc, iterate_succ_apply]

/-- Maps which agree along an orbit have the same products along it. -/
theorem iterate_eq_and_orbitProd_eq (hg : ∀ k < n, g (f^[k] x) = f (f^[k] x)) :
    g^[n] x = f^[n] x ∧ orbitProd g h n x = orbitProd f h n x := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih fun k hk => hg k (hk.trans n.lt_succ_self)
    refine ⟨?_, ?_⟩
    · rw [iterate_succ_apply', iterate_succ_apply', h1, hg n n.lt_succ_self]
    · rw [orbitProd_add, orbitProd_add, h1, h2]
      rfl

/-- Maps which agree along an orbit have the same product along it. -/
theorem turn_congr (hg : ∀ k, g (f^[k] x) = f (f^[k] x)) : turn g h x = turn f h x := by
  have h1 : minimalPeriod g x = minimalPeriod f x :=
    minimalPeriod_eq_minimalPeriod_iff.2 fun n => by
      rw [IsPeriodicPt, IsFixedPt, (iterate_eq_and_orbitProd_eq (h := h) fun k _ => hg k).1]
      rfl
  rw [turn, turn, h1, (iterate_eq_and_orbitProd_eq fun k _ => hg k).2]

/-- **The product from the next point on** is conjugate. -/
theorem turn_apply (hx : x ∈ periodicPts f) : turn f h (f x) = (h x)⁻¹ * turn f h x * h x := by
  have h1 : orbitProd f h (minimalPeriod f x + 1) x = turn f h x * h x := by
    rw [orbitProd_add, iterate_minimalPeriod, orbitProd, orbitProd, mul_one]
    rfl
  rw [turn, minimalPeriod_apply hx, mul_assoc, ← h1, orbitProd, inv_mul_cancel_left]

/-- **The product in the other direction** is the inverse. The map `g` reverses the orbits of
`f`. -/
theorem turn_reverse (hx : x ∈ periodicPts f) (hf : Injective f) (hgi : Injective g)
    (hg : ∀ y, f (g (f y)) = g y) (hh : ∀ y, h (g y) = (h y)⁻¹) :
    turn f h (g x) = (turn f h (f x))⁻¹ := by
  have key : ∀ (n : ℕ) y, f^[n] (g (f^[n] y)) = g y ∧
      orbitProd f h n (g (f^[n] y)) = (orbitProd f h n (f y))⁻¹ := fun n => by
    induction n with
    | zero => exact fun y => ⟨rfl, inv_one.symm⟩
    | succ n ih =>
      intro y
      obtain ⟨h1, h2⟩ := ih y
      have h3 : f (g (f^[n + 1] y)) = g (f^[n] y) := by rw [iterate_succ_apply', hg]
      refine ⟨by rw [iterate_succ_apply, h3, h1], ?_⟩
      rw [orbitProd, h3, h2, hh, orbitProd_add, mul_inv_rev, ← iterate_succ_apply]
      simp [orbitProd]
  have h1 : minimalPeriod f (g x) = minimalPeriod f x := by
    refine minimalPeriod_eq_minimalPeriod_iff.2 fun n => ⟨fun h1 => ?_, fun h1 => ?_⟩
    · exact hgi (hf.iterate n ((key n x).1.trans h1.eq.symm))
    · have h2 := (key n x).1
      rwa [h1.eq] at h2
  rw [turn, turn, h1, minimalPeriod_apply hx]
  simpa [iterate_minimalPeriod] using (key (minimalPeriod f x) x).2

/-- The map `g` leaves the orbit of `x` at its last point, where it leads to `y`. -/
private theorem iterate_minimalPeriod_eq [DecidableEq X] (hx : x ∈ periodicPts f)
    (hg : ∀ k, g (f^[k] x) = if f^[k + 1] x = x then y else f^[k + 1] x) :
    g^[minimalPeriod f x] x = y ∧ orbitProd g h (minimalPeriod f x) x = turn f h x ∧
      ∀ k < minimalPeriod f x, g^[k] x = f^[k] x := by
  have key : ∀ k < minimalPeriod f x, g^[k] x = f^[k] x ∧ orbitProd g h k x = orbitProd f h k x :=
    fun k hk => iterate_eq_and_orbitProd_eq fun l hl => by
      rw [hg, if_neg fun h1 => ?_, iterate_succ_apply']
      exact (not_isPeriodicPt_of_pos_of_lt_minimalPeriod l.succ_ne_zero (by omega)) h1
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (minimalPeriod_pos_of_mem_periodicPts hx).ne'
  obtain ⟨h1, h2⟩ := key m (by omega)
  refine ⟨?_, ?_, fun k hk => (key k hk).1⟩
  · rw [hm, iterate_succ_apply', h1, hg, if_pos]
    rw [← Nat.succ_eq_add_one, ← hm, iterate_minimalPeriod]
  · rw [turn, hm, Nat.succ_eq_add_one, orbitProd_add, orbitProd_add, h1, h2]
    rfl

/-- **Two orbits are joined**: `g` leads from the last point of the orbit of `x` to `y`, and from
the last point of the orbit of `y` to `x`. -/
theorem turn_merge [DecidableEq X] (hx : x ∈ periodicPts f) (hy : y ∈ periodicPts f)
    (hxy : ∀ k, f^[k] x ≠ y)
    (hgx : ∀ k, g (f^[k] x) = if f^[k + 1] x = x then y else f^[k + 1] x)
    (hgy : ∀ k, g (f^[k] y) = if f^[k + 1] y = y then x else f^[k + 1] y) :
    turn g h x = turn f h x * turn f h y := by
  obtain ⟨h1, h2, h3⟩ := iterate_minimalPeriod_eq (h := h) hx hgx
  obtain ⟨h4, h5, h6⟩ := iterate_minimalPeriod_eq (h := h) hy hgy
  have h7 : IsPeriodicPt g (minimalPeriod f y + minimalPeriod f x) x := by
    rw [IsPeriodicPt, IsFixedPt, iterate_add_apply, h1, h4]
  have hx0 := minimalPeriod_pos_of_mem_periodicPts hx
  have h8 : minimalPeriod g x = minimalPeriod f x + minimalPeriod f y := by
    refine le_antisymm ((h7.minimalPeriod_le (by omega)).trans_eq (add_comm _ _)) ?_
    by_contra! h8
    have h9 := h7.minimalPeriod_pos (by omega)
    have h10 := iterate_minimalPeriod (f := g) (x := x)
    rcases lt_or_ge (minimalPeriod g x) (minimalPeriod f x) with h11 | h11
    · rw [h3 _ h11] at h10
      exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod h9.ne' h11 h10
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h11
      rw [hk, iterate_add_apply, h1, h6 k (by omega)] at h10
      refine hxy (minimalPeriod f y - k) ?_
      rw [← h10, ← iterate_add_apply, Nat.sub_add_cancel (by omega), iterate_minimalPeriod]
  rw [turn, h8, orbitProd_add, h1, h2, h5]

/-- If `h` is the change of a function along an orbit, then the product along the orbit is `1`. -/
theorem turn_eq_one {φ : X → G} (hφ : ∀ k, φ (f^[k + 1] x) = φ (f^[k] x) * h (f^[k] x)) :
    turn f h x = 1 := by
  have key : ∀ n, φ (f^[n] x) = φ x * orbitProd f h n x := fun n => by
    induction n with
    | zero => simp [orbitProd]
    | succ n ih => rw [hφ, ih, orbitProd_add, mul_assoc]; simp [orbitProd]
  have h1 := key (minimalPeriod f x)
  rwa [iterate_minimalPeriod, eq_comm, mul_eq_left] at h1

end FurtherProofs.ClosedPositivity
