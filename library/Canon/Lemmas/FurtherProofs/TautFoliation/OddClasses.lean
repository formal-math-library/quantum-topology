/-
Exactness of a filtered differential on one half of its complex.
-/
import Mathlib.LinearAlgebra.Pi

/-!
# Exactness of a filtered differential on one half of its complex

A differential `D` on the functions on a finite set of graded generators, each of them even or odd,
has a leading part `d`, of degree `-1`; the rest of `D` lowers the degree by more than one.  If all
odd `d`-closed functions are `d`-exact, then all odd `D`-closed functions are `D`-exact.
-/

namespace FurtherProofs.TautFoliation

variable {G R : Type*} [Finite G] [DecidableEq G] [CommRing R] {deg : G → ℤ} {odd : G → Prop}
  {d D : (G → R) →ₗ[R] G → R}

/-- If the odd closed elements of the leading part `d` are exact, so are those of `D`. -/
theorem mem_range_of_isLeadingPart (hDD : ∀ x, D (D x) = 0)
    (hd : ∀ y z, d (Pi.single y 1) z ≠ 0 → deg z = deg y - 1)
    (hDd : ∀ y z, D (Pi.single y 1) z ≠ d (Pi.single y 1) z → deg z < deg y - 1)
    (ho : ∀ y z, D (Pi.single y 1) z ≠ 0 → (odd z ↔ ¬ odd y))
    (h : ∀ x, (∀ y, x y ≠ 0 → odd y) → d x = 0 → x ∈ LinearMap.range d) {x : G → R}
    (hx : ∀ y, x y ≠ 0 → odd y) (hDx : D x = 0) : x ∈ LinearMap.range D := by
  classical
  have := Fintype.ofFinite G
  have hsum : ∀ (f : (G → R) →ₗ[R] G → R) x z, f x z = ∑ y, x y * f (Pi.single y 1) z := by
    intro f x z
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show Pi.single y (x y) = x y • (Pi.single y 1 : G → R) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul]
    rfl
  have heq : ∀ y z, deg z = deg y - 1 → D (Pi.single y 1) z = d (Pi.single y 1) z :=
    fun y z hz => by_contra fun h0 => (hDd y z h0).ne hz
  have hle : ∀ y z, D (Pi.single y 1) z ≠ 0 → deg z ≤ deg y - 1 := fun y z hz => by
    by_cases h0 : D (Pi.single y 1) z = d (Pi.single y 1) z
    · exact (hd y z (h0 ▸ hz)).le
    · exact (hDd y z h0).le
  obtain ⟨m, hm⟩ : ∃ m, ∀ y, m ≤ deg y := by
    obtain ⟨m, hm⟩ := (Set.finite_range deg).bddBelow
    exact ⟨m, fun y => hm ⟨y, rfl⟩⟩
  suffices H : ∀ k : ℕ, ∀ x : G → R, (∀ y, x y ≠ 0 → odd y) → D x = 0 →
      (∀ y, x y ≠ 0 → deg y < m + k) → x ∈ LinearMap.range D by
    obtain ⟨M, hM⟩ := (Set.finite_range deg).bddAbove
    refine H (M + 1 - m).toNat x hx hDx fun y _ => ?_
    have := hM ⟨y, rfl⟩
    omega
  intro k
  induction k with
  | zero =>
    intro x _ _ hk
    have : x = 0 := funext fun y => by_contra fun hy => by
      have := hk y hy
      have := hm y
      omega
    exact this ▸ zero_mem _
  | succ k ih =>
    intro x hx hDx hk
    set n := m + k with hn
    have hk' : ∀ y, x y ≠ 0 → deg y ≤ n := fun y hy => by
      have := hk y hy
      push_cast at this
      omega
    -- the part of highest degree is `d`-closed
    obtain ⟨w, hw⟩ := h (fun y => if deg y = n then x y else 0)
      (fun y hy => hx y fun h0 => hy (by simp [h0])) (by
        funext z
        by_cases hz : deg z = n - 1
        · rw [hsum, ← hDx, hsum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rcases eq_or_ne (x y) 0 with hxy | hxy
          · simp [hxy]
          have := hk' y hxy
          split_ifs with hy
          · rw [heq y z (by omega)]
          · rw [zero_mul, show D (Pi.single y 1) z = 0 from by_contra fun h0 => by
              have := hle y z h0
              omega, mul_zero]
        · rw [hsum]
          refine Finset.sum_eq_zero fun y _ => ?_
          split_ifs with hy
          · rw [show d (Pi.single y 1) z = 0 from by_contra fun h0 => by
              have := hd y z h0
              omega, mul_zero]
          · exact zero_mul _)
    let w' : G → R := fun y => if deg y = n + 1 ∧ ¬ odd y then w y else 0
    have hw' : ∀ z, D w' z ≠ 0 → odd z ∧ deg z ≤ n := fun z hz => by
      rw [hsum] at hz
      obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
      have h1 : deg v = n + 1 ∧ ¬ odd v := by_contra fun h0 => hv (by simp [w', h0])
      have h2 : D (Pi.single v 1) z ≠ 0 := right_ne_zero_of_mul hv
      have := hle v z h2
      exact ⟨(ho v z h2).2 h1.2, by omega⟩
    have hx' : x - D w' ∈ LinearMap.range D := by
      refine ih _ (fun y hy => ?_) (by rw [map_sub, hDx, hDD, sub_zero]) fun y hy => ?_
      · by_contra ho'
        refine hy ?_
        rw [Pi.sub_apply, show x y = 0 from by_contra fun h0 => ho' (hx y h0),
          show D w' y = 0 from by_contra fun h0 => ho' (hw' y h0).1, sub_zero]
      · by_contra hyn
        refine hy (sub_eq_zero.2 ?_)
        by_cases hyo : odd y
        swap
        · rw [show x y = 0 from by_contra fun h0 => hyo (hx y h0),
            show D w' y = 0 from by_contra fun h0 => hyo (hw' y h0).1]
        rcases eq_or_ne (deg y) n with hyn' | hyn'
        · have h1 := congrFun hw y
          rw [if_pos hyn'] at h1
          rw [← h1, hsum, hsum]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : deg v = n + 1
          · rw [heq v y (by omega)]
            rcases eq_or_ne (d (Pi.single v 1) y) 0 with h0 | h0
            · rw [h0, mul_zero, mul_zero]
            · rw [show w' v = w v from if_pos ⟨hv, (ho v y (heq v y (by omega) ▸ h0)).1 hyo⟩]
          · rw [show w' v = 0 from if_neg fun h0 => hv h0.1, zero_mul,
              show d (Pi.single v 1) y = 0 from by_contra fun h0 => by
                have := hd v y h0
                omega, mul_zero]
        · rw [show x y = 0 from by_contra fun h0 => by
            have := hk' y h0
            omega, show D w' y = 0 from by_contra fun h0 => by
            have := (hw' y h0).2
            omega]
    have := add_mem hx' (LinearMap.mem_range_self D w')
    rwa [sub_add_cancel] at this

end FurtherProofs.TautFoliation
