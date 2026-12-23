import Canon.Lemmas.Cluster.PathOrdered
import Mathlib.Tactic.LinearCombination

/-!
# Wall crossings are multiplicative

The series by which a wall multiplies the monomials that cross it form a cocycle: a monomial of
height `s + t` is multiplied by the series of height `t` times the series of height `s` in which
the variable is rescaled by `q ^ (-2 t)`. This says that a wall crossing respects the products of
monomials in the quantum torus.

The crossings of two walls with the same normal compose to the crossing of the wall whose function
is the product of the two functions.

## Main results

* `Cluster.crossingSeries_add`: the cocycle identity.
* `Cluster.Wall.crossingComp_crossing_of_series_eq_mul`: the composite of two parallel walls.
-/

namespace Cluster

open Finset

variable {k : Type*} [CommRing k]

/-- Two rescalings by units in a row. -/
private theorem rescale_units_mul (a b : kˣ) (f : PowerSeries k) :
    PowerSeries.rescale (a : k) (PowerSeries.rescale (b : k) f) =
      PowerSeries.rescale ((b * a : kˣ) : k) f := by
  rw [PowerSeries.rescale_rescale, Units.val_mul, mul_comm]

/-- The product `wallFactor` at a non-negative height, over a ring. -/
private theorem wallFactor_nat (v : kˣ) (f : PowerSeries k) (n : ℕ) :
    wallFactor v f (n : ℤ) =
      ∏ j ∈ range n, PowerSeries.rescale ((v ^ (-(2 * (j : ℤ) + 1)) : kˣ) : k) f := by
  rcases n with _ | n
  · simp [wallFactor]
  · have h : SignType.sign (((n + 1 : ℕ) : ℤ)) = 1 := sign_pos (by positivity)
    unfold wallFactor
    rw [h, Int.natAbs_natCast]
    simp

/-- The product `wallFactor` at a non-positive height, over a ring. -/
private theorem wallFactor_neg_nat (v : kˣ) (f : PowerSeries k) (n : ℕ) :
    wallFactor v f (-(n : ℤ)) =
      ∏ j ∈ range n, PowerSeries.rescale ((v ^ (2 * (j : ℤ) + 1) : kˣ) : k) f := by
  rcases n with _ | n
  · simp [wallFactor]
  · have h : SignType.sign (-((n + 1 : ℕ) : ℤ)) = -1 :=
      sign_neg (neg_lt_zero.2 (by positivity))
    unfold wallFactor
    rw [h, Int.natAbs_neg, Int.natAbs_natCast]
    simp

/-- Towards the negative side, a monomial of height `n ≥ 0` is multiplied by `wallFactor`. -/
private theorem crossingSeries_nat (v : kˣ) (f : PowerSeries k) (n : ℕ) :
    crossingSeries v f (n : ℤ) (-1) = wallFactor v f n := by
  refine if_neg fun h => ?_
  have h0 : SignType.sign (n : ℤ) ≠ -1 := by
    rw [Ne, sign_eq_neg_one_iff]
    omega
  exact h0 h.symm

/-- Towards the negative side, a monomial of height `-n ≤ 0` is divided by `wallFactor`. -/
private theorem crossingSeries_neg_nat_mul (v : kˣ) {f : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 1) (n : ℕ) :
    crossingSeries v f (-(n : ℤ)) (-1) * wallFactor v f (-(n : ℤ)) = 1 := by
  rcases n with _ | n
  · simp [crossingSeries, wallFactor]
  · have h : SignType.sign (-((n + 1 : ℕ) : ℤ)) = -1 :=
      sign_neg (neg_lt_zero.2 (by positivity))
    unfold crossingSeries
    rw [if_pos h.symm]
    exact PowerSeries.invOfUnit_mul _ 1
      (by rw [constantCoeff_wallFactor v hf, Units.val_one])

/-- The series of two consecutive heights, for a crossing towards the negative side. -/
private theorem crossingSeries_succ (v : kˣ) {f : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 1) (s : ℤ) :
    crossingSeries v f (s + 1) (-1) =
      crossingSeries v f s (-1) *
        PowerSeries.rescale ((v ^ (-(2 * s + 1)) : kˣ) : k) f := by
  rcases le_or_gt 0 s with hs | hs
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hs
    rw [← Nat.cast_succ, crossingSeries_nat, crossingSeries_nat, wallFactor_nat, wallFactor_nat,
      prod_range_succ]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, s = -((n + 1 : ℕ) : ℤ) := ⟨(-s - 1).toNat, by omega⟩
    have h1 := crossingSeries_neg_nat_mul v hf (n + 1)
    have h2 := crossingSeries_neg_nat_mul v hf n
    rw [wallFactor_neg_nat, prod_range_succ, ← wallFactor_neg_nat] at h1
    have e1 : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by
      push_cast
      ring
    have e2 : -(2 * -((n + 1 : ℕ) : ℤ) + 1) = 2 * (n : ℤ) + 1 := by
      push_cast
      ring
    rw [e1, e2]
    linear_combination
      (crossingSeries v f (-((n + 1 : ℕ) : ℤ)) (-1) *
        PowerSeries.rescale ((v ^ (2 * (n : ℤ) + 1) : kˣ) : k) f) * h2 -
      crossingSeries v f (-(n : ℤ)) (-1) * h1

/-- The cocycle identity for the crossings towards the negative side. -/
private theorem crossingSeries_add_neg_one (v : kˣ) {f : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 1) (s t : ℤ) :
    crossingSeries v f (s + t) (-1) =
      PowerSeries.rescale ((v ^ (-(2 * t)) : kˣ) : k) (crossingSeries v f s (-1)) *
        crossingSeries v f t (-1) := by
  have hstep : ∀ s : ℤ, PowerSeries.rescale ((v ^ (-(2 * t)) : kˣ) : k)
      (PowerSeries.rescale ((v ^ (-(2 * s + 1)) : kˣ) : k) f) =
        PowerSeries.rescale ((v ^ (-(2 * (s + t) + 1)) : kˣ) : k) f := by
    intro s
    rw [rescale_units_mul, ← zpow_add,
      show -(2 * s + 1) + -(2 * t) = -(2 * (s + t) + 1) by ring]
  have hunit : ∀ s : ℤ, IsUnit (PowerSeries.rescale ((v ^ s : kˣ) : k) f) := by
    intro s
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
    exact isUnit_one
  induction s using Int.induction_on with
  | zero =>
    have h0 : crossingSeries v f 0 (-1) = 1 := by
      simp [crossingSeries, wallFactor]
    rw [h0, zero_add, map_one, one_mul]
  | succ n ih =>
    rw [add_right_comm, crossingSeries_succ v hf, ih, crossingSeries_succ v hf, map_mul, hstep]
    ring
  | pred n ih =>
    have h1 := crossingSeries_succ v hf (-(n : ℤ) - 1 + t)
    have h2 := crossingSeries_succ v hf (-(n : ℤ) - 1)
    have e1 : -(n : ℤ) - 1 + t + 1 = -(n : ℤ) + t := by ring
    rw [e1, ih] at h1
    rw [sub_add_cancel] at h2
    rw [h2, map_mul, hstep] at h1
    refine (hunit (-(2 * (-(n : ℤ) - 1 + t) + 1))).mul_right_cancel ?_
    rw [← h1]
    ring

/-- **A wall crossing is multiplicative.** The series by which a wall multiplies a monomial of
height `s + t` is that of the height `t`, times that of the height `s` in which the variable is
rescaled by `q ^ (-2 t)`. The factor is the one that appears when the variable moves past a
monomial of height `t` in the quantum torus. -/
theorem crossingSeries_add (v : kˣ) {f : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 1) (s t : ℤ) {σ : SignType} (hσ : σ ≠ 0) :
    crossingSeries v f (s + t) σ =
      PowerSeries.rescale ((v ^ (-(2 * t)) : kˣ) : k) (crossingSeries v f s σ) *
        crossingSeries v f t σ := by
  have hneg := crossingSeries_add_neg_one v hf s t
  cases σ with
  | zero => exact absurd rfl hσ
  | neg => exact hneg
  | pos =>
    have h1 : ∀ r : ℤ, crossingSeries v f r 1 * crossingSeries v f r (-1) = 1 := fun r =>
      crossingSeries_mul_neg v hf r (by decide)
    have h2 : PowerSeries.rescale ((v ^ (-(2 * t)) : kˣ) : k) (crossingSeries v f s 1) *
        PowerSeries.rescale ((v ^ (-(2 * t)) : kˣ) : k) (crossingSeries v f s (-1)) = 1 := by
      rw [← map_mul, h1, map_one]
    have h3 := h1 (s + t)
    rw [hneg] at h3
    change crossingSeries v f (s + t) 1 = PowerSeries.rescale _ (crossingSeries v f s 1) *
      crossingSeries v f t 1
    linear_combination
      (PowerSeries.rescale ((v ^ (-(2 * t)) : kˣ) : k) (crossingSeries v f s 1) *
        crossingSeries v f t 1) * h3 -
      crossingSeries v f (s + t) 1 * crossingSeries v f t 1 * crossingSeries v f t (-1) * h2 -
      crossingSeries v f (s + t) 1 * h1 t

/-- The series of a crossing is multiplicative in the function of the wall. -/
private theorem crossingSeries_mul (v : kˣ) {f g : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1) (s : ℤ)
    (σ : SignType) :
    crossingSeries v (f * g) s σ = crossingSeries v f s σ * crossingSeries v g s σ := by
  have hmul : wallFactor v (f * g) s = wallFactor v f s * wallFactor v g s := by
    simp only [wallFactor, map_mul, prod_mul_distrib]
  have hinv : ∀ {h : PowerSeries k}, PowerSeries.constantCoeff h = 1 →
      PowerSeries.invOfUnit (wallFactor v h s) 1 * wallFactor v h s = 1 := fun hh =>
    PowerSeries.invOfUnit_mul _ 1 (by rw [constantCoeff_wallFactor v hh, Units.val_one])
  unfold crossingSeries
  split_ifs
  · have h1 := hinv hf
    have h2 := hinv hg
    have h3 := hinv (h := f * g) (by rw [map_mul, hf, hg, one_mul])
    rw [hmul] at h3 ⊢
    linear_combination
      (PowerSeries.invOfUnit (wallFactor v f s) 1 * PowerSeries.invOfUnit (wallFactor v g s) 1) *
        h3 -
      PowerSeries.invOfUnit (wallFactor v f s * wallFactor v g s) 1 *
        PowerSeries.invOfUnit (wallFactor v g s) 1 * wallFactor v g s * h1 -
      PowerSeries.invOfUnit (wallFactor v f s * wallFactor v g s) 1 * h2
  · exact hmul

section Parallel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}

/-- **Parallel walls.** The crossings of two walls with the same normal compose to the crossing of
the wall whose function is the product of the two functions. -/
theorem Wall.crossingComp_crossing_of_series_eq_mul (W₁ W₂ W : Wall B k)
    (h₁ : W₁.normal = W.normal) (h₂ : W₂.normal = W.normal)
    (hs : W.series = W₁.series * W₂.series) (v : kˣ) (σ : SignType) :
    crossingComp B (W₂.crossing v σ) (W₁.crossing v σ) = W.crossing v σ := by
  funext m
  ext ν
  rw [coeff_crossingComp]
  by_cases hν : ∃ c : ℕ, ν = c • W.normal
  · obtain ⟨c, rfl⟩ := hν
    have hinj : Function.Injective fun q : ℕ × ℕ => (q.1 • W.normal, q.2 • W.normal) := by
      intro q q' h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (W.nsmul_normal_injective h.1) (W.nsmul_normal_injective h.2)
    have hsub : (antidiagonal c).image (fun q : ℕ × ℕ => (q.1 • W.normal, q.2 • W.normal)) ⊆
        antidiagonal (c • W.normal) := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      rw [mem_antidiagonal] at hq ⊢
      rw [← hq, add_smul]
    rw [← Finset.sum_subset hsub, Finset.sum_image fun x _ y _ h => hinj h]
    · have hterm : ∀ q ∈ antidiagonal c,
          MvPowerSeries.coeff (q.1 • W.normal) (W₁.crossing v σ m) *
            MvPowerSeries.coeff (q.2 • W.normal)
              (W₂.crossing v σ (m + wallExponent B (q.1 • W.normal))) =
          ((v ^ ((c : ℤ) * wallHeight W.normal m) : kˣ) : k) *
            (PowerSeries.coeff q.1 (crossingSeries v W₁.series (wallHeight W.normal m) σ) *
              PowerSeries.coeff q.2 (crossingSeries v W₂.series (wallHeight W.normal m) σ)) := by
        intro q hq
        have e1 := W₁.coeff_crossing_nsmul v σ m q.1
        have e2 := W₂.coeff_crossing_nsmul v σ (m + wallExponent B (q.1 • W.normal)) q.2
        rw [h₁] at e1
        rw [h₂, wallHeight_add_nsmul W.skew] at e2
        rw [mem_antidiagonal] at hq
        rw [e1, e2, ← hq]
        push_cast
        rw [add_mul, zpow_add, Units.val_mul]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← PowerSeries.coeff_mul,
        ← crossingSeries_mul v W₁.series_constantCoeff W₂.series_constantCoeff, ← hs,
        W.coeff_crossing_nsmul]
    · intro p hp hnot
      by_contra hne
      obtain ⟨h3, h4⟩ := ne_zero_and_ne_zero_of_mul hne
      obtain ⟨a, ha⟩ := W₁.exists_eq_nsmul_of_coeff_crossing_ne_zero v σ m h3
      obtain ⟨b, hb⟩ := W₂.exists_eq_nsmul_of_coeff_crossing_ne_zero v σ _ h4
      rw [h₁] at ha
      rw [h₂] at hb
      apply hnot
      rw [Finset.mem_image]
      refine ⟨(a, b), ?_, Prod.ext ha.symm hb.symm⟩
      rw [mem_antidiagonal] at hp ⊢
      rw [ha, hb, ← add_smul] at hp
      exact W.nsmul_normal_injective hp
  · rw [W.coeff_crossing_eq_zero v σ m fun c hc => hν ⟨c, hc⟩]
    refine Finset.sum_eq_zero fun p hp => ?_
    by_contra hne
    obtain ⟨h3, h4⟩ := ne_zero_and_ne_zero_of_mul hne
    obtain ⟨a, ha⟩ := W₁.exists_eq_nsmul_of_coeff_crossing_ne_zero v σ m h3
    obtain ⟨b, hb⟩ := W₂.exists_eq_nsmul_of_coeff_crossing_ne_zero v σ _ h4
    rw [mem_antidiagonal, ha, hb, h₁, h₂, ← add_smul] at hp
    exact hν ⟨a + b, hp.symm⟩

end Parallel

end Cluster
