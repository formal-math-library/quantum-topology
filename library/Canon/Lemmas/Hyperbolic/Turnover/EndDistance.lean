/-
The distance from an axis or a horoball in terms of two planes.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Coordinates

/-!
# The distance to the end of a product of two reflections

For unit spacelike `k`, `l` with pairing `c` put `q X = u² + v² + 2 c u v` for the pairings `u`,
`v` of a point with `k` and `l`; it is the square of the hyperbolic sine of half the displacement
of the product of the two reflections.  With `4 A B = 1 - c²` its root is the profile
`A eʳ - B e⁻ʳ` of a level `r`, the level changes at most as fast as the distance, and a point
moves at unit speed through the levels along the geodesic orthogonal to them.  So beyond the set
where the root is at most `A - B`, an axis, tube or horoball, the level is the distance to it.

## Main results

* `Hyperbolic.Turnover.cosh_sub_le_pairing`: the levels are `1`-Lipschitz.
* `Hyperbolic.Turnover.exists_level_point`: the orthogonal geodesic.
* `Hyperbolic.Turnover.exists_radial_pair`: the distance and the radial segments.
-/

open Real UpperHalfSpace UpperHalfSpace.TruncatedTetrahedron Metric

noncomputable section

namespace Hyperbolic

namespace Turnover

open Hyperbolic.UpperHalfSpace

/-- The combination of the pairings with `k` and `l` that measures the displacement. -/
def pairLevel (k l x : Fin 4 → ℝ) : ℝ :=
  minkowskiPairing x k ^ 2 + minkowskiPairing x l ^ 2 +
    2 * minkowskiPairing k l * minkowskiPairing x k * minkowskiPairing x l

/-- Half of the average displacement of a vector by the two rotations. -/
def levelGradient (k l x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (minkowskiPairing x k + minkowskiPairing k l * minkowskiPairing x l) • k +
    (minkowskiPairing x l + minkowskiPairing k l * minkowskiPairing x k) • l

/-- A vector orthogonal to a nonzero causal vector is not timelike. -/
theorem minkowskiPairing_self_nonpos {v e : Fin 4 → ℝ} (he : e ≠ 0)
    (hee : 0 ≤ minkowskiPairing e e) (h : minkowskiPairing v e = 0) :
    minkowskiPairing v v ≤ 0 :=
  not_lt.1 fun hv =>
    (minkowskiPairing_self_neg he hv (by rw [minkowskiPairing_comm, h])).not_ge hee

variable {k l : Fin 4 → ℝ} (hk : minkowskiPairing k k = -1) (hl : minkowskiPairing l l = -1)
  (hc : |minkowskiPairing k l| ≤ 1)

section Bound

include hc

/-- The form is nonnegative. -/
theorem pairLevel_nonneg (x : Fin 4 → ℝ) : 0 ≤ pairLevel k l x := by
  obtain ⟨h1, h2⟩ := abs_le.1 hc
  have e : pairLevel k l x = (minkowskiPairing x k + minkowskiPairing k l * minkowskiPairing x l) ^ 2
      + (1 - minkowskiPairing k l ^ 2) * minkowskiPairing x l ^ 2 := by rw [pairLevel]; ring
  rw [e]
  have : 0 ≤ 1 - minkowskiPairing k l ^ 2 := by nlinarith
  positivity

/-- The Cauchy–Schwarz inequality of the form. -/
theorem abs_bilin_le (x y : Fin 4 → ℝ) :
    |minkowskiPairing x k * minkowskiPairing y k + minkowskiPairing x l * minkowskiPairing y l +
        minkowskiPairing k l * (minkowskiPairing x k * minkowskiPairing y l +
          minkowskiPairing x l * minkowskiPairing y k)| ≤
      √(pairLevel k l x) * √(pairLevel k l y) := by
  rw [← Real.sqrt_mul (pairLevel_nonneg hc x), ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  obtain ⟨h1, h2⟩ := abs_le.1 hc
  have : 0 ≤ 1 - minkowskiPairing k l ^ 2 := by nlinarith
  simp only [pairLevel]
  nlinarith [mul_nonneg this (sq_nonneg (minkowskiPairing x k * minkowskiPairing y l -
    minkowskiPairing x l * minkowskiPairing y k))]

end Bound

section Level

/-- The pairing of the gradient with a vector. -/
theorem pairing_levelGradient (x y : Fin 4 → ℝ) :
    minkowskiPairing y (levelGradient k l x) =
      minkowskiPairing x k * minkowskiPairing y k + minkowskiPairing x l * minkowskiPairing y l +
        minkowskiPairing k l * (minkowskiPairing x k * minkowskiPairing y l +
          minkowskiPairing x l * minkowskiPairing y k) := by
  simp only [levelGradient, minkowskiPairing_add_right, minkowskiPairing_smul_right]
  ring

include hk hl

/-- The pairings of the gradient with the two vectors. -/
theorem levelGradient_pairing (x : Fin 4 → ℝ) :
    minkowskiPairing (levelGradient k l x) k =
        -(1 - minkowskiPairing k l ^ 2) * minkowskiPairing x k ∧
      minkowskiPairing (levelGradient k l x) l =
        -(1 - minkowskiPairing k l ^ 2) * minkowskiPairing x l := by
  simp only [levelGradient, minkowskiPairing_add_left, minkowskiPairing_smul_left, hk, hl,
    minkowskiPairing_comm l k]
  constructor <;> ring

end Level

variable {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hAB : 4 * A * B = 1 - minkowskiPairing k l ^ 2)

include hA hB in
/-- The profile is strictly increasing. -/
theorem profile_lt_profile {r s : ℝ} (h : r < s) :
    A * exp r - B * exp (-r) < A * exp s - B * exp (-s) := by
  have := mul_lt_mul_of_pos_left (exp_lt_exp.2 h) hA
  have := mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg h.le)) hB
  linarith

include hA hB in
/-- Every positive number is a value of the profile, and so is `0` unless `B = 0`. -/
theorem exists_profile_eq {t : ℝ} (ht : 0 < t ∨ (t = 0 ∧ 0 < B)) :
    ∃ r, A * exp r - B * exp (-r) = t := by
  have ht0 : 0 ≤ t := by rcases ht with h | h <;> linarith [h]
  have hs0 : 0 < t + √(t ^ 2 + 4 * A * B) := by
    rcases ht with h | ⟨-, h⟩
    · linarith [sqrt_nonneg (t ^ 2 + 4 * A * B)]
    · have : 0 < √(t ^ 2 + 4 * A * B) := sqrt_pos.2 (by positivity)
      linarith
  have hS := sq_sqrt (by positivity : 0 ≤ t ^ 2 + 4 * A * B)
  generalize √(t ^ 2 + 4 * A * B) = S at hs0 hS
  refine ⟨log ((t + S) / (2 * A)), ?_⟩
  rw [exp_neg, exp_log (div_pos hs0 (by positivity)), inv_div]
  have := hs0.ne'
  field_simp
  linear_combination hS

include hk hl hc hA hB hAB

/-- **The levels are `1`-Lipschitz.** -/
theorem cosh_sub_le_pairing {X Z : UpperHalfSpace} {x z : ℝ}
    (hx : √(pairLevel k l (sheetVector X)) = A * exp x - B * exp (-x))
    (hz : √(pairLevel k l (sheetVector Z)) = A * exp z - B * exp (-z)) :
    cosh (x - z) ≤ cosh (dist X Z) := by
  set u := sheetVector X
  set w := sheetVector Z
  rw [cosh_dist_eq_pairing]
  have hpos : 0 < minkowskiPairing u w :=
    minkowskiPairing_pos (by rw [sheetVector_self]; norm_num) (sheetVector_zero_pos X)
      (by rw [sheetVector_self]; norm_num) (sheetVector_zero_pos Z)
  have hqx := pairLevel_nonneg hc u
  have hqz := pairLevel_nonneg hc w
  rcases hB.eq_or_lt' with rfl | hB'
  · -- a horoball
    have hc1 : minkowskiPairing k l ^ 2 = 1 := by linarith
    have hsq : ∀ y, pairLevel k l y =
        minkowskiPairing y (k + minkowskiPairing k l • l) ^ 2 := fun y => by
      rw [minkowskiPairing_add_right, minkowskiPairing_smul_right, pairLevel]
      linear_combination -(minkowskiPairing y l ^ 2) * hc1
    set e := k + minkowskiPairing k l • l with he
    rw [hsq, sqrt_sq_eq_abs, zero_mul, sub_zero] at hx hz
    set a := minkowskiPairing u e with ha
    set b := minkowskiPairing w e with hb
    have ha0 : a ≠ 0 := abs_pos.1 (hx.symm ▸ by positivity)
    have hb0 : b ≠ 0 := abs_pos.1 (hz.symm ▸ by positivity)
    have hee : minkowskiPairing e e = 0 := by
      simp only [he, minkowskiPairing_add_left, minkowskiPairing_add_right,
        minkowskiPairing_smul_left, minkowskiPairing_smul_right, hk, hl, minkowskiPairing_comm l k]
      linear_combination hc1
    have hne : e ≠ 0 := fun h0 => ha0 (by simp [ha, h0, minkowskiPairing])
    have hv := minkowskiPairing_self_nonpos (v := b • u - a • w) hne hee.ge (by
      rw [minkowskiPairing_sub_left, minkowskiPairing_smul_left, minkowskiPairing_smul_left]
      ring)
    simp only [minkowskiPairing_sub_left, minkowskiPairing_sub_right, minkowskiPairing_smul_left,
      minkowskiPairing_smul_right, u, w, sheetVector_self,
      minkowskiPairing_comm (sheetVector Z) (sheetVector X)] at hv
    have hab : 0 < a * b := by
      by_contra hn
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) hpos.le
      nlinarith [sq_pos_of_ne_zero ha0]
    have habs : A * exp x * (A * exp z) = a * b := by
      rw [← hx, ← hz, ← abs_mul, abs_of_pos hab]
    have h1 : cosh (x - z) * (2 * (A * exp x * (A * exp z))) =
        (A * exp x) ^ 2 + (A * exp z) ^ 2 := by
      rw [cosh_eq, exp_sub, neg_sub, exp_sub]
      field_simp
    rw [← hx, ← hz, sq_abs, sq_abs, ← abs_mul, abs_of_pos hab] at h1
    nlinarith
  · -- an axis or a tube
    set s := 1 - minkowskiPairing k l ^ 2 with hs
    have hs0 : 0 < s := hAB ▸ by positivity
    set p := fun y => y + s⁻¹ • levelGradient k l y with hp
    have hpp : ∀ y z, minkowskiPairing (p y) (p z) =
        minkowskiPairing y z + (minkowskiPairing y k * minkowskiPairing z k +
          minkowskiPairing y l * minkowskiPairing z l + minkowskiPairing k l *
          (minkowskiPairing y k * minkowskiPairing z l +
            minkowskiPairing y l * minkowskiPairing z k)) / s := fun y z => by
      obtain ⟨e1, e2⟩ := levelGradient_pairing hk hl y
      simp only [hp, minkowskiPairing_add_left, minkowskiPairing_add_right,
        minkowskiPairing_smul_left, minkowskiPairing_smul_right,
        minkowskiPairing_comm (levelGradient k l y) z, pairing_levelGradient]
      simp only [e1, e2]
      field_simp
      rw [hs]
      ring
    have hσ : ∀ {y r}, minkowskiPairing y y = 1 →
        √(pairLevel k l y) = A * exp r - B * exp (-r) →
          minkowskiPairing (p y) (p y) = (A * exp r + B * exp (-r)) ^ 2 / s := fun {y r} h1 h2 => by
      have h3 : pairLevel k l y = (A * exp r - B * exp (-r)) ^ 2 := by
        rw [← h2, sq_sqrt (pairLevel_nonneg hc y)]
      rw [pairLevel] at h3
      rw [hpp, h1]
      field_simp
      have h4 : exp r * exp (-r) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      linear_combination h3 - hAB - 4 * A * B * h4
    have hX := hσ (sheetVector_self X) hx
    have hZ := hσ (sheetVector_self Z) hz
    have σx : 0 < A * exp x + B * exp (-x) := by positivity
    have σz : 0 < A * exp z + B * exp (-z) := by positivity
    have htime : 0 < minkowskiPairing (p u) (p u) := hX ▸ by positivity
    have hne : p u ≠ 0 := fun h0 => by simp [h0, minkowskiPairing] at htime
    have hv := minkowskiPairing_self_nonpos
      (v := p w - (minkowskiPairing (p u) (p w) / minkowskiPairing (p u) (p u)) • p u) hne htime.le
      (by
        rw [minkowskiPairing_sub_left, minkowskiPairing_smul_left, div_mul_cancel₀ _ htime.ne',
          minkowskiPairing_comm, sub_self])
    simp only [minkowskiPairing_sub_left, minkowskiPairing_sub_right, minkowskiPairing_smul_left,
      minkowskiPairing_smul_right, minkowskiPairing_comm (p w) (p u)] at hv
    field_simp at hv
    have hcs := abs_le.1 (abs_bilin_le hc u w)
    rw [hx, hz] at hcs
    set m := minkowskiPairing (p u) (p w) with hm
    have hprod : ((A * exp x + B * exp (-x)) * (A * exp z + B * exp (-z)) / s) ^ 2 ≤ m ^ 2 := by
      have : minkowskiPairing (p u) (p u) * minkowskiPairing (p w) (p w) ≤ m ^ 2 := by nlinarith
      rw [hX, hZ] at this
      refine le_of_eq_of_le ?_ this
      ring
    have hlt : (A * exp x - B * exp (-x)) * (A * exp z - B * exp (-z)) <
        (A * exp x + B * exp (-x)) * (A * exp z + B * exp (-z)) := by
      nlinarith [mul_pos (mul_pos hA hB') (mul_pos (exp_pos x) (exp_pos (-z))),
        mul_pos (mul_pos hA hB') (mul_pos (exp_pos z) (exp_pos (-x)))]
    have hm0 : (A * exp x + B * exp (-x)) * (A * exp z + B * exp (-z)) ≤ m * s := by
      rw [div_pow, div_le_iff₀ (by positivity), ← mul_pow] at hprod
      rcases le_total 0 (m * s) with h | h
      · exact (pow_le_pow_iff_left₀ (by positivity) h two_ne_zero).1 hprod
      · exfalso
        have h5 : (A * exp x + B * exp (-x)) * (A * exp z + B * exp (-z)) ≤ -(m * s) :=
          (pow_le_pow_iff_left₀ (by positivity) (by linarith) two_ne_zero).1
            (by rw [neg_sq]; exact hprod)
        rw [hm, hpp, add_mul (minkowskiPairing u w), div_mul_cancel₀ _ hs0.ne'] at h5
        linarith [hcs.1, mul_pos hpos hs0]
    rw [hm, hpp, add_mul (minkowskiPairing u w), div_mul_cancel₀ _ hs0.ne'] at hm0
    have h1 : cosh (x - z) * s =
        (A * exp x + B * exp (-x)) * (A * exp z + B * exp (-z)) -
          (A * exp x - B * exp (-x)) * (A * exp z - B * exp (-z)) := by
      rw [← hAB, cosh_eq, exp_sub, neg_sub, exp_sub, exp_neg, exp_neg]
      field_simp
      ring
    exact le_of_mul_le_mul_right (by linarith [hcs.2]) hs0

/-- **The geodesic orthogonal to the levels.** -/
theorem exists_level_point {X : UpperHalfSpace} {x y : ℝ}
    (hx : √(pairLevel k l (sheetVector X)) = A * exp x - B * exp (-x))
    (hpos : 0 < A * exp x - B * exp (-x)) (hy : 0 ≤ A * exp y - B * exp (-y)) :
    ∃ Y, √(pairLevel k l (sheetVector Y)) = A * exp y - B * exp (-y) ∧ dist X Y = |y - x| ∧
      (minkowskiPairing (sheetVector Y) k =
          (A * exp y - B * exp (-y)) / (A * exp x - B * exp (-x)) *
            minkowskiPairing (sheetVector X) k ∧
        minkowskiPairing (sheetVector Y) l =
          (A * exp y - B * exp (-y)) / (A * exp x - B * exp (-x)) *
            minkowskiPairing (sheetVector X) l) ∧
      ∀ v, minkowskiPairing k v = 0 → minkowskiPairing l v = 0 →
        minkowskiPairing (sheetVector Y) v =
          (A * exp y + B * exp (-y)) / (A * exp x + B * exp (-x)) *
            minkowskiPairing (sheetVector X) v := by
  set δ := A * exp x - B * exp (-x) with hδ
  set δ' := A * exp y - B * exp (-y) with hδ'
  set σ := A * exp x + B * exp (-x) with hσ
  set σ' := A * exp y + B * exp (-y) with hσ'
  set u := sheetVector X with hu
  set s := 1 - minkowskiPairing k l ^ 2 with hs
  have σ0 : 0 < σ := by positivity
  have σ0' : 0 < σ' := by positivity
  have hq : pairLevel k l u = δ ^ 2 := by rw [← hx, sq_sqrt (pairLevel_nonneg hc u)]
  have hσs : σ ^ 2 = δ ^ 2 + s := by
    rw [hσ, hδ, ← hAB, exp_neg]; field_simp; ring
  have hσs' : σ' ^ 2 = δ' ^ 2 + s := by
    rw [hσ', hδ', ← hAB, exp_neg]; field_simp; ring
  set lam := δ' / δ with hlam
  set α := σ' / σ with hα
  have hl0 : 0 ≤ lam := div_nonneg hy hpos.le
  have hα0 : 0 < α := by positivity
  have hsum : 0 < α + lam := by linarith
  have hc' : cosh (y - x) * (α + lam) = 1 + α * lam := by
    rw [hα, hlam, cosh_eq, exp_sub, neg_sub, exp_sub]
    field_simp
    rw [hσ, hσ', hδ, hδ', exp_neg, exp_neg]
    field_simp
    ring
  clear_value δ δ' σ σ'
  set β := (1 - lam ^ 2) / (σ ^ 2 * (α + lam)) with hβ
  have hβ1 : β * (α + lam) = (1 - lam ^ 2) / σ ^ 2 := by
    rw [hβ]
    field_simp
  have hαβ : α = lam + β * s := by
    refine mul_right_cancel₀ hsum.ne' ?_
    rw [add_mul lam (β * s), mul_right_comm β s, hβ1, hα, hlam]
    field_simp
    linear_combination δ ^ 2 * hσs' - δ' ^ 2 * hσs
  have he : α ^ 2 + δ ^ 2 * (β * (α + lam)) = 1 := by
    rw [hβ1, hα, hlam]
    field_simp
    linear_combination hσs' - hσs
  clear_value β α lam
  obtain ⟨g1, g2⟩ := levelGradient_pairing hk hl u
  have hgu : minkowskiPairing u (levelGradient k l u) = δ ^ 2 := by
    rw [pairing_levelGradient, ← hq, pairLevel]; ring
  have hgg : minkowskiPairing (levelGradient k l u) (levelGradient k l u) = -s * δ ^ 2 := by
    rw [pairing_levelGradient, g1, g2, ← hq, pairLevel]; ring
  have hnorm : minkowskiPairing (α • u + β • levelGradient k l u)
      (α • u + β • levelGradient k l u) = 1 := by
    simp only [minkowskiPairing_add_left, minkowskiPairing_add_right, minkowskiPairing_smul_left,
      minkowskiPairing_smul_right, minkowskiPairing_comm (levelGradient k l u) u, hgu, hgg]
    rw [hu, sheetVector_self]
    linear_combination he + β * δ ^ 2 * hαβ
  have hcosh : minkowskiPairing u (α • u + β • levelGradient k l u) = cosh (y - x) := by
    rw [minkowskiPairing_add_right, minkowskiPairing_smul_right, minkowskiPairing_smul_right, hgu,
      hu, sheetVector_self]
    refine mul_right_cancel₀ hsum.ne' ?_
    linear_combination he - hc'
  obtain ⟨Y, hY⟩ := exists_sheetVector_eq hnorm ((minkowskiPairing_pos_iff
    (by rw [sheetVector_self]; norm_num) (by rw [hnorm]; norm_num) (sheetVector_zero_pos X)).1
    (by rw [hcosh]; exact cosh_pos _))
  have hk' : minkowskiPairing (sheetVector Y) k = lam * minkowskiPairing u k := by
    rw [hY, minkowskiPairing_add_left, minkowskiPairing_smul_left, minkowskiPairing_smul_left, g1]
    linear_combination minkowskiPairing u k * hαβ
  have hl' : minkowskiPairing (sheetVector Y) l = lam * minkowskiPairing u l := by
    rw [hY, minkowskiPairing_add_left, minkowskiPairing_smul_left, minkowskiPairing_smul_left, g2]
    linear_combination minkowskiPairing u l * hαβ
  refine ⟨Y, ?_, ?_, ⟨hk', hl'⟩, fun v hv hv' => ?_⟩
  · have : pairLevel k l (sheetVector Y) = δ' ^ 2 := by
      have hq' := hq
      simp only [pairLevel] at hq' ⊢
      rw [hk', hl', hlam]
      field_simp
      linear_combination δ' ^ 2 * hq'
    rw [this, sqrt_sq hy]
  · have := cosh_dist_eq_pairing X Y
    rw [hY, ← hu, hcosh, ← cosh_abs (y - x)] at this
    exact cosh_strictMonoOn.injOn (Set.mem_Ici.2 dist_nonneg) (Set.mem_Ici.2 (abs_nonneg _)) this
  · rw [hY, minkowskiPairing_add_left, minkowskiPairing_smul_left, minkowskiPairing_smul_left,
      levelGradient, minkowskiPairing_add_left, minkowskiPairing_smul_left,
      minkowskiPairing_smul_left, hv, hv', mul_zero, mul_zero, add_zero, mul_zero, add_zero]

/-- The points of level at most `0`: the axis, the tube or the horoball. -/
theorem le_dist_of_level_le (hkl : k + l ≠ 0) (hc1 : -1 < minkowskiPairing k l)
    {X Z : UpperHalfSpace} {x : ℝ}
    (hx : √(pairLevel k l (sheetVector X)) = A * exp x - B * exp (-x))
    (hZ : √(pairLevel k l (sheetVector Z)) ≤ A - B) : x ≤ dist X Z := by
  obtain ⟨z, hz⟩ := exists_profile_eq hA hB (t := √(pairLevel k l (sheetVector Z))) (by
    rcases (sqrt_nonneg (pairLevel k l (sheetVector Z))).eq_or_lt' with h | h
    · refine Or.inr ⟨h, hB.lt_of_ne fun hB0 => ?_⟩
      have hc2 : minkowskiPairing k l = 1 := by
        nlinarith [(abs_le.1 hc).2]
      rw [sqrt_eq_zero (pairLevel_nonneg hc _), pairLevel, hc2] at h
      have h2 : minkowskiPairing (k + l) (sheetVector Z) = 0 := by
        rw [minkowskiPairing_comm, minkowskiPairing_add_right]
        nlinarith
      have := minkowskiPairing_self_neg hkl (by rw [sheetVector_self]; norm_num) h2
      simp only [minkowskiPairing_add_left, minkowskiPairing_add_right, hk, hl,
        minkowskiPairing_comm l k, hc2] at this
      norm_num at this
    · exact Or.inl h)
  have hz0 : z ≤ 0 := not_lt.1 fun h => by
    have := profile_lt_profile hA hB h
    simp only [neg_zero, exp_zero, mul_one] at this
    linarith
  rcases le_total x 0 with h | h
  · exact h.trans dist_nonneg
  have := cosh_sub_le_pairing hk hl hc hA hB hAB hx hz.symm
  rw [cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg (by linarith : 0 ≤ x - z)] at this
  linarith

/-- **The distance to the end and the radial segments.** -/
theorem exists_radial_pair (hBA : B ≤ A) (hkl : k + l ≠ 0) (hc1 : -1 < minkowskiPairing k l)
    {X : UpperHalfSpace} (hX : A - B < √(pairLevel k l (sheetVector X))) :
    ∃ x, 0 < x ∧ √(pairLevel k l (sheetVector X)) = A * exp x - B * exp (-x) ∧
      infDist X {Y | √(pairLevel k l (sheetVector Y)) ≤ A - B} = x ∧
      ∃ Z, √(pairLevel k l (sheetVector Z)) = A - B ∧ dist X Z = x ∧
        ∀ y, x ≤ y → ∃ W, √(pairLevel k l (sheetVector W)) = A * exp y - B * exp (-y) ∧
          infDist W {Y | √(pairLevel k l (sheetVector Y)) ≤ A - B} = y ∧
          dist Z W = y ∧ dist X W = y - x ∧
          ∃ lam μ, 0 ≤ lam ∧ 0 < μ ∧
            minkowskiPairing (sheetVector W) k = lam * minkowskiPairing (sheetVector X) k ∧
            minkowskiPairing (sheetVector W) l = lam * minkowskiPairing (sheetVector X) l ∧
            ∀ v, minkowskiPairing k v = 0 → minkowskiPairing l v = 0 →
              minkowskiPairing (sheetVector W) v = μ * minkowskiPairing (sheetVector X) v := by
  have hAB0 : 0 ≤ A - B := sub_nonneg.2 hBA
  obtain ⟨x, hx⟩ := exists_profile_eq hA hB (Or.inl (hAB0.trans_lt hX))
  have hx0 : 0 < x := not_le.1 fun h => by
    rcases h.eq_or_lt with rfl | h
    · simp at hx; linarith
    · have := profile_lt_profile hA hB h
      simp at this; linarith
  have hpos : 0 < A * exp x - B * exp (-x) := hx.symm ▸ hAB0.trans_lt hX
  have h0 : 0 ≤ A * exp 0 - B * exp (-0) := by simpa using hAB0
  obtain ⟨Z, hZ, hXZ, -, -⟩ := exists_level_point hk hl hc hA hB hAB (y := 0) hx.symm hpos h0
  rw [zero_sub, abs_neg, abs_of_pos hx0] at hXZ
  simp only [neg_zero, exp_zero, mul_one] at hZ
  set G := {Y | √(pairLevel k l (sheetVector Y)) ≤ A - B} with hG
  have hinf : ∀ {W w}, √(pairLevel k l (sheetVector W)) = A * exp w - B * exp (-w) →
      dist W Z ≤ w → infDist W G = w := fun {W w} hW hd => by
    refine le_antisymm ((infDist_le_dist_of_mem (x := W) (show Z ∈ G from hZ.le)).trans hd) ?_
    exact (le_infDist ⟨Z, hZ.le⟩).2 fun Z' hZ' =>
      le_dist_of_level_le hk hl hc hA hB hAB hkl hc1 hW hZ'
  refine ⟨x, hx0, hx.symm, hinf hx.symm hXZ.le, Z, hZ, hXZ, fun y hy => ?_⟩
  have hy' : 0 ≤ A * exp y - B * exp (-y) := by
    rcases hy.eq_or_lt with rfl | h
    · exact hpos.le
    · exact (hpos.trans (profile_lt_profile hA hB h)).le
  obtain ⟨W, hW, hXW, ⟨hWk, hWl⟩, hWv⟩ :=
    exists_level_point hk hl hc hA hB hAB hx.symm hpos hy'
  rw [abs_of_nonneg (by linarith)] at hXW
  have hle : dist W Z ≤ y := (dist_triangle_left W Z X).trans (by rw [hXW, hXZ]; linarith)
  have hge := le_dist_of_level_le hk hl hc hA hB hAB hkl hc1 hW hZ.le
  refine ⟨W, hW, hinf hW hle, by rw [dist_comm]; exact le_antisymm hle hge, hXW, _, _,
    div_nonneg hy' hpos.le, by positivity, hWk, hWl, hWv⟩

end Turnover

end Hyperbolic
