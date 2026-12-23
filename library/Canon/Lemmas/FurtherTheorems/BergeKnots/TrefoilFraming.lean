/-
The framing of the trefoil by the surface of genus two that carries it.
-/
import Canon.Lemmas.FloerLinks.Greene.Sporadic.Framing
import Canon.Lemmas.Knot.DoublyPrimitiveTorusKnot

/-!
# The surface framing of the trefoil

The trefoil `Manifold3.TunnelOne.bridgeKnot` lies on the common surface of the two sides of the
splitting of genus two.  The two sides go to the plane without the points `0` and `1`; there the
trefoil crosses the real line at the multiples of `π / 3` and of `π / 2`, so its windings around
the two points are known, and with them the linking of the trefoil with its push-off, which is `5`.

## Main results

* `hasWinding_of_crossings`: the winding of a closed curve from its crossings of the real line.
* `hasLinking_bridgeKnot`: the surface framing of the trefoil is `5`.
-/

open Set Manifold3 Manifold3.TunnelOne Surface Surface.PointPush FloerLinks.Greene
open scoped Manifold Real

noncomputable section

namespace FurtherTheorems.BergeKnots

open FloerLinks.Greene.SolidTorusBraid FloerLinks.Greene.Sporadic

/-- The winding of a closed curve on the circle whose height has the sign of `sin (n t)` is known
from the ends `± 1` at which it crosses the real line. -/
theorem hasWinding_of_crossings {f : ℝ → Circle} (hf : Continuous f) (hper : f (2 * π) = f 0)
    {n : ℕ} (hn : 0 < n)
    (him : ∀ t, ∃ κ : ℝ, 0 ≤ κ ∧ (f t : ℂ).im = κ * Real.sin (n * t)) {e : ℕ → ℤ}
    (he : ∀ j ≤ 2 * n, Real.arccos (f (j * π / n) : ℂ).re = e j * π) {d : ℤ}
    (hd : ∑ j ∈ Finset.range (2 * n), (-1) ^ j * (e (j + 1) - e j) = 2 * d) :
    HasWinding f d := by
  obtain ⟨N, l, hl, hle, hl2⟩ := exists_hasWinding hf hper
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have step : ∀ j < 2 * n, l ((j + 1 : ℕ) * π / n) - l (j * π / n) =
      ((-1) ^ j * (e (j + 1) - e j) : ℤ) * π := fun j hj => by
    rw [lift_sub_of_im_sign hf hl hle (σ := (-1) ^ j) (neg_one_pow_eq_or ℝ j) (by gcongr; simp)
      fun t ht => ?_, he _ (by omega), he j hj.le]
    · push_cast
      ring
    · obtain ⟨κ, hκ, hi⟩ := him t
      obtain ⟨h1, h2⟩ := ht
      rw [div_le_iff₀ hn'] at h1
      rw [le_div_iff₀ hn'] at h2
      push_cast at h2
      have hs : 0 ≤ Real.sin (n * t - j * π) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_sub_nat_mul_pi] at hs
      rw [hi]
      nlinarith [mul_nonneg hκ hs]
  have h := Finset.sum_range_sub (fun j : ℕ => l (j * π / n)) (2 * n)
  rw [Finset.sum_congr rfl fun j hj => step j (Finset.mem_range.1 hj), ← Finset.sum_mul,
    ← Int.cast_sum, hd] at h
  have e2 : ((2 * n : ℕ) : ℝ) * π / n = 2 * π := by push_cast; field_simp
  simp only [e2, Nat.cast_zero, zero_mul, zero_div, hl2] at h
  have hN : (N : ℝ) = d := by
    push_cast at h
    have := Real.pi_pos
    nlinarith
  exact ⟨l, hl, hle, by rw [hl2, hN]⟩

/-- The winding of a closed curve of the plane without two points around one of them, from the
sides on which it passes when it crosses the real line. -/
theorem hasWinding_puncturePhase_of_crossings (i : Fin 2) {z : C(ℝ, ↥twicePuncturedPlane)}
    (hz : z (2 * π) = z 0) {n : ℕ} (hn : 0 < n)
    (him : ∀ t, ∃ κ : ℝ, 0 ≤ κ ∧ (z t : ℂ).im = κ * Real.sin (n * t)) {e : ℕ → ℤ}
    (he : ∀ j ≤ 2 * n, e j = 0 ∧ (i : ℝ) < (z (j * π / n) : ℂ).re ∨
      e j = 1 ∧ (z (j * π / n) : ℂ).re < (i : ℝ)) {d : ℤ}
    (hd : ∑ j ∈ Finset.range (2 * n), (-1) ^ j * (e (j + 1) - e j) = 2 * d) :
    HasWinding (fun t => puncturePhase i (z t)) d := by
  have hval : ∀ t, (puncturePhase i (z t) : ℂ) =
      ((‖(z t : ℂ) - puncture i‖⁻¹ : ℝ) : ℂ) * ((z t : ℂ) - puncture i) := fun t => by
    push_cast
    rfl
  have hpi : puncture i = ((i : ℝ) : ℂ) := by simp [puncture]
  refine hasWinding_of_crossings (by fun_prop) (congrArg (puncturePhase i) hz) hn (fun t => ?_)
    (e := e) (fun j hj => ?_) hd
  · obtain ⟨κ, hκ, h⟩ := him t
    refine ⟨‖(z t : ℂ) - puncture i‖⁻¹ * κ, by positivity, ?_⟩
    rw [hval, Complex.im_ofReal_mul, Complex.sub_im, hpi, Complex.ofReal_im, sub_zero, h,
      mul_assoc]
  · have h0 : (z (j * π / n) : ℂ) - puncture i = (((z (j * π / n) : ℂ).re - i : ℝ) : ℂ) := by
      obtain ⟨κ, -, h⟩ := him (j * π / n)
      rw [show (n : ℝ) * (j * π / n) = j * π by field_simp, Real.sin_nat_mul_pi, mul_zero] at h
      apply Complex.ext <;> simp [hpi, h]
    rw [hval, h0, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]
    rcases he j hj with ⟨hj, h⟩ | ⟨hj, h⟩ <;> rw [hj]
    · rw [abs_of_pos (sub_pos.2 h), inv_mul_cancel₀ (sub_pos.2 h).ne', Real.arccos_one]
      simp
    · rw [abs_of_neg (sub_neg.2 h), ← neg_inv, neg_mul, inv_mul_cancel₀ (sub_neg.2 h).ne,
        Real.arccos_neg_one]
      simp

/-- The trefoil as a curve of the second side. -/
def outerTrefoil : C(ℝ, ↥sideTwo) :=
  ⟨fun t => ⟨bridgeKnot 0 t, (bridgeKnot_mem t).2⟩,
    (bridgeKnot.contMDiff 0).continuous.subtype_mk _⟩

/-- The trefoil as a curve of the first side. -/
def innerTrefoil : C(ℝ, ↥sideOne) :=
  ⟨fun t => ⟨bridgeKnot 0 t, (bridgeKnot_mem t).1⟩,
    (bridgeKnot.contMDiff 0).continuous.subtype_mk _⟩

/-- The trefoil closes up after one period. -/
theorem bridgeKnot_two_pi : bridgeKnot 0 (2 * π) = bridgeKnot 0 0 := by
  rw [← bridgeKnot.periodic 0 0, zero_add]

/-- On the second side the trefoil winds twice around `0` and once around `1`. -/
theorem hasWinding_outerTrefoil (i : Fin 2) :
    HasWinding (fun t => puncturePhase i (outerMap (outerTrefoil t))) (2 - i) := by
  have hval := fun t => outerMap_bridgeKnot t (bridgeKnot_mem t).2
  refine hasWinding_puncturePhase_of_crossings i (z := outerMap.comp outerTrefoil) (n := 2)
    (congrArg outerMap (Subtype.ext bridgeKnot_two_pi)) two_pos (fun t => ?_)
    (e := fun j => if j % 2 = 1 then 1 else if j = 2 then 0 else i) (fun j hj => ?_) ?_
  · refine ⟨_, (outerScale_spec t).1.le, ?_⟩
    refine (congrArg Complex.im (hval t)).trans ?_
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Nat.cast_ofNat]
  · set t : ℝ := j * π / (2 : ℕ) with ht
    have hre : ((outerMap.comp outerTrefoil) t : ℂ).re =
        (1 + (bridgeKnot 0 t).1 1 * side) * Real.cos (j * π) := by
      refine (congrArg Complex.re (hval t)).trans ?_
      rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, ht]
      congr 2
      push_cast
      ring
    rw [hre, Real.cos_nat_mul_pi]
    obtain ⟨h0, h1, h2⟩ := outerScale_spec t
    have h3 : ∀ m : ℕ, j = 2 * m → Real.cos (3 * t) = (-1) ^ m := fun m hm => by
      rw [ht, hm, show 3 * (((2 * m : ℕ) : ℝ) * π / (2 : ℕ)) = ((3 * m : ℕ) : ℝ) * π by
        push_cast; ring, Real.cos_nat_mul_pi, pow_mul]
      norm_num
    have hi : (i : ℝ) = 0 ∧ (i : ℤ) = 0 ∨ (i : ℝ) = 1 ∧ (i : ℤ) = 1 := by fin_cases i <;> simp
    interval_cases j
    · have := h1 (by simpa using h3 0 rfl)
      rcases hi with ⟨hi, hi'⟩ | ⟨hi, hi'⟩ <;> rw [hi, this] <;> norm_num [hi']
    · refine Or.inr ⟨rfl, ?_⟩
      rcases hi with ⟨hi, -⟩ | ⟨hi, -⟩ <;> rw [hi] <;> linarith
    · refine Or.inl ⟨rfl, ?_⟩
      have := h2 (by simpa using h3 1 rfl)
      rcases hi with ⟨hi, -⟩ | ⟨hi, -⟩ <;> rw [hi] <;> linarith
    · refine Or.inr ⟨rfl, ?_⟩
      rcases hi with ⟨hi, -⟩ | ⟨hi, -⟩ <;> rw [hi] <;> linarith
    · have := h1 (by simpa using h3 2 rfl)
      rcases hi with ⟨hi, hi'⟩ | ⟨hi, hi'⟩ <;> rw [hi, this] <;> norm_num [hi']
  · fin_cases i <;> simp [Finset.sum_range_succ]

/-- On the first side the trefoil winds `-3` times around `0` and `-2` times around `1`. -/
theorem hasWinding_innerTrefoil (i : Fin 2) :
    HasWinding (fun t => sidePhase i (innerTrefoil t)) (i - 3) := by
  refine hasWinding_puncturePhase_of_crossings i (z := sideOneMap.comp innerTrefoil) (n := 3)
    (congrArg sideOneMap (Subtype.ext bridgeKnot_two_pi)) three_pos
    (fun t => ?_) (e := fun j => if j % 2 = 0 then 1 else if j = 3 then i else 0)
    (fun j hj => ?_) ?_
  · obtain ⟨e0, -, -, -⟩ := bridgeKnot_coords t
    refine ⟨(√((bridgeVector t).1 ^ 2 + (bridgeVector t).2 ^ 2 + 1))⁻¹ * √(bridgeHeightSq t),
      by positivity, e0.trans ?_⟩
    rw [bridgeVector]
    push_cast
    ring
  · set t : ℝ := j * π / (3 : ℕ) with ht
    obtain ⟨-, e1, -, -⟩ := bridgeKnot_coords t
    have hre : ((sideOneMap.comp innerTrefoil) t : ℂ).re =
        bendReal (1 / 2 + (bridgeKnot 0 t).1 1) := rfl
    rw [hre, e1]
    have hi : (i : ℝ) = 0 ∧ (i : ℤ) = 0 ∨ (i : ℝ) = 1 ∧ (i : ℤ) = 1 := by fin_cases i <;> simp
    obtain ⟨-, b0, b1, b2, b3⟩ := bendReal_spec
    obtain ⟨s1, s2, -⟩ := side_spec
    have hs : (√(2 : ℝ))⁻¹ = side := by rw [side, ← Real.sqrt_div_self]
    -- the trefoil passes left of both points
    have left : Real.cos (3 * t) = 1 → bendReal (1 / 2 +
        (√((bridgeVector t).1 ^ 2 + (bridgeVector t).2 ^ 2 + 1))⁻¹ * (bridgeVector t).2) < 0 :=
      fun h => b2 _ (by
        rw [bridgeVector_inner h]
        norm_num [hs]
        linarith)
    -- the trefoil passes right of both points
    have right : Real.cos t = 1 / 2 → 1 < bendReal (1 / 2 +
        (√((bridgeVector t).1 ^ 2 + (bridgeVector t).2 ^ 2 + 1))⁻¹ * (bridgeVector t).2) :=
      fun h => b3 _ (by
        rw [bridgeVector_rim.1 h]
        norm_num [hs]
        linarith)
    have h3 : ∀ m : ℕ, j = 2 * m → Real.cos (3 * t) = 1 := fun m hm => by
      rw [ht, hm, show 3 * (((2 * m : ℕ) : ℝ) * π / (3 : ℕ)) = m * (2 * π) by push_cast; ring,
        Real.cos_nat_mul_two_pi]
    interval_cases j
    · exact Or.inr ⟨rfl, (left (h3 0 rfl)).trans_le (by positivity)⟩
    · refine Or.inl ⟨rfl, lt_of_le_of_lt ?_ (right ?_)⟩
      · rcases hi with ⟨hi, -⟩ | ⟨hi, -⟩ <;> rw [hi]
        exact zero_le_one
      · rw [ht, ← Real.cos_pi_div_three]
        norm_num
    · exact Or.inr ⟨rfl, (left (h3 1 rfl)).trans_le (by positivity)⟩
    · -- between the points
      obtain ⟨-, y0, y1⟩ := (bridgeVector_rim (t := t)).2 (by rw [ht]; norm_num)
      set N := (√((bridgeVector t).1 ^ 2 + (bridgeVector t).2 ^ 2 + 1))⁻¹
      have hN : 0 < N := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
      have hN1 : N ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith))
      have hlo : 0 < 1 / 2 + N * (bridgeVector t).2 := by positivity
      have hhi : 1 / 2 + N * (bridgeVector t).2 < 1 := by nlinarith
      have b4 := bendReal_bounds (r := 1 / 2 + N * (bridgeVector t).2)
      rcases hi with ⟨hi, hi'⟩ | ⟨hi, hi'⟩
      · exact Or.inl ⟨by simp [hi'], hi ▸ (b4.2.1 hlo.le).lt_of_ne'
          fun h => hlo.ne' ((b0 _).1 h)⟩
      · exact Or.inr ⟨by simp [hi'], hi ▸ (b4.2.2 hhi.le).lt_of_ne
          fun h => hhi.ne ((b1 _).1 h)⟩
    · exact Or.inr ⟨rfl, (left (h3 2 rfl)).trans_le (by positivity)⟩
    · refine Or.inl ⟨rfl, lt_of_le_of_lt ?_ (right ?_)⟩
      · rcases hi with ⟨hi, -⟩ | ⟨hi, -⟩ <;> rw [hi]
        exact zero_le_one
      · rw [ht, show ((5 : ℕ) : ℝ) * π / (3 : ℕ) = -(π / 3) + 2 * π by push_cast; ring,
          Real.cos_add_two_pi, Real.cos_neg, Real.cos_pi_div_three]
    · exact Or.inr ⟨rfl, (left (h3 3 rfl)).trans_le (by positivity)⟩
  · fin_cases i <;> simp [Finset.sum_range_succ]

/-- **The surface framing of the trefoil is `5`.** -/
theorem hasLinking_bridgeKnot {U : Knot.Tube bridgeKnot}
    (hU : U.PreservesOrientation (Manifold.sphereOrientation 3))
    (hUs : IsSurfaceTube sideOne sideTwo U) :
    HasLinking bridgeKnot (fun t => U 0 (t, -Complex.I)) 5 := by
  have hper : outerTrefoil (2 * π) = outerTrefoil 0 := Subtype.ext bridgeKnot_two_pi
  have h0 := hasWinding_lineAngle_of_outer hper (hasWinding_outerTrefoil 0)
  have h1 := hasWinding_roundAngle_of_outer hper (hasWinding_outerTrefoil 1)
  have h2 := hasWinding_innerTrefoil 0
  have h3 := hasWinding_innerTrefoil 1
  simp only [outerTrefoil, innerTrefoil, ContinuousMap.coe_mk] at h0 h1 h2 h3
  have h := hasLinking_pushOff_of_windings bridgeKnot_mem h2 h3 h0 h1 hU hUs
  exact h

end FurtherTheorems.BergeKnots
