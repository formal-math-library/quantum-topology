/-
Symmetries that turn discs about.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TurnedLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NeckLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.NearMoved

/-!
# Discs that hang at punctures, and their symmetries

A disc that hangs at a puncture of another one is seen there after affine maps.  If it hangs by a
finite puncture `x` of its own, then it is seen after the turn that carries infinity to `x`, and the
symmetries for the turned disc are nearly affine.

## Main definitions

* `KnotContact.Gluing.turn x`: the turn.

## Main results

* `KnotContact.Gluing.exists_move_turned`: a disc turned about, in affine coordinates.
* `KnotContact.Gluing.exists_smul_turned`: symmetries for a disc turned about.
* `KnotContact.Gluing.tendsto_coordinates`, `KnotContact.Gluing.tendsto_inv_mul_smul`: the
  coordinates of a disc that hangs at a puncture.
-/

open Set Filter Topology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace KnotContact.Gluing

open Compactness (exists_affine_of_eventually_lt)

/-- The Möbius transformation that carries infinity to `x` and the origin to infinity. -/
def turn (x : ℝ) : SL(2, ℝ) :=
  ⟨!![x, -1; 1, 0], by simp⟩

theorem coe_turn_smul (x : ℝ) (z : ℍ) : ((turn x • z : ℍ) : ℂ) = x - (z : ℂ)⁻¹ := by
  rw [coe_specialLinearGroup_apply]
  simp [turn, z.ne_zero, neg_div, add_div, sub_eq_add_neg]

/-- The imaginary part of the image of a point. -/
theorem im_smul_mul_norm_sq (g : SL(2, ℝ)) (z : ℍ) :
    (g • z).im * ‖(g 1 0 * z + g 1 1 : ℂ)‖ ^ 2 = z.im := by
  have h : (g • z).im = z.im / ‖(g 1 0 * z + g 1 1 : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have h1 := im_smul_eq_div_normSq (g : GL (Fin 2) ℝ) z
    rw [show (g : GL (Fin 2) ℝ) • z = g • z from rfl] at h1
    simpa [denom] using h1
  have h1 : (g • z).im ≠ 0 := (g • z).im_pos.ne'
  rw [h] at h1 ⊢
  exact div_mul_cancel₀ _ (div_ne_zero_iff.1 h1).2

/-- **Discs that are turned about.**  Möbius transformations that carry the plane to a real point,
with inverses that carry it to `x`, are nearly affine after the turn that carries infinity to
`x`. -/
theorem exists_affine_mul_turn {h : ℕ → SL(2, ℝ)} {x : ℝ}
    (hx : Tendsto (fun m => (((h m)⁻¹ • I : ℍ) : ℂ)) atTop (𝓝 x))
    (hy : Tendsto (fun m => (h m • I : ℍ).im) atTop (𝓝 0)) :
    ∃ k : ℕ → SL(2, ℝ), (∀ m, k m 1 0 = 0) ∧
      Tendsto (fun m => (h m * turn x)⁻¹ * k m) atTop (𝓝 1) := by
  refine exists_affine_of_eventually_lt fun M => ?_
  have h0 : Tendsto (fun m => ‖(((h m)⁻¹ • I : ℍ) : ℂ) - x‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hx
  have h1 : Tendsto (fun m => ‖(h m 1 0 * ((h m)⁻¹ • I : ℍ) + h m 1 1 : ℂ)‖) atTop (𝓝 0) := by
    have h2 := ((Complex.continuous_im.tendsto _).comp hx).sqrt
    rw [Complex.ofReal_im, Real.sqrt_zero] at h2
    refine h2.congr fun m => ?_
    have h3 := im_smul_mul_norm_sq (h m) ((h m)⁻¹ • I)
    rw [smul_inv_smul, I_im, one_mul] at h3
    exact (congrArg Real.sqrt h3.symm).trans (Real.sqrt_sq (norm_nonneg _))
  have h2 := (h1.add h0).const_mul |M|
  rw [add_zero, mul_zero] at h2
  have h4 : 0 < ((‖(Complex.I - x : ℂ)‖ + 2) ^ 2)⁻¹ := by positivity
  filter_upwards [h0.eventually_lt_const one_pos, h1.eventually_lt_const one_pos,
    h2.eventually_lt_const one_pos, hy.eventually_lt_const h4] with m h0 h1 h2 h4
  set z : ℂ := (((h m)⁻¹ • I : ℍ) : ℂ)
  set c := h m 1 0 with hc
  set d := h m 1 1 with hd
  have hc1 : 1 < |c| := by
    by_contra! hc
    have h5 := im_smul_mul_norm_sq (h m) I
    have h6 : ‖(c * Complex.I + d : ℂ)‖ < ‖(Complex.I - x : ℂ)‖ + 2 := by
      calc ‖(c * Complex.I + d : ℂ)‖ = ‖(c * (Complex.I - x) - c * (z - x) + (c * z + d) : ℂ)‖ := by
            congr 1; ring
        _ ≤ ‖(c * (Complex.I - x) : ℂ)‖ + ‖(c * (z - x) : ℂ)‖ + ‖(c * z + d : ℂ)‖ :=
            (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
        _ < _ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          nlinarith [norm_nonneg (Complex.I - x : ℂ), norm_nonneg (z - x), abs_nonneg c]
    rw [I_im, coe_I] at h5
    have h7 : ‖(c * Complex.I + d : ℂ)‖ ^ 2 < (‖(Complex.I - x : ℂ)‖ + 2) ^ 2 :=
      pow_lt_pow_left₀ h6 (norm_nonneg _) two_ne_zero
    have h8 : (h m • I : ℍ).im * (‖(Complex.I - x : ℂ)‖ + 2) ^ 2 < 1 := by
      rwa [← lt_div_iff₀ (by positivity), one_div]
    have h9 := mul_lt_mul_of_pos_left h7 (h m • I : ℍ).im_pos
    linarith
  have e1 : (h m * turn x) 1 0 = c * x + d := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ← hc, ← hd]
    simp [turn]
  have e2 : (h m * turn x) 1 1 = -c := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ← hc, ← hd]
    simp [turn]
  rw [e1, e2, abs_neg]
  have h5 : |c * x + d| ≤ |c| * (‖(c * z + d : ℂ)‖ + ‖z - x‖) := by
    have h6 : |c * x + d| = ‖((c * z + d) - c * (z - x) : ℂ)‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      congr 1
      push_cast
      ring
    rw [h6, mul_add]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact le_mul_of_one_le_left (norm_nonneg _) hc1.le
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc M * |c * x + d| ≤ |M| * (|c| * (‖(c * z + d : ℂ)‖ + ‖z - x‖)) :=
        mul_le_mul (le_abs_self M) h5 (abs_nonneg _) (abs_nonneg _)
    _ = |c| * (|M| * (‖(c * z + d : ℂ)‖ + ‖z - x‖)) := by ring
    _ < |c| := mul_lt_of_lt_one_right (one_pos.trans hc1) h2


/-- Möbius transformations that carry the plane to a real point carry all points there. -/
theorem tendsto_smul_boundary_of_tendsto {g : ℕ → SL(2, ℝ)} {z : ℕ → ℍ} {z₀ : ℍ} {y : ℝ}
    (hg : Tendsto (fun m => ((g m • I : ℍ) : ℂ)) atTop (𝓝 y)) (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun m => ((g m • z m : ℍ) : ℂ)) atTop (𝓝 y) := by
  have h1 := ((Complex.continuous_im.tendsto _).comp hg).mul
    ((Real.continuous_exp.tendsto _).comp (hz.dist (tendsto_const_nhds (x := I))) |>.sub_const 1)
  rw [Complex.ofReal_im, zero_mul] at h1
  refine hg.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) h1)
  have h2 := dist_coe_le (g m • z m) (g m • I)
  rwa [dist_smul, dist_comm] at h2

/-- **Discs that are turned about, in affine coordinates.** -/
theorem exists_move_turned {v : ℕ → HalfMap} {g h k : ℕ → SL(2, ℝ)} {s : ℕ → ℝ} {W W' : HalfMap}
    {x y : ℝ} (hgk : Tendsto (fun m => (g m)⁻¹ * k m) atTop (𝓝 1))
    (hx : Tendsto (fun m => (((h m)⁻¹ • I : ℍ) : ℂ)) atTop (𝓝 x))
    (hy : Tendsto (fun m => ((h m • I : ℍ) : ℂ)) atTop (𝓝 y))
    (hW : Tendsto (fun m => (v m).move (g m * h m) (s m)) atTop (𝓝 W))
    (hW' : HalfMap.move (turn x) 1 W = W') :
    ∃ k' : ℕ → SL(2, ℝ), (∀ m, k' m 1 0 = 0) ∧
      Tendsto (fun m => ((k' m • I : ℍ) : ℂ)) atTop (𝓝 y) ∧
        Tendsto (fun m => (v m).move (k m * k' m) (s m)) atTop (𝓝 W') := by
  have hβ : Tendsto (fun m => (k m)⁻¹ * g m) atTop (𝓝 1) := by simpa using hgk.inv
  have h1 : Tendsto (fun m => ((((k m)⁻¹ * g m * h m) • I : ℍ) : ℂ)) atTop (𝓝 y) := by
    simpa using tendsto_smul_boundary hy hβ (tendsto_const_nhds (x := 1))
  have h2 : Tendsto (fun m => ((((k m)⁻¹ * g m * h m)⁻¹ • I : ℍ) : ℂ)) atTop (𝓝 x) := by
    simpa [mul_assoc] using tendsto_smul_boundary hx (tendsto_const_nhds (x := 1)) hgk
  obtain ⟨k', hk', hγ⟩ := exists_affine_mul_turn h2
    ((Complex.continuous_im.tendsto _).comp h1)
  refine ⟨k', hk', ?_, ?_⟩
  · have h3 : Tendsto (fun m => turn x • (((k m)⁻¹ * g m * h m * turn x)⁻¹ * k' m) • I) atTop
        (𝓝 (turn x • (1 : SL(2, ℝ)) • I)) := (hγ.smul_const I).const_smul (turn x)
    refine (tendsto_smul_boundary_of_tendsto h1 h3).congr fun m => ?_
    rw [← mul_smul, ← mul_smul]
    congr 2
    group
  · have h3 := ((HalfMap.continuous_move (turn x) 1).tendsto W).comp hW
    rw [hW'] at h3
    have h4 := tendsto_move_mul (g := fun m => g m * h m * turn x) (s := s) (U := v) (h3.congr
      fun m => by rw [Function.comp_apply, HalfMap.move_move, one_mul]) hγ
    refine h4.congr fun m => ?_
    congr 1
    group

/-- Points of the half plane tend to a real point when they are in the end near it. -/
theorem tendsto_iff_isNearBoundary {z : ℕ → ℍ} {x : ℝ} :
    Tendsto (fun m => (z m : ℂ)) atTop (𝓝 x) ↔
      ∀ ε > 0, ∀ᶠ m in atTop, IsNearBoundary ε (z m) ((x : ℝ) : OnePoint ℝ) :=
  tendsto_iff_norm_sub_tendsto_zero.trans ⟨fun h _ hε => h.eventually_lt_const hε, fun h =>
    tendsto_order.2 ⟨fun _ h0 => .of_forall fun _ => h0.trans_le (norm_nonneg _), h⟩⟩

/-- Products of affine maps are affine. -/
theorem mul_apply_one_zero {k q : ℕ → SL(2, ℝ)} (hk : ∀ m, k m 1 0 = 0) (hq : ∀ m, q m 1 0 = 0)
    (m : ℕ) : (k m * q m) 1 0 = 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hk, hq, zero_mul,
    mul_zero, add_zero]

/-- A disc turned about, as a moved map. -/
theorem move_turn_eq {W : HalfMap} {w : ℂ → Phase} {x : ℝ}
    (hW : ∀ z : ℂ, 0 < z.im → w z = W.toComplex (x - z⁻¹)) (z : ℍ) :
    HalfMap.move (turn x) 1 W z = w z := by
  rw [hW z z.im_pos, ← coe_turn_smul, HalfMap.toComplex_coe]
  simp [HalfMap.move]

/-- Maps that converge after affine maps. -/
theorem tendsto_moved {v : ℕ → HalfMap} {k : ℕ → SL(2, ℝ)} {s : ℕ → ℝ} {W : HalfMap}
    {w : ℂ → Phase} (hk : ∀ m, k m 1 0 = 0) (hs : ∀ m, 0 < s m) (hW : ∀ z : ℍ, W z = w z)
    (h : Tendsto (fun m => (v m).move (k m) (s m)) atTop (𝓝 W)) :
    TendstoLocallyUniformlyOn (fun m => (v m).moved (Real.log (k m • I : ℍ).im) (k m • I : ℍ).re
      (Real.log (s m))) w atTop {z | 0 < z.im} := by
  refine (tendstoLocallyUniformlyOn_iff_tendsto (fun m z => (move_eq_moved (g := k m) (fun z => ?_)
    (v m) (Real.log (s m)) z).symm) hW).2 (by simpa only [Real.exp_log (hs _)] using h)
  rw [Real.exp_log (k m • I : ℍ).im_pos, add_comm]
  exact coe_smul_of_apply_eq_zero (hk m) z

/-- The affine coordinates of a disc that hangs at the point `y`. -/
theorem tendsto_coordinates {k k' : ℕ → SL(2, ℝ)} (hk : ∀ m, k m 1 0 = 0) {y : ℝ}
    (h : Tendsto (fun m => ((k' m • I : ℍ) : ℂ)) atTop (𝓝 y)) :
    Tendsto (fun m => Real.log ((k m * k' m) • I : ℍ).im - Real.log (k m • I : ℍ).im) atTop atBot ∧
      Tendsto (fun m => Real.exp (-Real.log (k m • I : ℍ).im) *
        (((k m * k' m) • I : ℍ).re - (k m • I : ℍ).re)) atTop (𝓝 y) := by
  have h1 (m) : (((k m * k' m) • I : ℍ) : ℂ) = (k m • I : ℍ).im * (k' m • I : ℍ) +
      (k m • I : ℍ).re := by
    rw [mul_smul]
    exact coe_smul_of_apply_eq_zero (hk m) _
  have hre (m) : ((k m * k' m) • I : ℍ).re = (k m • I : ℍ).im * (k' m • I : ℍ).re +
      (k m • I : ℍ).re := by simpa using congrArg Complex.re (h1 m)
  have him (m) : ((k m * k' m) • I : ℍ).im = (k m • I : ℍ).im * (k' m • I : ℍ).im := by
    simpa using congrArg Complex.im (h1 m)
  have hpos (g : SL(2, ℝ)) : 0 < (g • I : ℍ).im := UpperHalfPlane.im_pos _
  constructor
  · refine (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨(Complex.continuous_im.tendsto _).comp h, .of_forall fun m => hpos (k' m)⟩)).congr
        fun m => ?_
    rw [him, Real.log_mul (hpos _).ne' (hpos _).ne', add_sub_cancel_left]
    rfl
  · refine ((Complex.continuous_re.tendsto _).comp h).congr fun m => ?_
    rw [hre, add_sub_cancel_right, Real.exp_neg, Real.exp_log (hpos _),
      inv_mul_cancel_left₀ (hpos _).ne']
    rfl

/-- Affine maps, seen from each other. -/
theorem coe_inv_mul_smul {g g' : SL(2, ℝ)} {a b a' b' : ℝ}
    (hg : ∀ z : ℍ, ((g • z : ℍ) : ℂ) = b + Real.exp a * z)
    (hg' : ∀ z : ℍ, ((g' • z : ℍ) : ℂ) = b' + Real.exp a' * z) (z : ℍ) :
    (((g⁻¹ * g') • z : ℍ) : ℂ) = (Real.exp (-a) * (b' - b) : ℝ) + Real.exp (a' - a) * z := by
  have h1 := hg ((g⁻¹ * g') • z)
  rw [← mul_smul, mul_inv_cancel_left, hg'] at h1
  have h2 : (Real.exp a : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos a).ne'
  rw [Real.exp_neg, sub_eq_add_neg a', Real.exp_add, Real.exp_neg]
  push_cast at h1 h2 ⊢
  field_simp
  linear_combination -h1

/-- A disc that hangs at the point `y`, seen from the other one and back. -/
theorem tendsto_inv_mul_smul {g g' : ℕ → SL(2, ℝ)} {a b a' b' : ℕ → ℝ} {y : ℝ}
    (hg : ∀ m (z : ℍ), ((g m • z : ℍ) : ℂ) = b m + Real.exp (a m) * z)
    (hg' : ∀ m (z : ℍ), ((g' m • z : ℍ) : ℂ) = b' m + Real.exp (a' m) * z)
    (ha : Tendsto (fun m => a' m - a m) atTop atBot)
    (hb : Tendsto (fun m => Real.exp (-a m) * (b' m - b m)) atTop (𝓝 y)) :
    Tendsto (fun m => ((((g m)⁻¹ * g' m) • I : ℍ) : ℂ)) atTop (𝓝 y) ∧
      Tendsto (fun m => ‖((((g' m)⁻¹ * g m) • I : ℍ) : ℂ)‖) atTop atTop := by
  constructor
  · have h1 := (Complex.continuous_ofReal.tendsto _).comp hb
    have h2 := (Complex.continuous_ofReal.tendsto _).comp (Real.tendsto_exp_atBot.comp ha)
    have h3 := h1.add (h2.mul_const (I : ℂ))
    rw [Complex.ofReal_zero, zero_mul, add_zero] at h3
    exact h3.congr fun m => (coe_inv_mul_smul (hg m) (hg' m) I).symm
  · refine tendsto_atTop_mono (fun m => ?_) (Real.tendsto_exp_atTop.comp
      (tendsto_neg_atBot_atTop.comp ha))
    have h1 := congrArg Complex.im (coe_inv_mul_smul (hg' m) (hg m) I)
    rw [Compactness.im_affine, coe_I, Complex.I_im, mul_one] at h1
    rw [Function.comp_apply, Function.comp_apply, neg_sub, ← h1]
    exact (le_abs_self _).trans (Complex.abs_im_le_norm _)

/-- A disc turned about that hangs at the point `y`, with the symmetries for it. -/
theorem exists_smul_turned {v : ℕ → HalfMap} {g : ℕ → SL(2, ℝ)} {a b a' b' s : ℕ → ℝ} {x y : ℝ}
    {w : ℂ → Phase} {W : HalfMap} (hg : ∀ m (z : ℍ), ((g m • z : ℍ) : ℂ) = b m + Real.exp (a m) * z)
    (ha : Tendsto (fun m => a' m - a m) atTop atBot)
    (hb : Tendsto (fun m => Real.exp (-a m) * (b' m - b m)) atTop (𝓝 y))
    (hW : ∀ z : ℍ, HalfMap.move (turn x) 1 W z = w z)
    (hw : TendstoLocallyUniformlyOn (fun m => (v m).moved (a' m) (b' m) (s m)) w atTop
      {z | 0 < z.im}) :
    ∃ h : ℕ → SL(2, ℝ), Tendsto (fun m => ((h m • I : ℍ) : ℂ)) atTop (𝓝 y) ∧
      Tendsto (fun m => (((h m)⁻¹ • I : ℍ) : ℂ)) atTop (𝓝 x) ∧
        Tendsto (fun m => (v m).move (g m * h m) (Real.exp (s m))) atTop (𝓝 W) := by
  choose g' _ hg' using fun m => Compactness.exists_smul_eq_add_mul (b' m) (Real.exp_pos (a' m))
  obtain ⟨h1, h2⟩ := tendsto_inv_mul_smul hg hg' ha hb
  refine ⟨fun m => (g m)⁻¹ * g' m * (turn x)⁻¹, ?_, ?_, ?_⟩
  · simpa only [mul_smul _ (turn x)⁻¹] using
      tendsto_smul_boundary_of_tendsto h1 (tendsto_const_nhds (x := (turn x)⁻¹ • I))
  · have h3 := (tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 h2)).const_sub
      (x : ℂ)
    rw [sub_zero] at h3
    refine h3.congr fun m => ?_
    rw [mul_inv_rev, inv_inv, mul_inv_rev, inv_inv, mul_smul, coe_turn_smul]
    rfl
  · have h3 := (tendstoLocallyUniformlyOn_iff_tendsto
      (fun m z => (move_eq_moved (hg' m) (v m) (s m) z).symm) hW).1 hw
    have h4 := ((HalfMap.continuous_move (turn x)⁻¹ 1).tendsto _).comp h3
    rw [HalfMap.move_move, mul_inv_cancel, one_mul, HalfMap.move_one] at h4
    refine h4.congr fun m => ?_
    rw [Function.comp_apply, HalfMap.move_move, one_mul]
    congr 1
    group

end KnotContact.Gluing
