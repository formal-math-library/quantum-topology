/-
The unit normal field of the half-twisted band of the standard crossing.
-/
import Canon.Lemmas.Knot.CrossingBand.Level
import Canon.Lemmas.Knot.SeifertMatrixTransport
import Canon.Lemmas.Knot.SpanBoundaryOrientation

/-!
# The normal field of the half-twisted band of the standard crossing

The half-twisted band `Knot.crossingBand σ`, `σ = ± 1`, lies in the zero set of the function
`Knot.crossingLevel σ = u hill v + σ z v` of the point `(x, y, z)`, where `u = x + y` and
`v = y - x`.  The gradient `Knot.crossingGrad σ` of this function vanishes nowhere, and
`Knot.crossingNormal σ`, the normalized gradient times `σ`, is a smooth field of unit vectors on
`ℝ³` that is normal to the band and induces on its two boundary curves `t ↦ (t, 0, σ hill t)`
and `t ↦ (0, t, - σ hill t)` the directions of increasing `t`.

## Main definitions

* `Knot.crossingGrad σ`: the gradient of `Knot.crossingLevel σ`.
* `Knot.crossingNormal σ`: the unit normal field `σ crossingGrad σ / ‖crossingGrad σ‖`.

## Main results

* `Knot.hasFDerivAt_crossingLevel`, `Knot.crossingGrad_ne_zero`, `Knot.contDiff_crossingNormal`,
  `Knot.norm_crossingNormal`.
* `Knot.crossingNormal_of_one_le`, `Knot.crossingNormal_of_le_neg_one`: on the flat parts `z = 0`,
  `y - x ≥ 1` and `z = 0`, `y - x ≤ -1` the normal is `e_z` and `- e_z`.
* `Knot.crossingBand_velocity`: the velocity `w` of a curve that stays in the band is orthogonal
  to the normal field, and at a point of a boundary curve with velocity `τ` the determinant
  `det (w, crossingNormal σ, τ)` is nonnegative.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Knot

/-! ### The derivative of the hill function -/

/-- The hill function has a derivative at every point. -/
theorem hasDerivAt_hill (x : ℝ) : HasDerivAt Skein.hill (deriv Skein.hill x) x :=
  (Skein.contDiff_hill.differentiable (by simp)).differentiableAt.hasDerivAt

/-- The derivative of the hill function is smooth. -/
theorem contDiff_deriv_hill : ContDiff ℝ ∞ (deriv Skein.hill) :=
  (contDiff_infty_iff_deriv.1 Skein.contDiff_hill).2

/-- The derivative of the hill function is odd. -/
theorem deriv_hill_neg (t : ℝ) : deriv Skein.hill (-t) = -deriv Skein.hill t := by
  have h : (fun x : ℝ => Skein.hill (-x)) = Skein.hill := funext Skein.hill_neg
  have h2 := deriv_comp_neg Skein.hill t
  rw [h] at h2
  rw [h2, neg_neg]

/-- The derivative of the hill function vanishes where the function does. -/
theorem deriv_hill_eq_zero {x : ℝ} (h : 1 ≤ |x|) : deriv Skein.hill x = 0 := by
  have h0 : Skein.hill x = 0 := Skein.hill_of_one_le h
  have hmin : IsLocalMin Skein.hill x := Filter.Eventually.of_forall fun y => by
    rw [h0]
    exact Skein.hill_nonneg y
  exact hmin.deriv_eq_zero

/-! ### The gradient -/

/-- The gradient of `crossingLevel σ`. -/
def crossingGrad (σ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Skein.hill (p 1 - p 0) - ((p 0 + p 1) * deriv Skein.hill (p 1 - p 0) + σ * p 2),
    Skein.hill (p 1 - p 0) + ((p 0 + p 1) * deriv Skein.hill (p 1 - p 0) + σ * p 2),
    σ * (p 1 - p 0)]

/-- The first coordinate of the gradient. -/
theorem crossingGrad_apply_zero (σ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : crossingGrad σ p 0 =
    Skein.hill (p 1 - p 0) - ((p 0 + p 1) * deriv Skein.hill (p 1 - p 0) + σ * p 2) := rfl

/-- The second coordinate of the gradient. -/
theorem crossingGrad_apply_one (σ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : crossingGrad σ p 1 =
    Skein.hill (p 1 - p 0) + ((p 0 + p 1) * deriv Skein.hill (p 1 - p 0) + σ * p 2) := rfl

/-- The third coordinate of the gradient. -/
theorem crossingGrad_apply_two (σ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    crossingGrad σ p 2 = σ * (p 1 - p 0) := rfl

/-- The differential of `crossingLevel σ` at `p` is the inner product with `crossingGrad σ p`. -/
theorem hasFDerivAt_crossingLevel (σ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (crossingLevel σ) (innerSL ℝ (crossingGrad σ p)) p := by
  have hp : ∀ k : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q k)
      (EuclideanSpace.proj (𝕜 := ℝ) k) p := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have hh := (hasDerivAt_hill (p 1 - p 0)).comp_hasFDerivAt p ((hp 1).sub (hp 0))
  have h := (((hp 0).add (hp 1)).mul hh).add (((hp 2).const_mul σ).mul ((hp 1).sub (hp 0)))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp only [add_apply, smul_apply, sub_apply, PiLp.proj_apply, Pi.add_apply, Pi.sub_apply,
    innerSL_apply_apply, inner_fin_three, crossingGrad_apply_zero, crossingGrad_apply_one,
    crossingGrad_apply_two, smul_eq_mul, Function.comp_apply]
  ring

/-- The gradient of `crossingLevel σ` vanishes nowhere. -/
theorem crossingGrad_ne_zero {σ : ℝ} (hσ : σ ≠ 0) (p : EuclideanSpace ℝ (Fin 3)) :
    crossingGrad σ p ≠ 0 := by
  intro h
  have h0 : crossingGrad σ p 0 = 0 := by rw [h]; rfl
  have h1 : crossingGrad σ p 1 = 0 := by rw [h]; rfl
  have h2 : crossingGrad σ p 2 = 0 := by rw [h]; rfl
  rw [crossingGrad_apply_zero] at h0
  rw [crossingGrad_apply_one] at h1
  rw [crossingGrad_apply_two] at h2
  have hv : p 1 - p 0 = 0 := (mul_eq_zero.1 h2).resolve_left hσ
  rw [hv, Skein.hill_zero] at h0 h1
  linarith

/-- The gradient of `crossingLevel σ` is smooth. -/
theorem contDiff_crossingGrad (σ : ℝ) : ContDiff ℝ ∞ (crossingGrad σ) := by
  rw [contDiff_euclidean]
  intro i
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hh : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => Skein.hill (q 1 - q 0) :=
    Skein.contDiff_hill.comp ((hp 1).sub (hp 0))
  have hd : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => deriv Skein.hill (q 1 - q 0) :=
    contDiff_deriv_hill.comp ((hp 1).sub (hp 0))
  have hX : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
      (q 0 + q 1) * deriv Skein.hill (q 1 - q 0) + σ * q 2 :=
    (((hp 0).add (hp 1)).mul hd).add (contDiff_const.mul (hp 2))
  fin_cases i
  · exact hh.sub hX
  · exact hh.add hX
  · exact contDiff_const.mul ((hp 1).sub (hp 0))

/-! ### The unit normal field -/

/-- The unit normal field of the band: `σ` times the normalized gradient of `crossingLevel σ`. -/
def crossingNormal (σ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (σ * ‖crossingGrad σ p‖⁻¹) • crossingGrad σ p

/-- The normal field of the band is smooth on `ℝ³`. -/
theorem contDiff_crossingNormal {σ : ℝ} (hσ : σ ≠ 0) : ContDiff ℝ ∞ (crossingNormal σ) :=
  (contDiff_const.mul (((contDiff_crossingGrad σ).norm ℝ (crossingGrad_ne_zero hσ)).inv fun p =>
    norm_ne_zero_iff.2 (crossingGrad_ne_zero hσ p))).smul (contDiff_crossingGrad σ)

/-- A number `σ = ± 1` has absolute value one. -/
theorem abs_eq_one_of_crossingSign {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : |σ| = 1 := by
  rcases hσ with rfl | rfl <;> simp

/-- A number `σ = ± 1` is not zero. -/
theorem ne_zero_of_crossingSign {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ ≠ 0 := by
  rcases hσ with rfl | rfl <;> norm_num

/-- The normal field of the band consists of unit vectors. -/
theorem norm_crossingNormal {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖crossingNormal σ p‖ = 1 := by
  rw [crossingNormal, norm_smul, norm_mul, norm_inv, norm_norm, Real.norm_eq_abs,
    abs_eq_one_of_crossingSign hσ, one_mul,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (crossingGrad_ne_zero (ne_zero_of_crossingSign hσ) p))]

/-- On the flat parts `z = 0`, `|y - x| ≥ 1` the gradient is `σ (y - x) e_z`. -/
theorem crossingGrad_of_one_le_abs (σ : ℝ) {p : EuclideanSpace ℝ (Fin 3)} (hz : p 2 = 0)
    (hv : 1 ≤ |p 1 - p 0|) :
    crossingGrad σ p = (σ * (p 1 - p 0)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i
  · simp [crossingGrad_apply_zero, Skein.hill_of_one_le hv, deriv_hill_eq_zero hv, hz]
  · simp [crossingGrad_apply_one, Skein.hill_of_one_le hv, deriv_hill_eq_zero hv, hz]
  · simp [crossingGrad_apply_two]

/-- On the flat part `z = 0`, `y - x ≥ 1` the normal is `e_z`. -/
theorem crossingNormal_of_one_le {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p : EuclideanSpace ℝ (Fin 3)}
    (hz : p 2 = 0) (hv : 1 ≤ p 1 - p 0) :
    crossingNormal σ p = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  have hv0 : 0 < p 1 - p 0 := by linarith
  have hc : σ * (|σ| * |p 1 - p 0| * 1)⁻¹ * (σ * (p 1 - p 0)) = 1 := by
    rw [abs_eq_one_of_crossingSign hσ, abs_of_pos hv0, one_mul, mul_one]
    have e : σ * (p 1 - p 0)⁻¹ * (σ * (p 1 - p 0)) = σ ^ 2 * ((p 1 - p 0)⁻¹ * (p 1 - p 0)) := by
      ring
    rw [e, inv_mul_cancel₀ hv0.ne', mul_one, sq_eq_one_of_eq_or hσ]
  rw [crossingNormal, crossingGrad_of_one_le_abs σ hz (hv.trans (le_abs_self _)), norm_smul,
    PiLp.norm_single, smul_smul, Real.norm_eq_abs, abs_mul, norm_one, hc, one_smul]

/-- On the flat part `z = 0`, `y - x ≤ -1` the normal is `-e_z`. -/
theorem crossingNormal_of_le_neg_one {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p : EuclideanSpace ℝ (Fin 3)}
    (hz : p 2 = 0) (hv : p 1 - p 0 ≤ -1) :
    crossingNormal σ p = -EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  have hv0 : p 1 - p 0 < 0 := by linarith
  have hc : σ * (|σ| * |p 1 - p 0| * 1)⁻¹ * (σ * (p 1 - p 0)) = -1 := by
    rw [abs_eq_one_of_crossingSign hσ, abs_of_neg hv0, one_mul, mul_one, inv_neg]
    have e : σ * -(p 1 - p 0)⁻¹ * (σ * (p 1 - p 0)) =
        -(σ ^ 2 * ((p 1 - p 0)⁻¹ * (p 1 - p 0))) := by
      ring
    rw [e, inv_mul_cancel₀ hv0.ne, mul_one, sq_eq_one_of_eq_or hσ]
  have hv1 : 1 ≤ |p 1 - p 0| := by
    rw [abs_of_neg hv0]
    linarith
  rw [crossingNormal, crossingGrad_of_one_le_abs σ hz hv1, norm_smul,
    PiLp.norm_single, smul_smul, Real.norm_eq_abs, abs_mul, norm_one, hc, neg_one_smul]

/-! ### Curves in the band -/

/-- The determinant of a vector, a multiple of a second vector and a third vector, the last two
given by their coordinates. -/
theorem det_rows_smul_vec3 (w : EuclideanSpace ℝ (Fin 3)) (k n₀ n₁ n₂ l₀ l₁ l₂ : ℝ) :
    (Matrix.of ![w.ofLp, (k • (!₂[n₀, n₁, n₂] : EuclideanSpace ℝ (Fin 3))).ofLp,
      (!₂[l₀, l₁, l₂] : EuclideanSpace ℝ (Fin 3)).ofLp]).det =
      k * (w 0 * (n₁ * l₂ - n₂ * l₁) - w 1 * (n₀ * l₂ - n₂ * l₀) + w 2 * (n₀ * l₁ - n₁ * l₀)) := by
  rw [Matrix.det_fin_three]
  simp
  ring

/-- The algebra of the determinant rule at a point of the edge of the band.  Here `t` is the
parameter of the point, `h` and `d` are the values of the hill function and of its derivative,
and `x₀`, `x₁`, `x₂` are the coordinates of a tangent vector (`hC`) that points into the quarter
plane `x y ≤ 0` (`hA`) and into the slab `z² ≤ (hill v)²` (`hB`). -/
theorem crossingBand_det_nonneg {t h d x₀ x₁ x₂ : ℝ}
    (hC : t * d * x₀ + (2 * h - t * d) * x₁ - t * x₂ = 0) (hA : 0 ≤ -(t * x₁))
    (hB : 0 ≤ -(2 * h * (d * (x₁ - x₀) + x₂))) (hth : t ≠ 0 ∨ h ≠ 0) :
    0 ≤ d * (2 * h - t * d) * x₀ - t * (d ^ 2 + 1) * x₁ + (t * d - 2 * h) * x₂ := by
  have hG : 0 ≤ (t * d) ^ 2 + (2 * h - t * d) ^ 2 + t ^ 2 := by positivity
  rcases hth with ht | hh
  · have key : t ^ 2 *
        (d * (2 * h - t * d) * x₀ - t * (d ^ 2 + 1) * x₁ + (t * d - 2 * h) * x₂) =
        -(t * x₁) * ((t * d) ^ 2 + (2 * h - t * d) ^ 2 + t ^ 2) := by
      linear_combination (t * (2 * h - t * d)) * hC
    refine (mul_nonneg_iff_of_pos_left (c := t ^ 2) (by positivity)).1 ?_
    rw [key]
    exact mul_nonneg hA hG
  · have key : 4 * h ^ 2 *
        (d * (2 * h - t * d) * x₀ - t * (d ^ 2 + 1) * x₁ + (t * d - 2 * h) * x₂) =
        -(2 * h * (d * (x₁ - x₀) + x₂)) * ((t * d) ^ 2 + (2 * h - t * d) ^ 2 + t ^ 2) := by
      linear_combination (-(2 * h * (2 * t * d ^ 2 - 2 * h * d + t))) * hC
    refine (mul_nonneg_iff_of_pos_left (c := 4 * h ^ 2) (by positivity)).1 ?_
    rw [key]
    exact mul_nonneg hB hG

/-- **The band is an oriented surface with edge, locally.**  The velocity `w` of a curve that
starts at time `0` and stays in the band is orthogonal to `crossingNormal σ`; if the curve starts at
a point of the edge, then `det (w, crossingNormal σ, τ) ≥ 0` for the velocity `τ` of the edge curve
`t ↦ (t, 0, σ hill t)`, respectively `t ↦ (0, t, -σ hill t)`. -/
theorem crossingBand_velocity {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {w : EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ s, 0 ≤ s → γ s ∈ crossingBand σ) (hw : HasDerivWithinAt γ w (Ici 0) 0) :
    inner ℝ (crossingNormal σ (γ 0)) w = 0 ∧
      (∀ t : ℝ, γ 0 = !₂[t, 0, σ * Skein.hill t] →
        0 ≤ (Matrix.of ![w.ofLp, (crossingNormal σ (γ 0)).ofLp,
          (!₂[1, 0, σ * deriv Skein.hill t] : EuclideanSpace ℝ (Fin 3)).ofLp]).det) ∧
      ∀ t : ℝ, γ 0 = !₂[0, t, -(σ * Skein.hill t)] →
        0 ≤ (Matrix.of ![w.ofLp, (crossingNormal σ (γ 0)).ofLp,
          (!₂[0, 1, -(σ * deriv Skein.hill t)] : EuclideanSpace ℝ (Fin 3)).ofLp]).det := by
  have hσ2 := sq_eq_one_of_eq_or hσ
  -- the velocity is orthogonal to the gradient
  have hL : inner ℝ (crossingGrad σ (γ 0)) w = 0 := by
    have h1 : HasDerivWithinAt (fun s => crossingLevel σ (γ s)) (inner ℝ (crossingGrad σ (γ 0)) w)
        (Ici 0) 0 :=
      (hasFDerivAt_crossingLevel σ (γ 0)).comp_hasDerivWithinAt (0 : ℝ) hw
    have h2 : HasDerivWithinAt (fun s => crossingLevel σ (γ s)) 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (0 : ℝ)).congr
        (fun s hs => (hγ s hs).1) (hγ 0 le_rfl).1
    exact (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ h1 h2
  -- the coordinates of the curve
  have hc : ∀ k : Fin 3, HasDerivWithinAt (fun s => γ s k) (w k) (Ici 0) 0 := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) hw
  -- the band lies in the quarter planes `x y ≤ 0`
  have hA : γ 0 0 * γ 0 1 = 0 → 0 ≤ -(w 0 * γ 0 1 + γ 0 0 * w 1) := fun h0 =>
    nonneg_of_hasDerivWithinAt_Ici (f := fun s => -(γ s 0 * γ s 1)) ((hc 0).mul (hc 1)).neg
      (by simp [h0]) (eventually_mem_nhdsWithin.mono fun s hs => by
        have h3 := (hγ s hs).2.2
        nlinarith)
  -- the band lies in the slab `z² ≤ (hill v)²`
  have hB : Skein.hill (γ 0 1 - γ 0 0) ^ 2 - γ 0 2 ^ 2 = 0 →
      0 ≤ 2 * Skein.hill (γ 0 1 - γ 0 0) * (deriv Skein.hill (γ 0 1 - γ 0 0) * (w 1 - w 0)) -
        2 * γ 0 2 * w 2 := fun h0 => by
    have hd : HasDerivWithinAt (fun s => Skein.hill (γ s 1 - γ s 0) ^ 2 - γ s 2 ^ 2)
        (2 * Skein.hill (γ 0 1 - γ 0 0) * (deriv Skein.hill (γ 0 1 - γ 0 0) * (w 1 - w 0)) -
          2 * γ 0 2 * w 2) (Ici 0) 0 := by
      have h3 := (((hasDerivAt_hill (γ 0 1 - γ 0 0)).comp_hasDerivWithinAt (0 : ℝ)
        ((hc 1).sub (hc 0))).pow 2).sub ((hc 2).pow 2)
      refine h3.congr_deriv ?_
      simp
    exact nonneg_of_hasDerivWithinAt_Ici hd h0 (eventually_mem_nhdsWithin.mono fun s hs => by
      have h3 := (hγ s hs).2.1
      linarith)
  have hn : 0 ≤ ‖crossingGrad σ (γ 0)‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
  refine ⟨?_, fun t hpt => ?_, fun t hpt => ?_⟩
  · rw [crossingNormal, real_inner_smul_left, hL, mul_zero]
  · -- a point of the edge curve `t ↦ (t, 0, σ hill t)`
    have e0 : γ 0 0 = t := by rw [hpt]; rfl
    have e1 : γ 0 1 = 0 := by rw [hpt]; rfl
    have e2 : γ 0 2 = σ * Skein.hill t := by rw [hpt]; rfl
    have hg : crossingGrad σ (γ 0) = !₂[t * deriv Skein.hill t,
        2 * Skein.hill t - t * deriv Skein.hill t, -(σ * t)] := by
      ext i
      fin_cases i
      · show crossingGrad σ (γ 0) 0 = t * deriv Skein.hill t
        rw [crossingGrad_apply_zero, e0, e1, e2, zero_sub, Skein.hill_neg, deriv_hill_neg]
        linear_combination (-Skein.hill t) * hσ2
      · show crossingGrad σ (γ 0) 1 = 2 * Skein.hill t - t * deriv Skein.hill t
        rw [crossingGrad_apply_one, e0, e1, e2, zero_sub, Skein.hill_neg, deriv_hill_neg]
        linear_combination Skein.hill t * hσ2
      · show crossingGrad σ (γ 0) 2 = -(σ * t)
        rw [crossingGrad_apply_two, e0, e1]
        ring
    have hC : t * deriv Skein.hill t * w 0 + (2 * Skein.hill t - t * deriv Skein.hill t) * w 1 -
        t * (σ * w 2) = 0 := by
      rw [hg, inner_fin_three] at hL
      have hL' : t * deriv Skein.hill t * w 0 +
          (2 * Skein.hill t - t * deriv Skein.hill t) * w 1 + -(σ * t) * w 2 = 0 := hL
      linear_combination hL'
    have hA' : 0 ≤ -(t * w 1) := by
      have h3 := hA (by rw [e1, mul_zero])
      rw [e0, e1] at h3
      linarith
    have hB' : 0 ≤ -(2 * Skein.hill t * (deriv Skein.hill t * (w 1 - w 0) + σ * w 2)) := by
      have h3 := hB (by
        rw [e0, e1, e2, zero_sub, Skein.hill_neg]
        linear_combination (-Skein.hill t ^ 2) * hσ2)
      rw [e0, e1, e2, zero_sub, Skein.hill_neg, deriv_hill_neg] at h3
      linarith
    have hth : t ≠ 0 ∨ Skein.hill t ≠ 0 := by
      by_cases ht : t = 0
      · right
        rw [ht, Skein.hill_zero]
        exact one_ne_zero
      · exact Or.inl ht
    have hX := crossingBand_det_nonneg hC hA' hB' hth
    rw [crossingNormal]
    generalize ‖crossingGrad σ (γ 0)‖⁻¹ = n at hn ⊢
    rw [hg, det_rows_smul_vec3]
    have e : σ * n * (w 0 * ((2 * Skein.hill t - t * deriv Skein.hill t) *
        (σ * deriv Skein.hill t) - -(σ * t) * 0) -
        w 1 * (t * deriv Skein.hill t * (σ * deriv Skein.hill t) - -(σ * t) * 1) +
        w 2 * (t * deriv Skein.hill t * 0 - (2 * Skein.hill t - t * deriv Skein.hill t) * 1)) =
        n * (deriv Skein.hill t * (2 * Skein.hill t - t * deriv Skein.hill t) * w 0 -
          t * (deriv Skein.hill t ^ 2 + 1) * w 1 +
          (t * deriv Skein.hill t - 2 * Skein.hill t) * (σ * w 2)) := by
      linear_combination (n * (deriv Skein.hill t *
        (2 * Skein.hill t - t * deriv Skein.hill t) * w 0 -
        t * (deriv Skein.hill t ^ 2 + 1) * w 1)) * hσ2
    rw [e]
    exact mul_nonneg hn hX
  · -- a point of the edge curve `t ↦ (0, t, -σ hill t)`
    have e0 : γ 0 0 = 0 := by rw [hpt]; rfl
    have e1 : γ 0 1 = t := by rw [hpt]; rfl
    have e2 : γ 0 2 = -(σ * Skein.hill t) := by rw [hpt]; rfl
    have hg : crossingGrad σ (γ 0) = !₂[2 * Skein.hill t - t * deriv Skein.hill t,
        t * deriv Skein.hill t, σ * t] := by
      ext i
      fin_cases i
      · show crossingGrad σ (γ 0) 0 = 2 * Skein.hill t - t * deriv Skein.hill t
        rw [crossingGrad_apply_zero, e0, e1, e2, sub_zero]
        linear_combination Skein.hill t * hσ2
      · show crossingGrad σ (γ 0) 1 = t * deriv Skein.hill t
        rw [crossingGrad_apply_one, e0, e1, e2, sub_zero]
        linear_combination (-Skein.hill t) * hσ2
      · show crossingGrad σ (γ 0) 2 = σ * t
        rw [crossingGrad_apply_two, e0, e1, sub_zero]
    have hC : t * deriv Skein.hill t * w 1 + (2 * Skein.hill t - t * deriv Skein.hill t) * w 0 -
        t * -(σ * w 2) = 0 := by
      rw [hg, inner_fin_three] at hL
      have hL' : (2 * Skein.hill t - t * deriv Skein.hill t) * w 0 +
          t * deriv Skein.hill t * w 1 + σ * t * w 2 = 0 := hL
      linear_combination hL'
    have hA' : 0 ≤ -(t * w 0) := by
      have h3 := hA (by rw [e0, zero_mul])
      rw [e0, e1] at h3
      linarith
    have hB' : 0 ≤ -(2 * Skein.hill t * (deriv Skein.hill t * (w 0 - w 1) + -(σ * w 2))) := by
      have h3 := hB (by
        rw [e0, e1, e2, sub_zero]
        linear_combination (-Skein.hill t ^ 2) * hσ2)
      rw [e0, e1, e2, sub_zero] at h3
      linarith
    have hth : t ≠ 0 ∨ Skein.hill t ≠ 0 := by
      by_cases ht : t = 0
      · right
        rw [ht, Skein.hill_zero]
        exact one_ne_zero
      · exact Or.inl ht
    have hX := crossingBand_det_nonneg hC hA' hB' hth
    rw [crossingNormal]
    generalize ‖crossingGrad σ (γ 0)‖⁻¹ = n at hn ⊢
    rw [hg, det_rows_smul_vec3]
    have e : σ * n * (w 0 * (t * deriv Skein.hill t * -(σ * deriv Skein.hill t) - σ * t * 1) -
        w 1 * ((2 * Skein.hill t - t * deriv Skein.hill t) * -(σ * deriv Skein.hill t) -
          σ * t * 0) +
        w 2 * ((2 * Skein.hill t - t * deriv Skein.hill t) * 1 - t * deriv Skein.hill t * 0)) =
        n * (deriv Skein.hill t * (2 * Skein.hill t - t * deriv Skein.hill t) * w 1 -
          t * (deriv Skein.hill t ^ 2 + 1) * w 0 +
          (t * deriv Skein.hill t - 2 * Skein.hill t) * -(σ * w 2)) := by
      linear_combination (n * (deriv Skein.hill t *
        (2 * Skein.hill t - t * deriv Skein.hill t) * w 1 -
        t * (deriv Skein.hill t ^ 2 + 1) * w 0)) * hσ2
    rw [e]
    exact mul_nonneg hn hX

end Knot
