/-
Radial cables through a 1-handle.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Cylinder
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardCable
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Radial cables

The points above a foot of a 1-handle are described by the slopes `(x, y)` of the ray on which they
lie and by the logarithm `t` of their distance from the centre of the foot.  In these coordinates
the passage from one foot to the other is `(x, y, t) ↦ (x, y, -t)`.  So the rays over the two feet
form a cable that runs through the handle (`FurtherNotions.RelativeHandlebody.Region.IsCable`).

## Main definitions

* `FurtherNotions.RelativeHandlebody.radialPoint σ q`: the point with the coordinates `q`, above the
  centre for `σ = 1` and below it for `σ = -1`.

## Main results

* `FurtherNotions.RelativeHandlebody.isCable_radialPoint`: the rays over the feet of a standard handle
  form a cable.
-/

open Set Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {σ : ℝ} {q q' : (ℝ × ℝ) × ℝ} {v : Space}

/-- The length of the vector `(x, y, 1)`. -/
def slant (x : ℝ × ℝ) : ℝ :=
  √(1 + x.1 ^ 2 + x.2 ^ 2)

/-- The length is positive. -/
theorem slant_pos (x : ℝ × ℝ) : 0 < slant x :=
  Real.sqrt_pos.2 (by positivity)

/-- The square of the length. -/
theorem sq_slant (x : ℝ × ℝ) : slant x ^ 2 = 1 + x.1 ^ 2 + x.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The length is a smooth function of the slopes. -/
theorem contDiff_slant : ContDiff ℝ ∞ slant :=
  ((contDiff_const.add (contDiff_fst.pow 2)).add (contDiff_snd.pow 2)).sqrt fun x =>
    (show 0 < 1 + x.1 ^ 2 + x.2 ^ 2 by positivity).ne'

/-- The unit vector with the slopes `x`, pointing up for `σ = 1` and down for `σ = -1`. -/
def radialDirection (σ : ℝ) (x : ℝ × ℝ) : Space :=
  (slant x)⁻¹ • !₂[x.1, x.2, σ]

/-- The point with the slopes `q.1` at the distance `2 ^ q.2` from the centre, above the centre for
`σ = 1` and below it for `σ = -1`. -/
def radialPoint (σ : ℝ) (q : (ℝ × ℝ) × ℝ) : Space :=
  (2 : ℝ) ^ q.2 • radialDirection σ q.1

/-- The direction is a unit vector. -/
theorem norm_radialDirection (hσ : σ ^ 2 = 1) (x : ℝ × ℝ) : ‖radialDirection σ x‖ = 1 := by
  have h0 := slant_pos x
  refine (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 ?_
  rw [radialDirection, norm_smul, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
    Real.norm_of_nonneg (inv_pos.2 h0).le, inv_pow, sq_slant]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hσ]
  have : 1 + x.1 ^ 2 + x.2 ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The distance of a point from the centre. -/
theorem norm_radialPoint (hσ : σ ^ 2 = 1) (q : (ℝ × ℝ) × ℝ) : ‖radialPoint σ q‖ = 2 ^ q.2 := by
  rw [radialPoint, norm_smul, norm_radialDirection hσ, mul_one, Real.norm_of_nonneg (by positivity)]

/-- The point is a smooth function of its coordinates. -/
theorem contDiff_radialPoint (σ : ℝ) : ContDiff ℝ ∞ (radialPoint σ) := by
  have h1 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (slant q.1)⁻¹ :=
    (contDiff_slant.comp contDiff_fst).inv fun q => (slant_pos q.1).ne'
  have h2 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (!₂[q.1.1, q.1.2, σ] : Space) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact contDiff_fst.comp contDiff_fst
    · exact contDiff_snd.comp contDiff_fst
    · exact contDiff_const
  exact (contDiff_two_rpow.comp contDiff_snd).smul (h1.smul h2)

/-- The slopes and the logarithmic distance of a point of a half-space. -/
def radialCoord (σ : ℝ) (v : Space) : (ℝ × ℝ) × ℝ :=
  ((v 0 / (σ * v 2), v 1 / (σ * v 2)), Real.logb 2 ‖v‖)

/-- The height of a point above or below the centre. -/
theorem mul_radialPoint_apply_two (hσ : σ ^ 2 = 1) (q : (ℝ × ℝ) × ℝ) :
    σ * radialPoint σ q 2 = 2 ^ q.2 / slant q.1 := by
  simp only [radialPoint, radialDirection, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
  rw [div_eq_mul_inv]
  linear_combination (2 ^ q.2 * (slant q.1)⁻¹) * hσ

/-- The coordinates of the point with given coordinates. -/
theorem radialCoord_radialPoint (hσ : σ ^ 2 = 1) (q : (ℝ × ℝ) × ℝ) :
    radialCoord σ (radialPoint σ q) = q := by
  have h0 := slant_pos q.1
  have h1 : (0 : ℝ) < 2 ^ q.2 := by positivity
  rw [radialCoord, mul_radialPoint_apply_two hσ, norm_radialPoint hσ,
    Real.logb_rpow two_pos (by norm_num)]
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  all_goals
    simp only [radialPoint, radialDirection, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp

/-- The point with the coordinates of a given point of the half-space. -/
theorem radialPoint_radialCoord (hσ : σ ^ 2 = 1) (hv : 0 < σ * v 2) :
    radialPoint σ (radialCoord σ v) = v := by
  have hn : 0 < ‖v‖ := norm_pos_iff.2 fun h => by simp [h] at hv
  have hs : slant (radialCoord σ v).1 = ‖v‖ / (σ * v 2) := by
    refine (pow_left_inj₀ (slant_pos _).le (by positivity) two_ne_zero).1 ?_
    rw [sq_slant, div_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [radialCoord, Real.norm_eq_abs, sq_abs]
    have h2 : (σ * v 2) ^ 2 = v 2 ^ 2 := by rw [mul_pow, hσ, one_mul]
    rw [div_pow, div_pow, h2]
    have h3 : v 2 ≠ 0 := fun h => by simp [h] at hv
    field_simp
    ring
  have e : radialPoint σ (radialCoord σ v) =
      (σ * v 2) • !₂[v 0 / (σ * v 2), v 1 / (σ * v 2), σ] := by
    rw [radialPoint, radialDirection, smul_smul, hs]
    congr 1
    rw [radialCoord, Real.rpow_logb two_pos (by norm_num) hn]
    field_simp
  rw [e]
  ext i
  fin_cases i
  · simp [hv.ne', mul_div_cancel₀]
  · simp [hv.ne', mul_div_cancel₀]
  · simp only [PiLp.smul_apply, smul_eq_mul, Fin.reduceFinMk, Matrix.cons_val]
    linear_combination v 2 * hσ

/-- The coordinates determine the point. -/
theorem injective_radialPoint (hσ : σ ^ 2 = 1) : Injective (radialPoint σ) :=
  LeftInverse.injective (radialCoord_radialPoint hσ)

/-- The coordinates are smooth in the half-space. -/
theorem contDiffAt_radialCoord (hv : 0 < σ * v 2) : ContDiffAt ℝ ∞ (radialCoord σ) v := by
  have h : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun v : Space => v i) v := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.contDiffAt
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  have h2 := (contDiffAt_const (c := σ)).mul (h 2)
  exact (((h 0).div h2 hv.ne').prodMk ((h 1).div h2 hv.ne')).prodMk
    (((contDiffAt_norm ℝ hv0).log (norm_ne_zero_iff.2 hv0)).div_const _)

/-- The inversion in the unit sphere changes the sign of the last coordinate. -/
theorem invert_radialPoint (hσ : σ ^ 2 = 1) (q : (ℝ × ℝ) × ℝ) :
    invert (radialPoint σ q) = radialPoint σ (q.1, -q.2) := by
  rw [radialPoint, invert_smul (norm_radialDirection hσ q.1) (by positivity), radialPoint,
    Real.rpow_neg two_pos.le]

/-- A map with a left inverse has an injective differential. -/
theorem injective_fderiv_of_leftInverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → E} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) (h : ∀ᶠ y in 𝓝 x, g (f y) = y) :
    Injective (fderiv ℝ f x) := by
  have e := (hg.hasFDerivAt.comp x hf.hasFDerivAt).congr_of_eventuallyEq
    (h.mono fun y hy => (show y = g (f y) from hy.symm))
  exact LeftInverse.injective (g := fderiv ℝ g (f x)) fun v =>
    DFunLike.congr_fun (e.unique (hasFDerivAt_id x)) v

/-- The coordinates are regular. -/
theorem injective_fderiv_radialPoint (hσ : σ ^ 2 = 1) (q : (ℝ × ℝ) × ℝ) :
    Injective (fderiv ℝ (radialPoint σ) q) := by
  have h : 0 < σ * radialPoint σ q 2 := by
    rw [mul_radialPoint_apply_two hσ]
    exact div_pos (by positivity) (slant_pos _)
  exact injective_fderiv_of_leftInverse ((contDiff_radialPoint σ).differentiable (by simp) q)
    ((contDiffAt_radialCoord h).differentiableAt (by simp))
    (Filter.Eventually.of_forall (radialCoord_radialPoint hσ))

/-- The points in the collar of the unit sphere. -/
theorem radialPoint_mem_shell_iff (hσ : σ ^ 2 = 1) : radialPoint σ q ∈ shell ↔ |q.2| < 1 := by
  have e : (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
  have e' : (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
  rw [shell, mem_ofPred_eq, norm_radialPoint hσ, e, Real.rpow_lt_rpow_left_iff one_lt_two,
    abs_lt]
  refine and_congr_right fun _ => ?_
  nth_rw 2 [e']
  rw [Real.rpow_lt_rpow_left_iff one_lt_two]

/-- **Radial cables.**  The rays over the two feet of the standard handle `i` at the height `Z` form
a cable that runs through the handle, if they are free of other feet. -/
theorem isCable_radialPoint {R : Region} {i : ℕ} {Z h : ℝ} {O : Set (ℝ × ℝ)} (hσ : σ ^ 2 = 1)
    (hO : IsOpen O) (h1 : 1 ≤ h) (h2 : h ≤ 2) (hφ : standardFoot i Z ∈ R.feet)
    (hfree : ∀ b, ∀ q ∈ O ×ˢ Ioo (-1) h, standardFoot i Z b (radialPoint σ q) ∈ R.carrier ∧
      ∀ ψ ∈ R.feet, ∀ (c : Bool), ∀ v ∈ closedBall (0 : Space) 2,
        ψ c v = standardFoot i Z b (radialPoint σ q) → ψ = standardFoot i Z) :
    R.IsCable O 1 h fun b q => standardFoot i Z b (radialPoint σ q) := by
  have hlt : ∀ q ∈ O ×ˢ Ioo (-1) h, |radialPoint σ q 0| < 4 := fun q hq => by
    refine (PiLp.norm_apply_le (radialPoint σ q) 0).trans_lt ?_
    rw [norm_radialPoint hσ, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
      Real.rpow_lt_rpow_left_iff one_lt_two]
    exact hq.2.2.trans_le h2
  have key : ∀ b, ∀ q ∈ O ×ˢ Ioo (-1) h, ∀ ψ ∈ R.feet, ∀ (c : Bool),
      ∀ v ∈ closedBall (0 : Space) 2, ψ c v = standardFoot i Z b (radialPoint σ q) →
        ψ = standardFoot i Z ∧ c = b ∧ v = radialPoint σ q := fun b q hq ψ hψ c v hv e => by
    obtain rfl := (hfree b q hq).2 ψ hψ c v hv e
    obtain ⟨-, rfl⟩ := eq_of_standardFoot_apply_zero ((abs_apply_le hv 0).trans (by norm_num))
      (hlt q hq) (congrArg (fun p : Space => p 0) e)
    exact ⟨rfl, rfl, standardFoot_injective i Z c e⟩
  refine ⟨hO, one_pos, h1, fun b => ((contDiff_standardFoot i Z b).comp
    (contDiff_radialPoint σ)).contDiffOn, fun b q hq => ?_, fun b q hq => ⟨(hfree b q hq).1, ?_⟩,
    fun b c q hq q' hq' e => ?_, fun b q hq p => ?_⟩
  · have h3 : Injective (fderiv ℝ (fun q => standardFoot i Z b (radialPoint σ q)) q) := by
      have h4 := (((contDiff_standardFoot i Z b).differentiable (by simp)
        (radialPoint σ q)).hasFDerivAt.comp q
        ((contDiff_radialPoint σ).differentiable (by simp) q).hasFDerivAt).fderiv
      rw [show (fun q => standardFoot i Z b (radialPoint σ q)) = standardFoot i Z b ∘ radialPoint σ
        from rfl, h4, fderiv_standardFoot]
      exact (injective_footLinear b).comp (injective_fderiv_radialPoint hσ q)
    exact ⟨h3, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (fun q => standardFoot i Z b (radialPoint σ q)) q).toLinearMap)
      (by simp)).1 h3⟩
  · simp only [mem_iUnion, not_exists]
    rintro ψ hψ c ⟨v, hv, e⟩
    obtain ⟨-, -, rfl⟩ := key b q hq ψ hψ c v (closedBall_subset_closedBall (by norm_num) hv) e
    rw [mem_closedBall_zero_iff, norm_radialPoint hσ, one_div, ← Real.rpow_neg_one,
      Real.rpow_le_rpow_left_iff one_lt_two] at hv
    exact hq.2.1.not_ge hv
  · obtain ⟨-, rfl⟩ := eq_of_standardFoot_apply_zero (hlt q hq).le (hlt q' hq')
      (congrArg (fun p : Space => p 0) e)
    exact ⟨rfl, injective_radialPoint hσ (standardFoot_injective i Z b e)⟩
  · have hs := radialPoint_mem_shell_iff hσ (q := q)
    rw [abs_lt] at hs
    constructor
    · rintro (h | ⟨ψ, hψ, c, v, hv, e, rfl⟩)
      · exact Or.inl h.symm
      · obtain ⟨h3, rfl, rfl⟩ := key b q hq ψ hψ c v (mem_closedBall_of_mem_shell hv) e.symm
        exact Or.inr ⟨(hs.1 hv).2, by rw [h3, invert_radialPoint hσ]⟩
    · rintro (rfl | ⟨h3, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨_, hφ, b, _, hs.2 ⟨hq.2.1, h3⟩, rfl, by rw [invert_radialPoint hσ]⟩

end FurtherNotions.RelativeHandlebody

end
