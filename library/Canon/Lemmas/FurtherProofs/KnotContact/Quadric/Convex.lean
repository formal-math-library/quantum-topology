/-
Balls are convex for the structures between that of the quadric and the standard one.
-/
import Canon.Lemmas.FloerAnalysis.REG.PlaneCalculus
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.LeviForm
import Canon.Lemmas.FurtherProofs.KnotContact.Quadric.Cylindrical
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Convexity of balls

For the structure that acts on the contact planes by a matrix with the first row `a`, `b` the form
`d(‖q‖²) ∘ J / 2` is `z d log ‖p‖ + a d(‖q‖²) / 2 + b dz - (a z + b) α`, where `z` is the level and
`α` the contact form.  If `a` and `b` depend only on the level and on `‖q‖²`, and the derivative of
`g = a z + b` by the level is `γ`, then on the complex tangent spaces of the spheres the Levi form
of `‖q‖²` is `2 / b ((g - γ z) (σ² + τ²) + g (‖v‖² + ‖a v + b w‖²))` in the components of a vector.
This applies to the structures between that of the quadric and the standard one.

## Main results

* `KnotContact.isConvexAt_planarStructure`: the statement for structures given by a matrix.
* `KnotContact.isConvexAt_quadricStructure`: balls are convex for `quadricStructure`.
-/

open Set Filter Topology FloerAnalysis HolomorphicCurve
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

variable {a b : Phase → ℝ} {x : Phase}

theorem contDiffAt_of_snd_ne_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : Phase → F} (hh : ContDiffOn ℝ ∞ h {x | x.2 ≠ 0}) (hx : x.2 ≠ 0) : ContDiffAt ℝ ∞ h x :=
  hh.contDiffAt ((isOpen_ne.preimage continuous_snd).mem_nhds hx)

section Differentials

variable {v w : Space} (σ τ : ℝ)

theorem hasFDerivAt_norm_covector (hx : x.2 ≠ 0) : HasFDerivAt (fun y : Phase => ‖y.2‖)
    ((innerSL ℝ (direction x)).comp (.snd ℝ Space Space)) x := by
  have h0 := norm_ne_zero_iff.2 hx
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).norm_sq.sqrt (pow_ne_zero 2 h0)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [direction]
  field_simp

theorem fderiv_log_norm_frameVector (hx : x.2 ≠ 0) (hw : ⟪direction x, w⟫ = 0) :
    fderiv ℝ (fun y : Phase => Real.log ‖y.2‖) x (frameVector x σ τ v w) = τ := by
  have h0 := norm_ne_zero_iff.2 hx
  rw [((hasFDerivAt_norm_covector hx).log h0).fderiv]
  simp [frameVector, inner_add_right, inner_smul_right, norm_direction hx, hw, h0]

theorem fderiv_direction_frameVector (hx : x.2 ≠ 0) (hw : ⟪direction x, w⟫ = 0) :
    fderiv ℝ direction x (frameVector x σ τ v w) = w := by
  have h0 := norm_ne_zero_iff.2 hx
  have h := ((hasDerivAt_inv h0).comp_hasFDerivAt x (hasFDerivAt_norm_covector hx)).smul
    (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
  rw [show direction = ((fun y : ℝ => y⁻¹) ∘ fun y : Phase => ‖y.2‖) • Prod.snd from rfl, h.fderiv]
  simp [frameVector, inner_add_right, inner_smul_right, norm_direction hx, hw, h0]
  rw [direction]
  match_scalars <;> field_simp
  ring

theorem fderiv_level_frameVector (hx : x.2 ≠ 0) (hv : ⟪direction x, v⟫ = 0)
    (hw : ⟪direction x, w⟫ = 0) :
    fderiv ℝ level x (frameVector x σ τ v w) = σ + ⟪x.1, w⟫ := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).inner ℝ
    ((contDiffAt_of_snd_ne_zero contDiffOn_direction hx).differentiableAt (by simp)).hasFDerivAt
  have hv' : ⟪v, direction x⟫ = 0 := (real_inner_comm _ _).trans hv
  rw [show level = fun y => ⟪y.1, direction y⟫ from rfl, h.fderiv]
  simp [fderiv_direction_frameVector σ τ hx hw]
  simp [frameVector, inner_add_left, inner_smul_left, norm_direction hx, hv', add_comm]

theorem fderiv_norm_sq_fst (v : Phase) :
    fderiv ℝ (fun y : Phase => ‖y.1‖ ^ 2) x v = 2 * ⟪x.1, v.1⟫ := by
  rw [(hasFDerivAt_fst (𝕜 := ℝ) (p := x)).norm_sq.fderiv]
  simp

end Differentials

/-- The differential of `‖q‖²` after the structure, in exact forms and the contact form. -/
theorem fderiv_norm_sq_planarStructure (hx : x.2 ≠ 0) (v : Phase) :
    fderiv ℝ (fun y : Phase => ‖y.1‖ ^ 2) x (planarStructure a b x v) =
      2 * (level x * fderiv ℝ (fun y : Phase => Real.log ‖y.2‖) x v + b x * fderiv ℝ level x v) +
        a x * fderiv ℝ (fun y : Phase => ‖y.1‖ ^ 2) x v -
        2 * ((a x * level x + b x) * ⟪direction x, v.1⟫) := by
  obtain ⟨σ, τ, v, w, hv, hw, rfl⟩ := exists_frameVector_eq hx v
  rw [planarStructure_frameVector hx _ _ hv hw, fderiv_log_norm_frameVector _ _ hx hw,
    fderiv_level_frameVector _ _ hx hv hw, fderiv_norm_sq_fst, fderiv_norm_sq_fst]
  simp [frameVector, inner_add_right, inner_smul_right, norm_direction hx, hv, level]
  ring

theorem hasFDerivAt_mul_fderiv {h φ : Phase → ℝ} (hh : DifferentiableAt ℝ h x)
    (hφ : ContDiffAt ℝ 2 φ x) (v : Phase) : HasFDerivAt (fun y => h y * fderiv ℝ φ y v)
      (h x • fderiv ℝ (dirDeriv v φ) x + fderiv ℝ φ x v • fderiv ℝ h x) x :=
  hh.hasFDerivAt.mul ((contDiffAt_dirDeriv (m := 1) hφ (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt

/-- The Levi form of `‖q‖²` on a vector `v` and its image `ξ` in the tangent space of the sphere. -/
theorem leviForm_planarStructure (hx : x.2 ≠ 0) (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) {v ξ : Phase} (hξ : planarStructure a b x v = ξ)
    (hv0 : fderiv ℝ (fun y : Phase => ‖y.1‖ ^ 2) x v = 0)
    (hξ0 : fderiv ℝ (fun y : Phase => ‖y.1‖ ^ 2) x ξ = 0) :
    leviForm (planarStructure a b) (fun y => ‖y.1‖ ^ 2) x v =
      2 * (fderiv ℝ level x ξ * fderiv ℝ (fun y : Phase => Real.log ‖y.2‖) x v -
          fderiv ℝ level x v * fderiv ℝ (fun y : Phase => Real.log ‖y.2‖) x ξ) +
        2 * (fderiv ℝ b x ξ * fderiv ℝ level x v - fderiv ℝ b x v * fderiv ℝ level x ξ) -
        2 * (fderiv ℝ (a * level + b) x ξ * ⟪direction x, v.1⟫ -
          fderiv ℝ (a * level + b) x v * ⟪direction x, ξ.1⟫) -
        2 * (a x * level x + b x) *
          (⟪fderiv ℝ direction x ξ, v.1⟫ - ⟪fderiv ℝ direction x v, ξ.1⟫) := by
  have hE (v : Phase) := eventuallyEq_of_mem ((isOpen_ne.preimage continuous_snd).mem_nhds hx)
    fun y (hy : y.2 ≠ 0) => fderiv_norm_sq_planarStructure (a := a) (b := b) hy v
  have h2 {φ : Phase → ℝ} (h : ContDiffAt ℝ ∞ φ x) : ContDiffAt ℝ 2 φ x :=
    mod_cast contDiffAt_infty.1 h 2
  have hz := h2 (contDiffAt_of_snd_ne_zero contDiffOn_level hx)
  have hL : ContDiffAt ℝ 2 (fun y : Phase => Real.log ‖y.2‖) x :=
    (h2 (contDiffAt_of_snd_ne_zero contDiffOn_norm_snd hx)).log (norm_ne_zero_iff.2 hx)
  have hf : ContDiffAt ℝ 2 (fun y : Phase => ‖y.1‖ ^ 2) x := contDiffAt_fst.norm_sq ℝ
  have hz' := hz.differentiableAt (by simp)
  have he := (contDiffAt_of_snd_ne_zero contDiffOn_direction hx).differentiableAt (by simp)
  have hD (v : Phase) := ((((hasFDerivAt_mul_fderiv hz' hL v).add
    (hasFDerivAt_mul_fderiv hb hz v)).const_mul 2).add (hasFDerivAt_mul_fderiv ha hf v)).sub
      ((((ha.mul hz').add hb).hasFDerivAt.mul
        (he.hasFDerivAt.inner ℝ (hasFDerivAt_const v.1 x))).const_mul 2)
  have hs {φ : Phase → ℝ} (h : ContDiffAt ℝ 2 φ x) :
      fderiv ℝ (dirDeriv v φ) x ξ = fderiv ℝ (dirDeriv ξ φ) x v := dirDeriv_comm h
  rw [leviForm, hξ, (hE v).fderiv_eq, (hE ξ).fderiv_eq]
  erw [(hD v).fderiv, (hD ξ).fderiv]
  simp [hs hL, hs hz, hs hf, hv0, hξ0]
  ring

/-- Balls are convex for a structure given by a matrix whose coefficients depend, in the directions
of the spheres, only on the level. -/
theorem isConvexAt_planarStructure (hx : x.2 ≠ 0) (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (hb0 : 0 < b x) (hg0 : 0 < a x * level x + b x) {β γ : ℝ}
    (hg : 0 < a x * level x + b x - γ * level x)
    (hβ : ∀ ζ, fderiv ℝ (fun y : Phase => ‖y.1‖ ^ 2) x ζ = 0 →
      fderiv ℝ b x ζ = β * fderiv ℝ level x ζ)
    (hγ : ∀ ζ, fderiv ℝ (fun y : Phase => ‖y.1‖ ^ 2) x ζ = 0 →
      fderiv ℝ (a * level + b) x ζ = γ * fderiv ℝ level x ζ) :
    IsConvexAt (planarStructure a b) (fun y => ‖y.1‖ ^ 2) x := by
  intro X hX h1 h2
  rw [leviForm_planarStructure hx ha hb rfl h1 h2, hβ _ h1, hβ _ h2, hγ _ h1, hγ _ h2]
  obtain ⟨σ, τ, v, w, hv, hw, rfl⟩ := exists_frameVector_eq hx X
  rw [planarStructure_frameVector hx _ _ hv hw] at h2 ⊢
  rw [fderiv_norm_sq_fst] at h1 h2
  simp only [frameVector, inner_add_right, inner_smul_right] at h1 h2
  rw [← level] at h1 h2
  have h3 : ⟪direction x, a x • v + b x • w⟫ = 0 := by
    simp [inner_add_right, inner_smul_right, hv, hw]
  have h4 : ⟪direction x, -(((1 + a x ^ 2) / b x) • v + a x • w)⟫ = 0 := by
    simp [inner_add_right, inner_smul_right, hv, hw]
  have h5 : ⟪x.1, v⟫ = -(σ * level x) := by linarith
  have h6 : ⟪x.1, w⟫ = (a x * σ - τ) * level x / b x := by
    rw [h5] at h2
    field_simp
    linarith
  have hpos : 0 < ((a x * level x + b x - γ * level x) * (σ ^ 2 + τ ^ 2) +
      (a x * level x + b x) * (‖v‖ ^ 2 + ‖a x • v + b x • w‖ ^ 2)) / b x := by
    refine div_pos ?_ hb0
    have h7 : 0 ≤ σ ^ 2 + τ ^ 2 := by positivity
    have h8 : 0 ≤ ‖v‖ ^ 2 + ‖a x • v + b x • w‖ ^ 2 := by positivity
    by_contra! h9
    have h10 := mul_nonneg hg.le h7
    have h11 := mul_nonneg hg0.le h8
    have h12 : σ ^ 2 + τ ^ 2 = 0 :=
      (mul_eq_zero.1 (le_antisymm (by linarith) h10)).resolve_left hg.ne'
    have h13 : ‖v‖ ^ 2 + ‖a x • v + b x • w‖ ^ 2 = 0 :=
      (mul_eq_zero.1 (le_antisymm (by linarith) h11)).resolve_left hg0.ne'
    obtain rfl : σ = 0 := by nlinarith
    obtain rfl : τ = 0 := by nlinarith
    obtain rfl : v = 0 := norm_eq_zero.1 (by nlinarith)
    obtain rfl : w = 0 := by simpa [hb0.ne'] using h13
    simp [frameVector] at hX
  rw [fderiv_log_norm_frameVector _ _ hx hw, fderiv_log_norm_frameVector _ _ hx h4,
    fderiv_level_frameVector _ _ hx hv hw, fderiv_level_frameVector _ _ hx h3 h4,
    fderiv_direction_frameVector _ _ hx hw, fderiv_direction_frameVector _ _ hx h4]
  refine (mul_pos two_pos hpos).trans_eq ?_
  have hv' : ⟪v, direction x⟫ = 0 := (real_inner_comm _ _).trans hv
  have hw' : ⟪w, direction x⟫ = 0 := (real_inner_comm _ _).trans hw
  have he : ⟪direction x, direction x⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_direction hx, one_pow]
  simp only [frameVector, inner_neg_left, inner_neg_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, ← real_inner_self_eq_norm_sq, hv, hw, hv', hw', he,
    h5, h6, real_inner_comm v w]
  field_simp
  ring

/-- **Balls are convex** for the structures between that of the quadric and the standard one. -/
theorem isConvexAt_quadricStructure {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (h : ∀ r, k r ∈ Icc (0 : ℝ) 1) (hx : x.2 ≠ 0) :
    IsConvexAt (quadricStructure fun q => k (‖q‖ ^ 2)) (fun y => ‖y.1‖ ^ 2) x := by
  set f : Phase → ℝ := fun y => ‖y.1‖ ^ 2 with hf
  set c : Phase → ℝ := fun y => √(1 + ‖foot y‖ ^ 2) with hc
  set κ : Phase → ℝ := fun y => k (f y) with hκ
  set b : Phase → ℝ := fun y => 1 - κ y + κ y * (c y + level y ^ 2 / c y) with hb
  set a : Phase → ℝ := fun y => -(κ y * level y / c y) with ha
  have hc0 (y : Phase) : c y ≠ 0 := (show 0 < c y by positivity).ne'
  have hcc : (fun y => c y * c y + level y * level y) =ᶠ[𝓝 x] fun y => 1 + f y := by
    filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hx] with y hy
    rw [hc, Real.mul_self_sqrt (by positivity), hf, foot, norm_sub_sq_real, norm_smul,
      norm_direction hy, inner_smul_right, ← level, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have sz := contDiffAt_of_snd_ne_zero contDiffOn_level hx
  have sc : ContDiffAt ℝ ∞ c x := contDiffAt_of_snd_ne_zero contDiffOn_sqrt_foot hx
  have sκ : ContDiffAt ℝ ∞ κ x := hk.contDiffAt.comp x (contDiffAt_fst.norm_sq ℝ)
  have dz := sz.differentiableAt (by simp)
  have dc := sc.differentiableAt (by simp)
  have dκ := sκ.differentiableAt (by simp)
  have df : DifferentiableAt ℝ f x := differentiableAt_fst.norm_sq ℝ
  have da : DifferentiableAt ℝ a x := ((sκ.mul sz).div sc (hc0 x)).neg.differentiableAt (by simp)
  have db : DifferentiableAt ℝ b x := ((contDiffAt_const.sub sκ).add
    (sκ.mul (sc.add ((sz.pow 2).div sc (hc0 x))))).differentiableAt (by simp)
  have e1 (ζ : Phase) (h0 : dirDeriv ζ f x = 0) : dirDeriv ζ κ x = 0 := by
    rw [hκ, dirDeriv_comp (hk.differentiable (by simp) (f x)) df, h0, map_zero]
  have e2 (ζ : Phase) (h0 : dirDeriv ζ f x = 0) :
      c x * dirDeriv ζ c x = -(level x * dirDeriv ζ level x) := by
    have := (dirDeriv_congr (e := ζ) hcc).eq_of_nhds
    rw [dirDeriv_add (dc.fun_mul dc) (dz.fun_mul dz), dirDeriv_mul dc dc, dirDeriv_mul dz dz,
      dirDeriv_add (differentiableAt_const _) df, h0] at this
    simp only [dirDeriv, fderiv_fun_const, Pi.zero_apply, zero_apply] at this ⊢
    linarith
  have e3 (ζ : Phase) (h0 : dirDeriv ζ f x = 0) :
      c x * dirDeriv ζ b x = (1 - κ x - b x) * dirDeriv ζ c x := by
    have h3 : (fun y => b y * c y + κ y * c y) =ᶠ[𝓝 x] fun y => c y + κ y * (1 + f y) := by
      filter_upwards [hcc] with y hy
      rw [← hy, hb]
      field_simp [hc0 y]
      ring
    have := (dirDeriv_congr (e := ζ) h3).eq_of_nhds
    rw [dirDeriv_add (db.fun_mul dc) (dκ.fun_mul dc), dirDeriv_mul db dc, dirDeriv_mul dκ dc,
      dirDeriv_add dc (dκ.fun_mul (df.const_add 1)), dirDeriv_mul dκ (df.const_add 1),
      dirDeriv_add (differentiableAt_const _) df, h0, e1 ζ h0] at this
    simp only [dirDeriv, fderiv_fun_const, Pi.zero_apply, zero_apply] at this ⊢
    linarith
  have h3 : a * level + b = fun y => 1 + (κ y * c y + (-1) * κ y) := by
    funext y
    simp only [Pi.add_apply, Pi.mul_apply, ha, hb]
    field_simp [hc0 y]
    ring
  have e4 (ζ : Phase) (h0 : dirDeriv ζ f x = 0) :
      dirDeriv ζ (a * level + b) x = κ x * dirDeriv ζ c x := by
    rw [h3, dirDeriv_add (differentiableAt_const _) ((dκ.fun_mul dc).fun_add (dκ.const_mul _)),
      dirDeriv_add (dκ.fun_mul dc) (dκ.const_mul _), dirDeriv_mul dκ dc,
      dirDeriv_mul (differentiableAt_const _) dκ, e1 ζ h0]
    simp [dirDeriv]
  have hc1 : 1 ≤ c x := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖foot x‖])
  have hκ0 := h (f x)
  have hg0 : 0 < a x * level x + b x := by
    have := congrFun h3 x
    simp only [Pi.add_apply, Pi.mul_apply] at this
    rw [this]
    nlinarith [hκ0.1, hκ0.2]
  have hb0 : 0 < b x := by
    have : 0 ≤ level x ^ 2 / c x := by positivity
    nlinarith [hκ0.1, hκ0.2]
  change IsConvexAt (planarStructure a b) f x
  refine isConvexAt_planarStructure (β := -((1 - κ x - b x) * level x / c x ^ 2)) (γ := a x) hx da
    db hb0 hg0 (by simpa using hb0) (fun ζ h0 => ?_) fun ζ h0 => ?_
  · have h1 := e2 ζ h0
    have h2 := e3 ζ h0
    simp only [dirDeriv] at h1 h2
    field_simp [hc0 x]
    linear_combination c x * h2 + (1 - κ x - b x) * h1
  · have h1 := e2 ζ h0
    have h2 := e4 ζ h0
    simp only [dirDeriv] at h1 h2
    rw [h2, ha]
    field_simp [hc0 x]
    linear_combination κ x * h1

end KnotContact

end
