/-
A diffeomorphism of three-space that moves the plane `x = c` onto the plane `x = 0` and maps the
unit circle of the plane `z = 0` onto itself.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Knot.SumPrinciple.BoxChart
import Canon.Lemmas.Knot.PlaneCircleComplement
import Canon.Knot.Standard
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The level shift

A knot in sum position is the unit circle of the plane `z = 0` in a slab `|x| < η` around the
plane `x = 0`, which cuts it at the two points `(0, ±1, 0)`.  Every plane `x = c` with `|c| < η`
cuts the knot in the same way.  This file constructs, for `|c| < η ≤ 1`, a diffeomorphism of `ℝ³`
with positive Jacobian determinant which is the identity outside the slab, carries the plane
`x = c` onto the plane `x = 0` and maps the unit circle onto itself:
`(x, y, z) ↦ (ξ x, y · m x, z)`, where `ξ` is an increasing diffeomorphism of the line with
`ξ c = 0` that is the identity outside `(-η, η)`, and `m x = √((1 - (ξ x)²) / (1 - x²))`.

## Main definitions

* `Knot.levelScale ξ`: the factor `m`.

## Main results

* `Knot.exists_levelReparam`: the diffeomorphism `ξ` of the line.
* `Knot.exists_levelShift`: the level shift, with the change of parameter that it induces on the
  unit circle.
-/

open scoped Manifold ContDiff Topology

namespace Knot

/-- For `|c| < η` some increasing diffeomorphism of the line maps `c` to `0` and is the identity
outside an interval `(-η₁, η₁)` with `0 < η₁ < η`. -/
theorem exists_levelReparam {c η : ℝ} (hc : |c| < η) :
    ∃ (ξ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (η₁ : ℝ), 0 < η₁ ∧ η₁ < η ∧ StrictMono ξ ∧
      (∀ t, 0 < deriv ξ t) ∧ ξ c = 0 ∧ ∀ t, η₁ ≤ |t| → ξ t = t := by
  have hc0 := abs_nonneg c
  have hcl := neg_abs_le c
  have hcu := le_abs_self c
  set η₁ : ℝ := (|c| + η) / 2 with hη₁
  have h1 : |c| < η₁ := by rw [hη₁]; linarith
  have h2 : η₁ < η := by rw [hη₁]; linarith
  obtain ⟨Φ₁, hm₁, hd₁, hl₁, hr₁, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := -η₁) (b := c) (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := -c) (by linarith) one_pos one_pos
    (by linarith)
  obtain ⟨Φ₂, hm₂, hd₂, hl₂, hr₂, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := 0) (b := η₁ - c) (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := c) (by linarith) one_pos one_pos
    (by linarith)
  have hs₁ : ContDiff ℝ ∞ Φ₁ := contMDiff_iff_contDiff.1 Φ₁.contMDiff
  have hs₂ : ContDiff ℝ ∞ Φ₂ := contMDiff_iff_contDiff.1 Φ₂.contMDiff
  refine ⟨Φ₁.trans Φ₂, η₁, by linarith, h2, fun s t hst => hm₂ (hm₁ hst), fun t => ?_, ?_,
    fun t ht => ?_⟩
  · have hcomp : deriv (Φ₂ ∘ Φ₁) t = deriv Φ₂ (Φ₁ t) * deriv Φ₁ t :=
      deriv_comp t (hs₂.differentiable (by simp) _) (hs₁.differentiable (by simp) _)
    change 0 < deriv (Φ₂ ∘ Φ₁) t
    rw [hcomp]
    exact mul_pos (hd₂ _) (hd₁ _)
  · change Φ₂ (Φ₁ c) = 0
    rw [hr₁ c le_rfl, hl₂ _ (by linarith)]
    ring
  · change Φ₂ (Φ₁ t) = t
    rcases le_abs'.1 ht with h | h
    · rw [hl₁ t h, hl₂ _ (by linarith)]
      ring
    · rw [hr₁ t (by linarith), hr₂ _ (by linarith)]
      ring

/-- The factor `m x = √(1 - (ξ x - x) (ξ x + x) / (1 - x²))` of the level shift.  Where
`|x| < 1` it is `√((1 - (ξ x)²) / (1 - x²))`, and it is `1` where `ξ x = x`. -/
noncomputable def levelScale (ξ : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (1 - (ξ x - x) * (ξ x + x) / (1 - x ^ 2))

section LevelScale

variable {ξ : ℝ → ℝ} {η₁ : ℝ}

/-- The factor of the level shift is `1` where `ξ` is the identity. -/
theorem levelScale_of_eq {x : ℝ} (h : ξ x = x) : levelScale ξ x = 1 := by
  simp [levelScale, h]

/-- An increasing map of the line that is the identity outside `(-η₁, η₁)` maps this interval
into itself. -/
theorem abs_lt_of_strictMono (hmono : StrictMono ξ) (hη₁ : 0 < η₁)
    (hid : ∀ t, η₁ ≤ |t| → ξ t = t) {x : ℝ} (hx : |x| < η₁) : |ξ x| < η₁ := by
  rw [abs_lt] at hx ⊢
  have h1 : ξ (-η₁) = -η₁ := hid _ (by rw [abs_neg, abs_of_pos hη₁])
  have h2 : ξ η₁ = η₁ := hid _ (by rw [abs_of_pos hη₁])
  exact ⟨h1 ▸ hmono hx.1, h2 ▸ hmono hx.2⟩

/-- The quantity under the square root of the factor of the level shift is positive. -/
theorem levelScale_radicand_pos (hmono : StrictMono ξ) (hη₁ : 0 < η₁) (hη₁1 : η₁ < 1)
    (hid : ∀ t, η₁ ≤ |t| → ξ t = t) (x : ℝ) :
    0 < 1 - (ξ x - x) * (ξ x + x) / (1 - x ^ 2) := by
  by_cases hx : η₁ ≤ |x|
  · simp [hid x hx]
  · rw [not_le] at hx
    have hξ := abs_lt.1 (abs_lt_of_strictMono hmono hη₁ hid hx)
    have hx' := abs_lt.1 hx
    have hden : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
    have hnum : 0 < 1 - ξ x ^ 2 := by nlinarith [hξ.1, hξ.2]
    have : 1 - (ξ x - x) * (ξ x + x) / (1 - x ^ 2) = (1 - ξ x ^ 2) / (1 - x ^ 2) := by
      field_simp
      ring
    rw [this]
    positivity

/-- The factor of the level shift is positive. -/
theorem levelScale_pos (hmono : StrictMono ξ) (hη₁ : 0 < η₁) (hη₁1 : η₁ < 1)
    (hid : ∀ t, η₁ ≤ |t| → ξ t = t) (x : ℝ) : 0 < levelScale ξ x :=
  Real.sqrt_pos.2 (levelScale_radicand_pos hmono hη₁ hη₁1 hid x)

/-- The defining property of the factor of the level shift: `m x ² (1 - x²) = 1 - (ξ x)²`. -/
theorem levelScale_sq_mul (hmono : StrictMono ξ) (hη₁ : 0 < η₁) (hη₁1 : η₁ < 1)
    (hid : ∀ t, η₁ ≤ |t| → ξ t = t) (x : ℝ) :
    levelScale ξ x ^ 2 * (1 - x ^ 2) = 1 - ξ x ^ 2 := by
  by_cases hx : η₁ ≤ |x|
  · rw [levelScale_of_eq (hid x hx), hid x hx]
    ring
  · rw [not_le] at hx
    have hx' := abs_lt.1 hx
    have hden : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
    rw [levelScale, Real.sq_sqrt (levelScale_radicand_pos hmono hη₁ hη₁1 hid x).le]
    field_simp
    ring

/-- The factor of the level shift is smooth. -/
theorem contDiff_levelScale (hξ : ContDiff ℝ ∞ ξ) (hmono : StrictMono ξ) (hη₁ : 0 < η₁)
    (hη₁1 : η₁ < 1) (hid : ∀ t, η₁ ≤ |t| → ξ t = t) : ContDiff ℝ ∞ (levelScale ξ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : |x| < 1
  · have hx' := abs_lt.1 hx
    have hden : (1 - x ^ 2) ≠ 0 := by nlinarith [hx'.1, hx'.2]
    have h1 : ContDiffAt ℝ ∞ (fun x : ℝ => 1 - (ξ x - x) * (ξ x + x) / (1 - x ^ 2)) x :=
      contDiffAt_const.sub ((((hξ.sub contDiff_id).mul (hξ.add contDiff_id)).contDiffAt).div
        (contDiffAt_const.sub (contDiffAt_id.pow 2)) hden)
    exact h1.sqrt (levelScale_radicand_pos hmono hη₁ hη₁1 hid x).ne'
  · rw [not_lt] at hx
    have hev : levelScale ξ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      have hopen : IsOpen {y : ℝ | η₁ < |y|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds (show η₁ < |x| by linarith)] with y hy
      exact levelScale_of_eq (hid y (le_of_lt hy))
    exact contDiffAt_const.congr_of_eventuallyEq hev

end LevelScale

/-- The inverse of a smooth change of parameter of the circle with positive derivative is a
change of parameter of the same kind. -/
theorem exists_inverse_reparam {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ t, 0 < deriv φ t)
    (hper : ∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧
      (∀ t, ψ (t + 2 * Real.pi) = ψ t + 2 * Real.pi) ∧ (∀ t, φ (ψ t) = t) ∧ ∀ t, ψ (φ t) = t := by
  -- `φ t - t` is periodic, hence bounded
  have hperiodic : Function.Periodic (fun t => φ t - t) (2 * Real.pi) := fun t => by
    change φ (t + 2 * Real.pi) - (t + 2 * Real.pi) = φ t - t
    rw [hper]
    ring
  obtain ⟨C, hC⟩ := (hperiodic.isBounded_of_continuous Real.two_pi_pos.ne'
    (hφ.continuous.sub continuous_id)).exists_norm_le
  have hC' : ∀ t, |φ t - t| ≤ C := fun t => hC _ ⟨t, rfl⟩
  have htop : Filter.Tendsto φ Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun t => by
      change t + -C ≤ φ t
      linarith [(abs_le.1 (hC' t)).1])
      (Filter.tendsto_atTop_add_const_right Filter.atTop (-C) Filter.tendsto_id)
  have hbot : Filter.Tendsto φ Filter.atBot Filter.atBot :=
    Filter.tendsto_atBot_mono (fun t => by
      change φ t ≤ t + C
      linarith [(abs_le.1 (hC' t)).2])
      (Filter.tendsto_atBot_add_const_right Filter.atBot C Filter.tendsto_id)
  set Ψ := SmoothReparam.diffeomorph φ hφ hpos htop hbot with hΨ
  have hΨφ : ∀ t, Ψ t = φ t := fun t => rfl
  have h1 : ∀ t, φ (Ψ.symm t) = t := fun t => Ψ.apply_symm_apply t
  have h2 : ∀ t, Ψ.symm (φ t) = t := fun t => Ψ.symm_apply_apply t
  have hψ : ContDiff ℝ ∞ Ψ.symm := contMDiff_iff_contDiff.1 Ψ.symm.contMDiff
  refine ⟨Ψ.symm, hψ, fun t => ?_, fun t => ?_, h1, h2⟩
  · have hcomp : deriv (φ ∘ Ψ.symm) t = deriv φ (Ψ.symm t) * deriv Ψ.symm t :=
      deriv_comp t (hφ.differentiable (by simp) _) (hψ.differentiable (by simp) _)
    have hid : φ ∘ Ψ.symm = id := funext h1
    rw [hid, deriv_id] at hcomp
    have h3 := hpos (Ψ.symm t)
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith
  · apply Ψ.injective
    change φ (Ψ.symm (t + 2 * Real.pi)) = φ (Ψ.symm t + 2 * Real.pi)
    rw [hper, h1, h1]

section LevelShift

variable (ξ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) {η₁ : ℝ}

/-- The level shift `(x, y, z) ↦ (ξ x, y · m x, z)` of an increasing diffeomorphism `ξ` of the
line which is the identity outside `(-η₁, η₁)`, where `η₁ < 1` and `m` is the factor
`Knot.levelScale ξ`. -/
noncomputable def levelShift (hmono : StrictMono ξ) (hη₁ : 0 < η₁) (hη₁1 : η₁ < 1)
    (hid : ∀ t, η₁ ≤ |t| → ξ t = t) :
    EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[ξ (p 0), p 1 * levelScale ξ (p 0), p 2]
  invFun q := !₂[ξ.symm (q 0), q 1 / levelScale ξ (ξ.symm (q 0)), q 2]
  left_inv p := by
    have hm := (levelScale_pos hmono hη₁ hη₁1 hid (p 0)).ne'
    ext i
    fin_cases i
    · simp
    · simp [hm]
    · simp
  right_inv q := by
    have hm := (levelScale_pos hmono hη₁ hη₁1 hid (ξ.symm (q 0))).ne'
    ext i
    fin_cases i
    · simp
    · simp [hm]
    · simp
  contMDiff_toFun := by
    have hξ : ContDiff ℝ ∞ ξ := contMDiff_iff_contDiff.1 ξ.contMDiff
    rw [contMDiff_iff_contDiff, contDiff_euclidean]
    intro i
    fin_cases i
    · exact hξ.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.mul
        ((contDiff_levelScale hξ hmono hη₁ hη₁1 hid).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  contMDiff_invFun := by
    have hξ : ContDiff ℝ ∞ ξ := contMDiff_iff_contDiff.1 ξ.contMDiff
    have hξ' : ContDiff ℝ ∞ ξ.symm := contMDiff_iff_contDiff.1 ξ.symm.contMDiff
    rw [contMDiff_iff_contDiff, contDiff_euclidean]
    intro i
    have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => ξ.symm (q 0) :=
      hξ'.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    fin_cases i
    · exact h0
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.div
        ((contDiff_levelScale hξ hmono hη₁ hη₁1 hid).comp h0)
        fun q => (levelScale_pos hmono hη₁ hη₁1 hid _).ne'
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff

variable {ξ} (hmono : StrictMono ξ) (hη₁ : 0 < η₁) (hη₁1 : η₁ < 1)
  (hid : ∀ t, η₁ ≤ |t| → ξ t = t)

/-- The formula of the level shift. -/
theorem levelShift_apply (p : EuclideanSpace ℝ (Fin 3)) :
    levelShift ξ hmono hη₁ hη₁1 hid p = !₂[ξ (p 0), p 1 * levelScale ξ (p 0), p 2] := rfl

/-- The level shift is the identity outside the slab `|x| < η₁`. -/
theorem levelShift_of_le {p : EuclideanSpace ℝ (Fin 3)} (hp : η₁ ≤ |p 0|) :
    levelShift ξ hmono hη₁ hη₁1 hid p = p := by
  rw [levelShift_apply, hid _ hp, levelScale_of_eq (hid _ hp)]
  ext i
  fin_cases i <;> simp

/-- The level shift maps the unit circle of the plane `z = 0` into itself. -/
theorem levelShift_unknotCurve_mem (t : ℝ) :
    levelShift ξ hmono hη₁ hη₁1 hid (unknotCurve t) ∈ Set.range unknotCurve := by
  rw [range_unknotCurve, levelShift_apply]
  refine ⟨?_, rfl⟩
  change ξ (Real.cos t) ^ 2 + (Real.sin t * levelScale ξ (Real.cos t)) ^ 2 = 1
  have h := levelScale_sq_mul hmono hη₁ hη₁1 hid (Real.cos t)
  have h2 := Real.sin_sq_add_cos_sq t
  nlinarith

/-- The Jacobian determinant of the level shift is positive. -/
theorem det_fderiv_levelShift_pos (p : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ (levelShift ξ hmono hη₁ hη₁1 hid) p).det := by
  set Λ := levelShift ξ hmono hη₁ hη₁1 hid with hΛ
  have hΛ1 : ContDiff ℝ ∞ Λ := contMDiff_iff_contDiff.1 Λ.contMDiff
  have hΛ2 : ContDiff ℝ ∞ Λ.symm := contMDiff_iff_contDiff.1 Λ.symm.contMDiff
  have hne : ∀ x, (fderiv ℝ Λ x).det ≠ 0 := fun x =>
    det_fderiv_ne_zero_of_leftInverse (hΛ2.differentiable (by simp) _)
      (hΛ1.differentiable (by simp) _) Λ.symm_apply_apply
  rcases forall_det_pos_or_forall_det_neg hΛ1 hne with h | h
  · exact h p
  · exfalso
    -- near the point `(2, 0, 0)` the level shift is the identity
    set p₀ : EuclideanSpace ℝ (Fin 3) := !₂[2, 0, 0] with hp₀
    have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 3) | η₁ < |q 0|} :=
      isOpen_lt continuous_const
        (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)
    have hp₀mem : p₀ ∈ {q : EuclideanSpace ℝ (Fin 3) | η₁ < |q 0|} := by
      change η₁ < |(2 : ℝ)|
      rw [abs_of_pos two_pos]
      linarith
    have hev : (Λ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =ᶠ[𝓝 p₀] id := by
      filter_upwards [hopen.mem_nhds hp₀mem] with q hq
      exact levelShift_of_le hmono hη₁ hη₁1 hid (le_of_lt hq)
    have h1 := h p₀
    rw [hev.fderiv_eq, fderiv_id] at h1
    have h2 : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).det = 1 := LinearMap.det_id
    rw [h2] at h1
    exact absurd h1 (by norm_num)

/-- The derivative of the level shift maps the vectors that are not parallel to the planes
`x = const` to such vectors. -/
theorem fderiv_levelShift_apply_zero_ne_zero (hd : ∀ t, deriv ξ t ≠ 0)
    (p : EuclideanSpace ℝ (Fin 3)) {w : EuclideanSpace ℝ (Fin 3)} (hw : w 0 ≠ 0) :
    fderiv ℝ (levelShift ξ hmono hη₁ hη₁1 hid) p w 0 ≠ 0 := by
  set Λ := levelShift ξ hmono hη₁ hη₁1 hid with hΛ
  have hΛ1 : ContDiff ℝ ∞ Λ := contMDiff_iff_contDiff.1 Λ.contMDiff
  have hξ : ContDiff ℝ ∞ ξ := contMDiff_iff_contDiff.1 ξ.contMDiff
  set P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) with hP
  have h1 : HasFDerivAt (fun q => P (Λ q)) (P.comp (fderiv ℝ Λ p)) p :=
    P.hasFDerivAt.comp p (hΛ1.differentiable (by simp) p).hasFDerivAt
  have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => ξ (P q)) (deriv ξ (P p) • P) p :=
    ((hξ.differentiable (by simp) (P p)).hasDerivAt).comp_hasFDerivAt p P.hasFDerivAt
  have h3 : P.comp (fderiv ℝ Λ p) = deriv ξ (P p) • P := h1.unique h2
  have h4 : fderiv ℝ Λ p w 0 = deriv ξ (p 0) * w 0 := congrArg (fun A => A w) h3
  rw [h4]
  exact mul_ne_zero (hd _) hw

end LevelShift

/-- **The level shift.**  For `|c| < η ≤ 1` some diffeomorphism `Λ` of `ℝ³` with positive
Jacobian determinant is the identity outside the slab `|x| < η`, carries every plane `x = const`
onto such a plane, the plane `x = c` onto the plane `x = 0`, respecting the order of the planes
and the transversality to them, and maps the unit circle of the plane `z = 0` onto itself: the
point with parameter `t` goes to the point with parameter `φ t`, for a smooth change of
parameter `φ` with inverse `ψ`. -/
theorem exists_levelShift {c η : ℝ} (hc : |c| < η) (hη : η ≤ 1) :
    ∃ (Λ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) (ξ φ ψ : ℝ → ℝ),
      (∀ p, 0 < (fderiv ℝ Λ p).det) ∧ StrictMono ξ ∧ ξ c = 0 ∧ (∀ x, η ≤ |x| → ξ x = x) ∧
      (∀ p, Λ p 0 = ξ (p 0)) ∧ (∀ p, η ≤ |p 0| → Λ p = p) ∧
      (∀ p w, w 0 ≠ 0 → fderiv ℝ Λ p w 0 ≠ 0) ∧
      ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧
      ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧ (∀ t, ψ (t + 2 * Real.pi) = ψ t + 2 * Real.pi) ∧
      (∀ t, φ (ψ t) = t) ∧ (∀ t, ψ (φ t) = t) ∧ ∀ t, Λ (unknotCurve t) = unknotCurve (φ t) := by
  obtain ⟨ξ, η₁, hη₁, hη₁η, hmono, hd, hξc, hid⟩ := exists_levelReparam hc
  have hη₁1 : η₁ < 1 := lt_of_lt_of_le hη₁η hη
  set Λ := levelShift ξ hmono hη₁ hη₁1 hid with hΛ
  have hΛ1 : ContDiff ℝ ∞ Λ := contMDiff_iff_contDiff.1 Λ.contMDiff
  -- the change of parameter on the unit circle
  have hrange : Set.range (unknot.mapDiffeo Λ 0) ⊆ Set.range (unknot 0) := by
    rintro _ ⟨t, rfl⟩
    exact levelShift_unknotCurve_mem hmono hη₁ hη₁1 hid t
  have hev : (fun t => Λ (unknotCurve t)) =ᶠ[𝓝 (0 : ℝ)] unknotCurve := by
    have hopen : IsOpen {t : ℝ | η₁ < Real.cos t} := isOpen_lt continuous_const Real.continuous_cos
    have hmem : (0 : ℝ) ∈ {t : ℝ | η₁ < Real.cos t} := by
      change η₁ < Real.cos 0
      rw [Real.cos_zero]
      exact hη₁1
    filter_upwards [hopen.mem_nhds hmem] with t ht
    refine levelShift_of_le hmono hη₁ hη₁1 hid ?_
    change η₁ ≤ |Real.cos t|
    exact le_trans (le_of_lt ht) (le_abs_self _)
  have horient : ∃ s t, unknot.mapDiffeo Λ 0 s = unknot 0 t ∧
      ∃ a : ℝ, 0 < a ∧ deriv (unknot.mapDiffeo Λ 0) s = a • deriv (unknot 0) t := by
    refine ⟨0, 0, hev.eq_of_nhds, 1, one_pos, ?_⟩
    rw [one_smul]
    exact hev.deriv_eq
  obtain ⟨φ, hφ, hφpos, hφper, hφΛ⟩ := Link.exists_reparam_of_range_subset (unknot.contDiff 0)
    (unknot.periodic 0) (unknot.deriv_ne_zero 0) (fun _ _ h => (unknot.injective h).2)
    ((unknot.mapDiffeo Λ).contDiff 0) ((unknot.mapDiffeo Λ).periodic 0)
    ((unknot.mapDiffeo Λ).deriv_ne_zero 0) (fun _ _ h => ((unknot.mapDiffeo Λ).injective h).2)
    hrange horient
  obtain ⟨ψ, hψ, hψpos, hψper, hφψ, hψφ⟩ := exists_inverse_reparam hφ hφpos hφper
  refine ⟨Λ, ξ, φ, ψ, det_fderiv_levelShift_pos hmono hη₁ hη₁1 hid, hmono, hξc,
    fun x hx => hid x (le_trans hη₁η.le hx), fun p => rfl,
    fun p hp => levelShift_of_le hmono hη₁ hη₁1 hid (le_trans hη₁η.le hp),
    fun p w hw =>
      fderiv_levelShift_apply_zero_ne_zero hmono hη₁ hη₁1 hid (fun t => (hd t).ne') p hw,
    hφ, hφpos, hφper, hψ, hψpos, hψper, hφψ, hψφ, hφΛ⟩

end Knot
