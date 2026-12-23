/-
Circles and lines of the plane `y = 0` as closed curves of the 3-sphere.
-/
import Canon.Lemmas.Knot.Stereographic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Circles and lines of a vertical plane in the 3-sphere

`conic x₀ z₀ R lam α β` is a closed curve of the unit sphere of `ℝ⁴`.  For `α = 1`, `β = 0` it is
the image of the circle `lam ((x - x₀)² + (z - z₀)²) = 2 R (z - z₀)` of the plane `y = 0`, and
for `lam = 0` of the line `β (x - x₀) + α (z - z₀) = 0` completed by the pole.  The formula is
smooth in the parameters and the angle together, so that circles may open up to lines.

## Main results

* `FloerLinks.GrigsbyNi.norm_conic`, `conic_eq_imp`, `deriv_conic_ne_zero`: an embedded
  closed curve on the sphere.
* `FloerLinks.GrigsbyNi.conic_meet`: the points of `ℝ³` on it.
-/

noncomputable section

open scoped ContDiff

namespace FloerLinks.GrigsbyNi

variable (x₀ z₀ R lam α β t : ℝ)

/-- The common denominator of the point of the conic. -/
def conicDenom : ℝ :=
  ((1 - Real.sin t) + lam ^ 2 * (1 + Real.sin t)) / 2

/-- The numerator of the first coordinate, counted from `x₀`. -/
def conicX : ℝ := -(R * α * Real.cos t)

/-- The numerator of the last coordinate, counted from `z₀`. -/
def conicZ : ℝ := R * (lam * (1 + Real.sin t) + β * Real.cos t)

/-- The numerator of the square of the distance from `(x₀, z₀)`. -/
def conicN : ℝ := 2 * R ^ 2 * (α ^ 2 + β ^ 2) * (1 + Real.sin t)

/-- The numerator of the square of the distance from the origin. -/
def conicE : ℝ :=
  (x₀ ^ 2 + z₀ ^ 2) * conicDenom lam t + 2 * (x₀ * conicX R α t + z₀ * conicZ R lam β t) +
    conicN R α β t

/-- The conic in the 3-sphere. -/
def conic : EuclideanSpace ℝ (Fin 4) :=
  (conicE x₀ z₀ R lam α β t + conicDenom lam t)⁻¹ •
    !₂[2 * (x₀ * conicDenom lam t + conicX R α t), 0,
      2 * (z₀ * conicDenom lam t + conicZ R lam β t),
      conicE x₀ z₀ R lam α β t - conicDenom lam t]

/-- The parameters of a circle or of a line. -/
structure IsConicParam : Prop where
  /-- The scale is not zero. -/
  scale : R ≠ 0
  /-- The direction is not zero. -/
  dir : 0 < α ^ 2 + β ^ 2
  /-- A line, or a circle touching the horizontal. -/
  kind : lam = 0 ∨ α = 1 ∧ β = 0

variable {x₀ z₀ R lam α β t}

/-- The denominator is not negative. -/
theorem conicDenom_nonneg : 0 ≤ conicDenom lam t := by
  have h1 := Real.sin_le_one t
  have h2 : 0 ≤ lam ^ 2 * (1 + Real.sin t) :=
    mul_nonneg (sq_nonneg _) (by linarith [Real.neg_one_le_sin t])
  rw [conicDenom]
  linarith

/-- The three numerators fit together. -/
theorem conicX_sq_add_conicZ_sq (h : IsConicParam R lam α β) :
    conicX R α t ^ 2 + conicZ R lam β t ^ 2 = conicN R α β t * conicDenom lam t := by
  have hc := Real.sin_sq_add_cos_sq t
  simp only [conicX, conicZ, conicN, conicDenom]
  rcases h.kind with rfl | ⟨rfl, rfl⟩
  · linear_combination (R ^ 2 * (α ^ 2 + β ^ 2)) * hc
  · linear_combination R ^ 2 * hc

/-- The numerator of the distance from the origin, times the denominator. -/
theorem conicE_mul_conicDenom (h : IsConicParam R lam α β) :
    conicE x₀ z₀ R lam α β t * conicDenom lam t =
      (x₀ * conicDenom lam t + conicX R α t) ^ 2 +
        (z₀ * conicDenom lam t + conicZ R lam β t) ^ 2 := by
  rw [conicE]
  linear_combination -(conicX_sq_add_conicZ_sq (t := t) h)

/-- The weight is positive. -/
theorem conicE_add_pos (h : IsConicParam R lam α β) :
    0 < conicE x₀ z₀ R lam α β t + conicDenom lam t := by
  rcases (conicDenom_nonneg (lam := lam) (t := t)).lt_or_eq with hd | hd
  · have h0 : 0 ≤ conicE x₀ z₀ R lam α β t := by
      refine nonneg_of_mul_nonneg_left ?_ hd
      rw [conicE_mul_conicDenom h]
      positivity
    linarith
  · have hd' := hd.symm
    rw [conicDenom, div_eq_zero_iff] at hd'
    have hd'' : (1 - Real.sin t) + lam ^ 2 * (1 + Real.sin t) = 0 :=
      hd'.resolve_right two_ne_zero
    have h1 : 0 ≤ lam ^ 2 * (1 + Real.sin t) :=
      mul_nonneg (sq_nonneg _) (by linarith [Real.neg_one_le_sin t])
    have hs : Real.sin t = 1 := by linarith [Real.sin_le_one t]
    have hl : lam = 0 := by simpa [hs] using hd''
    have hc : Real.cos t = 0 := by nlinarith [Real.sin_sq_add_cos_sq t]
    rw [← hd, conicE, ← hd]
    simp only [conicX, conicZ, conicN, hs, hc, hl, mul_zero, zero_mul, add_zero, neg_zero,
      zero_add]
    have := mul_pos (pow_two_pos_of_ne_zero h.scale) h.dir
    linarith

/-- The conic lies on the unit sphere. -/
theorem norm_conic (h : IsConicParam R lam α β) : ‖conic x₀ z₀ R lam α β t‖ = 1 := by
  have hw := conicE_add_pos (x₀ := x₀) (z₀ := z₀) (t := t) h
  have he := conicE_mul_conicDenom (x₀ := x₀) (z₀ := z₀) (t := t) h
  rw [conic, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hw), inv_mul_eq_one₀ hw.ne']
  refine (sq_eq_sq₀ hw.le (norm_nonneg _)).1 ?_
  rw [Knot.norm_sq_eq_sum_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination 4 * he

/-- The points of `ℝ³` on the conic lie on the circle or line. -/
theorem conic_meet (h : IsConicParam R lam α β) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : (Knot.stereoInv p : EuclideanSpace ℝ (Fin 4)) = conic x₀ z₀ R lam α β t) :
    p 1 = 0 ∧
      (lam = 0 → β * (p 0 - x₀) + α * (p 2 - z₀) = 0) ∧
      (α = 1 → β = 0 → lam * ((p 0 - x₀) ^ 2 + (p 2 - z₀) ^ 2) = 2 * R * (p 2 - z₀)) := by
  have hw := conicE_add_pos (x₀ := x₀) (z₀ := z₀) (t := t) h
  set d := conicDenom lam t with hd
  set w := conicE x₀ z₀ R lam α β t + d with hwdef
  have hs : 0 < ‖p‖ ^ 2 + 1 := by positivity
  rw [Knot.stereoInv_apply, conic] at hp
  have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 0) hp
  have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 1) hp
  have h2 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 2) hp
  have h3 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 3) hp
  simp only [PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    smul_eq_mul, ← hd, mul_zero] at h0 h1 h2 h3
  rw [← hwdef, inv_mul_eq_div, div_eq_div_iff hs.ne' hw.ne'] at h0 h2 h3
  have hdw : w = d * (‖p‖ ^ 2 + 1) := by linarith
  have hd0 : d ≠ 0 := fun e => by rw [e, zero_mul] at hdw; exact hw.ne' hdw
  have hp1 : p 1 = 0 := by simpa [hs.ne'] using h1
  have ha : (p 0 - x₀) * d = conicX R α t :=
    mul_right_cancel₀ hs.ne' (by linear_combination (1 / 2) * h0 - p 0 * hdw)
  have hb : (p 2 - z₀) * d = conicZ R lam β t :=
    mul_right_cancel₀ hs.ne' (by linear_combination (1 / 2) * h2 - p 2 * hdw)
  refine ⟨hp1, fun hl => mul_right_cancel₀ hd0 ?_, fun hα hβ => ?_⟩
  · rw [zero_mul, add_mul, mul_assoc, ha, mul_assoc, hb, hl]
    simp only [conicX, conicZ]
    ring
  · refine mul_right_cancel₀ (mul_ne_zero hd0 hd0) ?_
    have hN := conicX_sq_add_conicZ_sq (t := t) h
    rw [← ha, ← hb] at hN
    have hZ : conicZ R lam β t = R * (lam * (1 + Real.sin t)) := by simp [conicZ, hβ]
    have hN' : conicN R α β t = 2 * R ^ 2 * (1 + Real.sin t) := by simp [conicN, hα, hβ]
    linear_combination lam * hN - 2 * R * d * hb + lam * d * hN' - 2 * R * d * hZ

/-- Proportional numerators come from one angle. -/
theorem conic_linear_inj (h : IsConicParam R lam α β) {t' k : ℝ}
    (hd : conicDenom lam t = k * conicDenom lam t')
    (hX : conicX R α t = k * conicX R α t') (hZ : conicZ R lam β t = k * conicZ R lam β t')
    (hN : conicN R α β t = k * conicN R α β t') :
    Real.cos t = Real.cos t' ∧ Real.sin t = Real.sin t' := by
  have hR := h.scale
  have hN0 : 2 * R ^ 2 * (α ^ 2 + β ^ 2) ≠ 0 := by
    have := h.dir
    positivity
  have hs : 1 + Real.sin t = k * (1 + Real.sin t') :=
    mul_left_cancel₀ hN0 (by simp only [conicN] at hN; linear_combination hN)
  have hs' : 1 - Real.sin t = k * (1 - Real.sin t') := by
    simp only [conicDenom] at hd
    linear_combination 2 * hd - lam ^ 2 * hs
  have hk : k = 1 := by linarith
  subst hk
  refine ⟨?_, by linarith⟩
  simp only [conicX, one_mul] at hX
  simp only [conicZ, one_mul] at hZ
  have hα : α * Real.cos t = α * Real.cos t' := mul_left_cancel₀ hR (by linarith)
  have hβ : β * Real.cos t = β * Real.cos t' :=
    mul_left_cancel₀ hR (by linear_combination hZ - R * lam * hs)
  refine mul_left_cancel₀ h.dir.ne' ?_
  linear_combination α * hα + β * hβ

/-- The conic passes once through each of its points. -/
theorem conic_eq_imp (h : IsConicParam R lam α β) {t' : ℝ}
    (he : conic x₀ z₀ R lam α β t = conic x₀ z₀ R lam α β t') :
    ∃ k : ℤ, t - t' = k * (2 * Real.pi) := by
  have hw := conicE_add_pos (x₀ := x₀) (z₀ := z₀) (t := t) h
  have hw' := conicE_add_pos (x₀ := x₀) (z₀ := z₀) (t := t') h
  set w := conicE x₀ z₀ R lam α β t + conicDenom lam t with hwdef
  set w' := conicE x₀ z₀ R lam α β t' + conicDenom lam t' with hwdef'
  simp only [conic, ← hwdef, ← hwdef'] at he
  have key : ∀ i, (!₂[2 * (x₀ * conicDenom lam t + conicX R α t), 0,
      2 * (z₀ * conicDenom lam t + conicZ R lam β t),
      conicE x₀ z₀ R lam α β t - conicDenom lam t] : EuclideanSpace ℝ (Fin 4)) i =
      w / w' * (!₂[2 * (x₀ * conicDenom lam t' + conicX R α t'), 0,
      2 * (z₀ * conicDenom lam t' + conicZ R lam β t'),
      conicE x₀ z₀ R lam α β t' - conicDenom lam t'] : EuclideanSpace ℝ (Fin 4)) i := fun i => by
    have := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y i) he
    simp only [PiLp.smul_apply, smul_eq_mul] at this
    rw [div_eq_mul_inv, mul_assoc, ← this, mul_inv_cancel_left₀ hw.ne']
  have h0 := key 0
  have h2 := key 2
  have h3 := key 3
  simp only [Matrix.cons_val_zero, Matrix.cons_val] at h0 h2 h3
  have hkw : w = w / w' * w' := (div_mul_cancel₀ _ hw'.ne').symm
  set k := w / w' with hk
  rw [hwdef, hwdef'] at hkw
  have hd : conicDenom lam t = k * conicDenom lam t' := by linarith
  have hX : conicX R α t = k * conicX R α t' := by linear_combination (1 / 2) * h0 - x₀ * hd
  have hZ : conicZ R lam β t = k * conicZ R lam β t' := by
    linear_combination (1 / 2) * h2 - z₀ * hd
  have hE : conicE x₀ z₀ R lam α β t = k * conicE x₀ z₀ R lam α β t' := by linarith
  have hN : conicN R α β t = k * conicN R α β t' := by
    simp only [conicE] at hE
    linear_combination hE - (x₀ ^ 2 + z₀ ^ 2) * hd - 2 * x₀ * hX - 2 * z₀ * hZ
  obtain ⟨hc, hs⟩ := conic_linear_inj h hd hX hZ hN
  obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  exact ⟨j, by rw [hj]; ring⟩

/-- The conic is periodic. -/
theorem periodic_conic : Function.Periodic (conic x₀ z₀ R lam α β) (2 * Real.pi) := fun t => by
  simp only [conic, conicE, conicDenom, conicX, conicZ, conicN, Real.sin_add_two_pi,
    Real.cos_add_two_pi]

/-- A family of conics is smooth as soon as its parameters are. -/
theorem contDiff_conic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {fx fz fR fl fa fb ft : E → ℝ} (hx : ContDiff ℝ ∞ fx) (hz : ContDiff ℝ ∞ fz)
    (hR : ContDiff ℝ ∞ fR) (hl : ContDiff ℝ ∞ fl) (ha : ContDiff ℝ ∞ fa) (hb : ContDiff ℝ ∞ fb)
    (ht : ContDiff ℝ ∞ ft) (h : ∀ v, IsConicParam (fR v) (fl v) (fa v) (fb v)) :
    ContDiff ℝ ∞ fun v => conic (fx v) (fz v) (fR v) (fl v) (fa v) (fb v) (ft v) := by
  have hw : ∀ v, conicE (fx v) (fz v) (fR v) (fl v) (fa v) (fb v) (ft v) +
      conicDenom (fl v) (ft v) ≠ 0 := fun v => (conicE_add_pos (h v)).ne'
  simp only [conic, conicE, conicDenom, conicX, conicZ, conicN] at hw ⊢
  refine ContDiff.smul (ContDiff.inv (by fun_prop) hw) ((contDiff_piLp 2).2 fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The conic is immersed. -/
theorem deriv_conic_ne_zero (h : IsConicParam R lam α β) (t : ℝ) :
    deriv (conic x₀ z₀ R lam α β) t ≠ 0 := by
  intro hY
  have hC : ContDiff ℝ ∞ (conic x₀ z₀ R lam α β) :=
    contDiff_conic contDiff_const contDiff_const contDiff_const contDiff_const contDiff_const
      contDiff_const contDiff_id fun _ => h
  have hY' : HasDerivAt (conic x₀ z₀ R lam α β) 0 t :=
    hY ▸ ((hC.differentiable (by simp)) t).hasDerivAt
  set c := Real.cos t with hc
  set σ := Real.sin t with hσ
  have hd : HasDerivAt (conicDenom lam) ((-c + lam ^ 2 * c) / 2) t :=
    (((Real.hasDerivAt_sin t).const_sub 1).add
      (((Real.hasDerivAt_sin t).const_add 1).const_mul (lam ^ 2))).div_const 2
  have hX : HasDerivAt (conicX R α) (R * α * σ) t := by
    exact ((Real.hasDerivAt_cos t).const_mul (R * α)).neg.congr_deriv (by rw [hσ]; ring)
  have hZ : HasDerivAt (conicZ R lam β) (R * (lam * c + β * -σ)) t :=
    ((((Real.hasDerivAt_sin t).const_add 1).const_mul lam).add
      ((Real.hasDerivAt_cos t).const_mul β)).const_mul R
  have hN : HasDerivAt (conicN R α β) (2 * R ^ 2 * (α ^ 2 + β ^ 2) * c) t :=
    ((Real.hasDerivAt_sin t).const_add 1).const_mul _
  have hE : HasDerivAt (conicE x₀ z₀ R lam α β)
      ((x₀ ^ 2 + z₀ ^ 2) * ((-c + lam ^ 2 * c) / 2) +
        2 * (x₀ * (R * α * σ) + z₀ * (R * (lam * c + β * -σ))) +
        2 * R ^ 2 * (α ^ 2 + β ^ 2) * c) t :=
    ((hd.const_mul _).add (((hX.const_mul x₀).add (hZ.const_mul z₀)).const_mul 2)).add hN
  have hw : HasDerivAt (fun t => conicE x₀ z₀ R lam α β t + conicDenom lam t) _ t := hE.add hd
  have hwpos : ∀ s, conicE x₀ z₀ R lam α β s + conicDenom lam s ≠ 0 := fun s =>
    (conicE_add_pos h).ne'
  have hcoord := fun i =>
    (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp_hasDerivAt t hY'
  have key : ∀ (i : Fin 4) (φ : ℝ → ℝ) (φ' : ℝ), HasDerivAt φ φ' t →
      (∀ s, φ s = (conicE x₀ z₀ R lam α β s + conicDenom lam s) * conic x₀ z₀ R lam α β s i) →
      φ' * (conicE x₀ z₀ R lam α β t + conicDenom lam t) =
        ((x₀ ^ 2 + z₀ ^ 2) * ((-c + lam ^ 2 * c) / 2) +
          2 * (x₀ * (R * α * σ) + z₀ * (R * (lam * c + β * -σ))) +
          2 * R ^ 2 * (α ^ 2 + β ^ 2) * c + (-c + lam ^ 2 * c) / 2) * φ t := by
    intro i φ φ' hφ hφe
    have h1 := hw.mul (hcoord i)
    simp only [map_zero, mul_zero, add_zero, Function.comp_apply, PiLp.proj_apply] at h1
    have h2 := hφ.unique (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hφe))
    rw [h2, hφe t]
    ring
  have hval : ∀ (s : ℝ) (i : Fin 4),
      (conicE x₀ z₀ R lam α β s + conicDenom lam s) * conic x₀ z₀ R lam α β s i =
      (!₂[2 * (x₀ * conicDenom lam s + conicX R α s), 0,
        2 * (z₀ * conicDenom lam s + conicZ R lam β s),
        conicE x₀ z₀ R lam α β s - conicDenom lam s] : EuclideanSpace ℝ (Fin 4)) i :=
    fun s i => by
      rw [conic, PiLp.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (hwpos s)]
  have k0 := key 0 _ _ (((hd.const_mul x₀).add hX).const_mul 2) fun s => by simp [hval]
  have k2 := key 2 _ _ (((hd.const_mul z₀).add hZ).const_mul 2) fun s => by simp [hval]
  have k3 := key 3 _ _ (hE.sub hd) fun s => by simp [hval]
  simp only [Pi.add_apply, Pi.sub_apply] at k0 k2 k3
  set W := conicE x₀ z₀ R lam α β t + conicDenom lam t with hW
  set W' := (x₀ ^ 2 + z₀ ^ 2) * ((-c + lam ^ 2 * c) / 2) +
          2 * (x₀ * (R * α * σ) + z₀ * (R * (lam * c + β * -σ))) +
          2 * R ^ 2 * (α ^ 2 + β ^ 2) * c + (-c + lam ^ 2 * c) / 2 with hW'
  have hW0 : W ≠ 0 := hwpos t
  have hdd : (-c + lam ^ 2 * c) / 2 * W = W' * conicDenom lam t := by
    linear_combination (-1 / 2) * k3 - W / 2 * hW' + W' / 2 * hW
  have hXX : R * α * σ * W = W' * conicX R α t := by linear_combination (1 / 2) * k0 - x₀ * hdd
  have hZZ : R * (lam * c + β * -σ) * W = W' * conicZ R lam β t := by
    linear_combination (1 / 2) * k2 - z₀ * hdd
  have hNN : 2 * R ^ 2 * (α ^ 2 + β ^ 2) * c * W = W' * conicN R α β t := by
    have hEE : ((x₀ ^ 2 + z₀ ^ 2) * ((-c + lam ^ 2 * c) / 2) +
        2 * (x₀ * (R * α * σ) + z₀ * (R * (lam * c + β * -σ))) +
        2 * R ^ 2 * (α ^ 2 + β ^ 2) * c) * W = W' * conicE x₀ z₀ R lam α β t := by
      linear_combination k3 + hdd
    simp only [conicE] at hEE
    linear_combination hEE - (x₀ ^ 2 + z₀ ^ 2) * hdd - 2 * x₀ * hXX - 2 * z₀ * hZZ
  have hdir := h.dir
  have hR := h.scale
  have hN0 : 2 * R ^ 2 * (α ^ 2 + β ^ 2) ≠ 0 := by positivity
  have hp : c * W = W' * (1 + σ) :=
    mul_left_cancel₀ hN0 (by simp only [conicN] at hNN; linear_combination hNN)
  have hm : -c * W = W' * (1 - σ) := by
    simp only [conicDenom] at hdd
    linear_combination 2 * hdd - lam ^ 2 * hp
  have hk0 : W' = 0 := by linarith
  rw [hk0] at hp hXX hZZ
  simp only [zero_mul, mul_eq_zero, hW0, hR, or_false, false_or] at hp hXX hZZ
  rw [hp] at hZZ
  have hσ0 : σ = 0 := by
    simp only [mul_zero, zero_add, mul_eq_zero, neg_eq_zero] at hZZ
    rcases hXX with hα | h0
    · rcases hZZ with hβ | h0
      · simp [hα, hβ] at hdir
      · exact h0
    · exact h0
  have := Real.sin_sq_add_cos_sq t
  rw [← hc, ← hσ, hp, hσ0] at this
  norm_num at this

end FloerLinks.GrigsbyNi
