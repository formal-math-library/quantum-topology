/-
Every end link is shown by a standard framed link.
-/
import Canon.Lemmas.Lasagna.SphereSquare.EndLinkModel.PointPaths
import Canon.Lemmas.Lasagna.SphereSquare.EndLinkModel.RayFamily
import Canon.Lemmas.Lasagna.SphereSquare.EndLinkModel.StandardLink
import Canon.Lemmas.Lasagna.SphereSquare.NormalForm

/-!
# End links in standard position

Along a strand of an end link the second coordinate of `ℂ²` is a function of the first, `e` on the
unit circle, of the form `e² (s ρ² ē + z) / (1 - s z e)` with `s = 1`; along a meridian the first
coordinate is constant.  Letting `s` go to `0` while the numbers `z` and the places of the
meridians move without collision to their standard values deforms the link to the standard one,
whose rays are those of the torus in page coordinates.

## Main results

* `Lasagna.SphereSquare.EndData.exists_isShownBy_standardFramed`: an end link is shown by the
  standard framed link with its signs.
-/

open scoped Manifold ContDiff ComplexConjugate Topology Real
open Metric Set

noncomputable section

namespace Lasagna.EndLinkModel

open SphereSquare (complexCoords unitPoint)

/-- The height over `e` of a moving strand with number `z`. -/
def strandHeight (ρ s : ℝ) (z e : ℂ) : ℂ :=
  e ^ 2 * (((s * ρ ^ 2 : ℝ) : ℂ) * conj e + z) / (1 - (s : ℂ) * z * e)

/-- The field over `e` of a moving strand with number `z` and vector `w`. -/
def strandSpeed (ρ s : ℝ) (z w e : ℂ) : ℂ :=
  e ^ 2 * w * ((1 + s ^ 2 * ρ ^ 2 : ℝ) : ℂ) / (1 - (s : ℂ) * z * e) ^ 2

/-- The denominator of a strand is at least `2 / 3`. -/
theorem two_thirds_le_norm {s : ℝ} {z e : ℂ} (hs : 0 ≤ s) (he : ‖e‖ = 1) (h : s * ‖z‖ ≤ 1 / 3) :
    2 / 3 ≤ ‖1 - (s : ℂ) * z * e‖ := by
  have h1 : ‖(s : ℂ) * z * e‖ ≤ 1 / 3 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs, he, mul_one]
    exact h
  have := norm_sub_norm_le (1 : ℂ) ((s : ℂ) * z * e)
  rw [norm_one] at this
  linarith

/-- The denominator of a strand is not zero. -/
theorem strandDenominator_ne_zero {s : ℝ} {z e : ℂ} (hs : 0 ≤ s) (he : ‖e‖ = 1)
    (h : s * ‖z‖ ≤ 1 / 3) : 1 - (s : ℂ) * z * e ≠ 0 := fun e0 => by
  have := two_thirds_le_norm hs he h
  norm_num [e0] at this

/-- A moving strand stays low. -/
theorem norm_strandHeight_lt {ρ s : ℝ} {z e : ℂ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1 / 4) (hs : 0 ≤ s)
    (hs' : s ≤ 1) (he : ‖e‖ = 1) (hz : ‖z‖ ≤ 4 / 5) (h : s * ‖z‖ ≤ 1 / 3) :
    ‖strandHeight ρ s z e‖ < 3 / 2 := by
  have hd := two_thirds_le_norm hs he h
  rw [strandHeight, norm_div, norm_mul, norm_pow, he, one_pow, one_mul,
    div_lt_iff₀ (by linarith)]
  have hn : ‖((s * ρ ^ 2 : ℝ) : ℂ) * conj e + z‖ ≤ 1 / 16 + 4 / 5 := by
    refine (norm_add_le _ _).trans (add_le_add ?_ hz)
    rw [norm_mul, Complex.norm_real, Complex.norm_conj, he, mul_one,
      Real.norm_of_nonneg (by positivity)]
    nlinarith
  linarith

/-- Different numbers give different heights. -/
theorem strandHeight_injective {ρ s : ℝ} {z z' e : ℂ} (hs : 0 ≤ s) (he : ‖e‖ = 1)
    (h : s * ‖z‖ ≤ 1 / 3) (h' : s * ‖z'‖ ≤ 1 / 3)
    (heq : strandHeight ρ s z e = strandHeight ρ s z' e) : z = z' := by
  have hd := strandDenominator_ne_zero hs he h
  have hd' := strandDenominator_ne_zero hs he h'
  have he0 : e ≠ 0 := fun h0 => by simp [h0] at he
  have hec : conj e * e = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, he]
    simp
  simp only [strandHeight] at heq
  rw [div_eq_div_iff hd hd'] at heq
  have h2 : e ^ 2 * ((z - z') * ((1 + s ^ 2 * ρ ^ 2 : ℝ) : ℂ)) = 0 := by
    push_cast at heq ⊢
    linear_combination heq - e ^ 2 * (z - z') * ((s : ℂ) ^ 2 * (ρ : ℂ) ^ 2) * hec
  have hk : ((1 + s ^ 2 * ρ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    positivity
  exact sub_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left
    (pow_ne_zero 2 he0))).resolve_right hk)

/-- The field of a moving strand is not zero. -/
theorem strandSpeed_ne_zero {ρ s : ℝ} {z w e : ℂ} (hs : 0 ≤ s) (he : ‖e‖ = 1)
    (h : s * ‖z‖ ≤ 1 / 3) (hw : w ≠ 0) : strandSpeed ρ s z w e ≠ 0 := by
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 fun h0 => ?_) hw) ?_)
    (pow_ne_zero 2 (strandDenominator_ne_zero hs he h))
  · simp [h0] at he
  · rw [Complex.ofReal_ne_zero]
    positivity

/-- The unit circle at the angle `σ t`. -/
def circleAt (σ t : ℝ) : ℂ := Complex.exp ((σ * t : ℝ) * Complex.I)

/-- The velocity on the unit circle. -/
theorem hasDerivAt_circleAt (σ t : ℝ) :
    HasDerivAt (circleAt σ) ((σ : ℂ) * Complex.I * circleAt σ t) t := by
  have h1 : HasDerivAt (fun t : ℝ => ((σ * t : ℝ) : ℂ) * Complex.I) ((σ : ℂ) * Complex.I) t := by
    simpa using (((hasDerivAt_id t).const_mul σ).ofReal_comp).mul_const Complex.I
  exact h1.cexp.congr_deriv (mul_comm _ _)

/-- The unit circle has modulus one. -/
@[simp] theorem norm_circleAt (σ t : ℝ) : ‖circleAt σ t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Equal values on the unit circle come from angles that differ by whole turns. -/
theorem exists_int_of_circleAt_eq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {s t : ℝ}
    (h : circleAt σ s = circleAt σ t) : ∃ k : ℤ, s - t = k * (2 * π) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have him := congrArg Complex.im hk
  simp at him
  rcases hσ with rfl | rfl
  · exact ⟨k, by linarith⟩
  · exact ⟨-k, by push_cast; linarith⟩

/-- Multiples of a unit number and of `i` times it are independent over `ℝ`. -/
theorem coeff_eq_zero {σ : ℝ} (hσ : σ ≠ 0) {e : ℂ} (he : e ≠ 0) {a b : ℝ}
    (h : a • ((σ : ℂ) * Complex.I * e) + b • e = 0) : a = 0 ∧ b = 0 := by
  have h1 : ((a * σ : ℝ) * Complex.I + (b : ℂ)) * e = 0 := by
    rw [← h, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have h2 := (mul_eq_zero.1 h1).resolve_right he
  have hre := congrArg Complex.re h2
  have him := congrArg Complex.im h2
  simp at hre him
  exact ⟨him.resolve_right hσ, hre⟩

variable {k₁ k₂ : ℕ}

/-- The pair on the ray of the torus of radius `r` in page coordinates, seen in the mirrored
sphere, scaled by `k`. -/
def mirrorTorus (r k : ℝ) (q : ℝ × ℝ) : ℂ × ℂ :=
  (((k * √(1 - r ^ 2) : ℝ) : ℂ) * Complex.exp ((q.1 : ℝ) * Complex.I),
    -Complex.I * ((k * r : ℝ) : ℂ) * Complex.exp ((2 * q.1 - q.2 : ℝ) * Complex.I))

/-- The mirrored torus is the projection of its rays. -/
theorem stereoInv_mirror_torusMap {r k : ℝ} (hr : |r| < 1) (hk : 0 < k) (q : ℝ × ℝ) :
    Knot.stereoInv (Knot.mirrorMap (torusMap r q)) = unitPoint (mirrorTorus r k q) := by
  set w : ℂ := ⟨r * Real.cos q.2, r * Real.sin q.2⟩ with hw
  have hR : pageRadius w = √(1 - r ^ 2) := by
    unfold pageRadius
    congr 1
    simp only [w]
    linear_combination -r ^ 2 * Real.sin_sq_add_cos_sq q.2
  have hR0 : 0 < √(1 - r ^ 2) := Real.sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one r).2 hr))
  have hp : complexCoords.symm (mirrorTorus r k q) = k • (!₂[√(1 - r ^ 2) * Real.cos q.1,
      √(1 - r ^ 2) * Real.sin q.1, -turnIm q.1 w, -turnRe q.1 w] : EuclideanSpace ℝ (Fin 4)) := by
    ext i
    fin_cases i <;> simp [complexCoords, mirrorTorus, turnIm, turnRe, w, Complex.exp_re,
      Complex.exp_im, Real.cos_sub, Real.sin_sub] <;> ring
  have hn : ‖complexCoords.symm (mirrorTorus r k q)‖ = k := by
    rw [hp, norm_smul, Real.norm_of_nonneg hk.le]
    convert mul_one k
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [Knot.norm_sq_eq_sum_four]
    simp
    linear_combination turnRe_sq_add q.1 w + Real.sq_sqrt (by
      rw [sub_nonneg, sq_le_one_iff_abs_le_one]; exact hr.le : (0 : ℝ) ≤ 1 - r ^ 2) +
      √(1 - r ^ 2) ^ 2 * Real.sin_sq_add_cos_sq q.1 + r ^ 2 * Real.sin_sq_add_cos_sq q.2
  have hz : mirrorTorus r k q ≠ 0 := fun h => by
    rw [h, map_zero, norm_zero] at hn
    exact hk.ne hn
  refine Subtype.ext ?_
  rw [show (unitPoint (mirrorTorus r k q) : EuclideanSpace ℝ (Fin 4)) =
    ‖complexCoords.symm (mirrorTorus r k q)‖⁻¹ • complexCoords.symm (mirrorTorus r k q) by
      simp [unitPoint, hz], hn, hp, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
  have hv := coe_stereoInv_pagePoint q.1 (norm_torusMap_lt hr q.2 : ‖w‖ < 1)
  rw [Knot.stereoInv_apply] at hv ⊢
  have hnorm : ‖Knot.mirrorMap (torusMap r q)‖ = ‖torusMap r q‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    simp [Knot.norm_sq_eq_sum_three, Knot.mirrorMap_apply]
  rw [hnorm]
  have hv' : ∀ i, _ = _ := fun i => congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x i) hv
  ext i
  have h0 := hv' i
  fin_cases i <;> simp [Knot.mirrorMap_apply, torusMap, ← hw, hR] at h0 ⊢ <;>
    first | exact h0 | linear_combination -h0

/-- The vectors of the mirrored torus are those of its rays. -/
theorem tangentMap_mirror_torusMap {r k : ℝ} (hr : |r| < 1) (hk : 0 < k)
    (hoff : |r| ≠ 2 * √(1 - r ^ 2)) (q v : ℝ × ℝ) :
    tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv
        ⟨Knot.mirrorMap (torusMap r q), Knot.mirrorMap (fderiv ℝ (torusMap r) q v)⟩ =
      tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 3) unitPoint
        ⟨mirrorTorus r k q, fderiv ℝ (mirrorTorus r k) q v⟩ := by
  have hR0 : 0 < √(1 - r ^ 2) := Real.sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one r).2 hr))
  have hT : ContDiff ℝ ∞ (fun q => Knot.mirrorMap (torusMap r q)) :=
    Knot.mirrorMap.contDiff.comp (contDiff_torusMap hr)
  have hs : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) Knot.stereoInv x := fun x =>
    Knot.contMDiff_stereoInv.mdifferentiableAt (by simp)
  have he : (fun q => Knot.stereoInv (Knot.mirrorMap (torusMap r q))) =
      fun q => unitPoint (mirrorTorus r k q) := funext (stereoInv_mirror_torusMap hr hk)
  have hz : ‖(mirrorTorus r k q).2‖ ≠ 2 * ‖(mirrorTorus r k q).1‖ := by
    simp only [mirrorTorus, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_of_pos hk, abs_of_pos hR0,
      mul_left_comm (2 : ℝ)]
    exact fun h => hoff (mul_left_cancel₀ hk.ne' h)
  have hM : ContDiff ℝ ∞ (mirrorTorus r k) := by
    unfold mirrorTorus
    exact (contDiff_const.mul (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      contDiff_fst).mul contDiff_const))).prodMk (contDiff_const.mul (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_snd)).mul
        contDiff_const)))
  have hu : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡 3) unitPoint (mirrorTorus r k q) :=
    mdifferentiableAt_unitPoint hz
  have h1 := tangentMap_comp_at (I := 𝓘(ℝ, ℝ × ℝ)) (⟨q, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
    (hs _) ((hT.differentiable (by simp) q).mdifferentiableAt)
  have h2 := tangentMap_comp_at (I := 𝓘(ℝ, ℝ × ℝ)) (⟨q, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
    hu ((hM.differentiable (by simp) q).mdifferentiableAt)
  have e1 : tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun q => Knot.mirrorMap (torusMap r q)) ⟨q, v⟩ =
      ⟨Knot.mirrorMap (torusMap r q), Knot.mirrorMap (fderiv ℝ (torusMap r) q v)⟩ := by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (fun q => Knot.mirrorMap (torusMap
        r q)) q v = _
    rw [mfderiv_eq_fderiv]
    exact DFunLike.congr_fun ((Knot.mirrorMap.toContinuousLinearMap.hasFDerivAt.comp q
      ((contDiff_torusMap hr).differentiable (by simp) q).hasFDerivAt).fderiv) v
  have e2 : tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ × ℂ) (mirrorTorus r k) ⟨q, v⟩ =
      ⟨mirrorTorus r k q, fderiv ℝ (mirrorTorus r k) q v⟩ :=
    Bundle.TotalSpace.ext rfl (heq_of_eq (by rw [← mfderiv_eq_fderiv]; rfl))
  rw [e1] at h1
  rw [e2] at h2
  rw [← h1, ← h2]
  exact congrArg (fun f => tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f ⟨q, v⟩) he

/-- The differential of the mirrored torus. -/
theorem fderiv_mirrorTorus {r k : ℝ} (q v : ℝ × ℝ) :
    fderiv ℝ (mirrorTorus r k) q v = ((v.1 : ℂ) * Complex.I * (mirrorTorus r k q).1,
      ((2 * v.1 - v.2 : ℝ) : ℂ) * Complex.I * (mirrorTorus r k q).2) := by
  have hM : ContDiff ℝ ∞ (mirrorTorus r k) := by
    unfold mirrorTorus
    exact (contDiff_const.mul (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      contDiff_fst).mul contDiff_const))).prodMk (contDiff_const.mul (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_snd)).mul
        contDiff_const)))
  have hline : ∀ x y : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (((x + s * y : ℝ) : ℂ) * Complex.I))
      ((y : ℂ) * Complex.I * Complex.exp ((x : ℂ) * Complex.I)) 0 := fun x y => by
    have h := ((((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x).ofReal_comp.mul_const
      Complex.I).cexp
    simpa [mul_comm] using h
  have h1 : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have h2 := (hM.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have h3 : HasDerivAt (fun s : ℝ => mirrorTorus r k (q + s • v)) (_, _) 0 :=
    ((hline q.1 v.1).const_mul (((k * √(1 - r ^ 2) : ℝ) : ℂ))).prodMk
      (((hline (2 * q.1 - q.2) (2 * v.1 - v.2)).congr_of_eventuallyEq
        (f₁ := fun s : ℝ => Complex.exp (((2 * (q + s • v).1 - (q + s • v).2 : ℝ) : ℂ) * Complex.I))
        (.of_forall fun s => by simp; ring_nf)).const_mul (-Complex.I * ((k * r : ℝ) : ℂ)))
  rw [h2.unique h3]
  refine Prod.ext ?_ ?_ <;> simp [mirrorTorus] <;> ring

/-- The radius of the mirrored torus over that of the strand. -/
def strandScale : ℝ := (√(1 - ((√3)⁻¹) ^ 2))⁻¹

/-- The number of a strand in standard position. -/
def strandTarget (k₂ : ℕ) {k₁ : ℕ} (a : Fin k₁) : ℂ :=
  (mirrorTorus (√3)⁻¹ strandScale (0, strandPhase k₂ a)).2

/-- The place of a meridian in standard position. -/
def meridianTarget {k₂ : ℕ} (b : Fin k₂) : ℂ :=
  (mirrorTorus (19 / 20) (19 / 20)⁻¹ (meridianCentre b, 0)).1

/-- The values in standard position: the strands have modulus at most `3/4`, the meridians at
most `2/5`, and different components differ. -/
theorem target_props (k₁ k₂ : ℕ) :
    (∀ a : Fin k₁, ‖strandTarget k₂ a‖ ≤ 3 / 4 ∧ strandTarget k₂ a ≠ 0) ∧
      (∀ b : Fin k₂, ‖meridianTarget b‖ ≤ 2 / 5 ∧ meridianTarget b ≠ 0) ∧
      Function.Injective (strandTarget k₂ : Fin k₁ → ℂ) ∧
      Function.Injective (meridianTarget : Fin k₂ → ℂ) := by
  have hs : (√3 : ℝ)⁻¹ ^ 2 = 3⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have hq : √(1 - (√3 : ℝ)⁻¹ ^ 2) ^ 2 = 2 / 3 := by
    rw [Real.sq_sqrt] <;> rw [hs] <;> norm_num
  have hm : √(1 - (19 / 20 : ℝ) ^ 2) ^ 2 = 39 / 400 := by
    rw [Real.sq_sqrt] <;> norm_num
  have hm0 : 0 < √(1 - (19 / 20 : ℝ) ^ 2) := Real.sqrt_pos.2 (by norm_num)
  have hq0 : 0 < √(1 - (√3 : ℝ)⁻¹ ^ 2) := Real.sqrt_pos.2 (by rw [hs]; norm_num)
  have hq1 : √(1 - (3 : ℝ)⁻¹) ≠ 0 := by rw [← hs]; exact hq0.ne'
  refine ⟨fun a => ⟨?_, ?_⟩, fun b => ⟨?_, ?_⟩, fun a a' h => ?_, fun b b' h => ?_⟩
  · rw [strandTarget, mirrorTorus, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, strandScale,
      Real.norm_of_nonneg (by positivity)]
    refine (sq_le_sq₀ (by positivity) (by norm_num)).1 ?_
    rw [mul_pow, inv_pow, hq, hs]
    norm_num
  · simp [strandTarget, mirrorTorus, strandScale, hq1]
  · rw [meridianTarget, mirrorTorus, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
      mul_one, Real.norm_of_nonneg (by positivity)]
    refine (sq_le_sq₀ (by positivity) (by norm_num)).1 ?_
    rw [mul_pow, hm]
    norm_num
  · simp [meridianTarget, mirrorTorus, hm0.ne']
  · simp [strandTarget, mirrorTorus, strandScale, hq1] at h
    obtain ⟨l, hl⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have him := congrArg Complex.im hl
    simp at him
    have hsmall : 1 / (8000 * ((k₂ : ℝ) + 1)) ≤ 1 :=
      (div_le_one (by positivity)).2 (by nlinarith [(Nat.cast_nonneg k₂ : (0 : ℝ) ≤ k₂)])
    have := eq_zero_of_abs_lt (x := strandPhase k₂ a - strandPhase k₂ a') (k := -l)
      (by push_cast; linarith) (abs_lt.2
      ⟨by linarith [strandPhase_mem (k₂ := k₂) a, strandPhase_mem (k₂ := k₂) a', Real.pi_gt_three],
        by linarith [strandPhase_mem (k₂ := k₂) a, strandPhase_mem (k₂ := k₂) a',
          Real.pi_gt_three]⟩)
    rw [sub_eq_zero, strandPhase, strandPhase, div_left_inj' (by positivity),
      div_left_inj' (by positivity)] at this
    exact Fin.ext (by exact_mod_cast (add_right_cancel this : ((a : ℕ) : ℝ) = (a' : ℕ)))
  · simp [meridianTarget, mirrorTorus, hm0.ne'] at h
    obtain ⟨l, hl⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have him := congrArg Complex.im hl
    simp at him
    have := eq_zero_of_abs_lt (x := meridianCentre b - meridianCentre b') (k := l)
      (by linarith) (abs_lt.2
      ⟨by linarith [meridianCentre_mem b, meridianCentre_mem b'],
        by linarith [meridianCentre_mem b, meridianCentre_mem b']⟩)
    rw [sub_eq_zero, meridianCentre, meridianCentre, div_left_inj' (by positivity),
      mul_left_inj' (by positivity)] at this
    exact Fin.ext (by exact_mod_cast (add_right_cancel this : ((b : ℕ) : ℝ) = (b' : ℕ)))

end Lasagna.EndLinkModel

namespace Lasagna.SphereSquare.EndData

open EndLinkModel

variable {k₁ k₂ : ℕ} (D : EndData k₁ k₂)

/-- The number of a strand at the time `v` of the move to standard position, with bend `t`. -/
def movingNumber (t v : ℝ) (a : Fin k₁) : ℂ :=
  bentPoint t v (-((D.radius⁻¹ : ℂ) * D.fibre a)) (strandTarget k₂ a)

/-- The place of a meridian at the time `v` of the move to standard position, with bend `t`. -/
def movingPlace (t v : ℝ) (b : Fin k₂) : ℂ :=
  bentPoint t v ((D.radius⁻¹ : ℂ) * D.antidiag b) (meridianTarget b)

/-- The vector of a strand during the move. -/
def movingVec (v : ℝ) (a : Fin k₁) : ℂ :=
  turnPath v (-((D.radius⁻¹ : ℂ) * D.fibreVec a)) (-Complex.I * strandTarget k₂ a)

/-- The vector of a meridian during the move. -/
def movingPlaceVec (v : ℝ) (b : Fin k₂) : ℂ :=
  turnPath v ((D.radius⁻¹ : ℂ) * D.antidiagVec b) (Complex.I * meridianTarget b)

/-- The curves of the move to standard position. -/
def movingCurve (t t' v : ℝ) : Fin k₁ ⊕ Fin k₂ → ℝ → ℂ × ℂ
  | .inl a, θ => (circleAt (D.fibreSign a) θ,
      strandHeight D.radius⁻¹ (1 - v) (D.movingNumber t v a) (circleAt (D.fibreSign a) θ))
  | .inr b, θ => (D.movingPlace t' v b, circleAt (D.antidiagSign b) θ *
      Complex.exp ((v * (2 * meridianCentre b - π / 2) : ℝ) * Complex.I))

/-- The fields of the move to standard position. -/
def movingField (t v : ℝ) : Fin k₁ ⊕ Fin k₂ → ℝ → ℂ × ℂ
  | .inl a, θ => (0, strandSpeed D.radius⁻¹ (1 - v) (D.movingNumber t v a) (D.movingVec v a)
      (circleAt (D.fibreSign a) θ))
  | .inr b, _ => (D.movingPlaceVec v b, 0)

/-- The inverse radius. -/
theorem radius_inv_mem : 0 < D.radius⁻¹ ∧ D.radius⁻¹ ≤ 1 / 4 := by
  have h := D.four_lt_radius
  refine ⟨inv_pos.2 (by linarith), ?_⟩
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- The start of the move is the end link. -/
theorem movingCurve_zero (t t' : ℝ) (j : Fin k₁ ⊕ Fin k₂) :
    D.movingCurve t t' 0 j = D.endCurve j ∧ D.movingField t 0 j = D.endVec j := by
  have hρ : (D.radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [D.four_lt_radius])
  rcases j with a | b
  · constructor <;> funext θ <;> refine Prod.ext ?_ ?_
    · rfl
    swap
    · rfl
    all_goals
      set e := circleAt (D.fibreSign a) θ with he
      have hec : conj e * e = 1 := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, he, norm_circleAt]
        simp
      have hd : (1 : ℂ) + (D.radius : ℂ)⁻¹ * D.fibre a * e ≠ 0 := fun h => by
        have h' := congrArg (‖·‖) (eq_neg_of_add_eq_zero_right h)
        simp only [norm_mul, norm_inv, norm_neg, norm_one, Complex.norm_real, he, norm_circleAt,
          mul_one, Real.norm_of_nonneg (by linarith [D.four_lt_radius] : (0 : ℝ) ≤ D.radius)] at h'
        have := D.fibre_lt a
        field_simp at h'
        rw [div_eq_one_iff_eq (by linarith [D.four_lt_radius])] at h'
        linarith [norm_nonneg (D.fibre a)]
      have he0 : e ≠ 0 := fun h => by simp [h] at hec
      have hce : conj e ≠ 0 := fun h => by simp [h] at hec
      simp only [movingCurve, movingField, endCurve, endVec, movingNumber, movingVec,
        strandHeight, strandSpeed, endHeight, bentPoint_zero, turnPath_zero]
      change _ = _
      simp only [← show circleAt (D.fibreSign a) θ =
        Complex.exp ((D.fibreSign a * θ : ℝ) * Complex.I) from rfl, ← he]
      simp only [map_mul, map_inv₀, Complex.conj_conj, Complex.conj_ofReal]
      push_cast
      rw [show (1 : ℂ) - (1 - 0) * -((D.radius : ℂ)⁻¹ * D.fibre a) * e =
        1 + (D.radius : ℂ)⁻¹ * D.fibre a * e by ring, show D.fibre a * ((D.radius : ℂ)⁻¹ * e) + 1 =
        1 + (D.radius : ℂ)⁻¹ * D.fibre a * e by ring]
      generalize (1 : ℂ) + (D.radius : ℂ)⁻¹ * D.fibre a * e = m at hd ⊢
      field_simp
      first
      | linear_combination (conj e - (D.radius : ℂ) * D.fibre a) * hec
      | linear_combination -(D.fibreVec a * (D.radius : ℂ) ^ 2) * hec
  · constructor <;> funext θ <;> refine Prod.ext ?_ ?_ <;>
      simp [movingCurve, movingField, endCurve, endVec, movingPlace, movingPlaceVec, circleAt]

/-- The end of the move runs along the standard torus. -/
theorem movingCurve_one (t t' : ℝ) (σ : Fin k₁ ⊕ Fin k₂ → Bool)
    (hσ : ∀ j, signOf (σ j) = Sum.elim D.fibreSign D.antidiagSign j) (j : Fin k₁ ⊕ Fin k₂) (θ : ℝ) :
    D.movingCurve t t' 1 j θ = mirrorTorus (componentRadius j)
        (Sum.elim (fun _ => strandScale) (fun _ => (19 / 20)⁻¹) j) (componentPath σ j θ) ∧
      D.movingField t 1 j θ = fderiv ℝ (mirrorTorus (componentRadius j)
        (Sum.elim (fun _ => strandScale) (fun _ => (19 / 20)⁻¹) j)) (componentPath σ j θ)
        (componentDirection j) := by
  have hexp : ∀ x y : ℝ, Complex.exp ((x : ℂ) * Complex.I) * Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp (((x + y : ℝ) : ℂ) * Complex.I) := fun x y => by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rw [fderiv_mirrorTorus]
  rcases j with a | b
  · have hq : √(1 - ((√3 : ℝ)⁻¹) ^ 2) ≠ 0 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
      exact Real.sqrt_ne_zero'.2 (by norm_num)
    have hsa := hσ (.inl a)
    simp only [Sum.elim_inl] at hsa
    have h2 : circleAt (D.fibreSign a) θ ^ 2 * strandTarget k₂ a =
        (mirrorTorus (√3)⁻¹ strandScale (D.fibreSign a * θ, strandPhase k₂ a)).2 := by
      simp only [strandTarget, mirrorTorus, circleAt, pow_two, hexp]
      rw [mul_comm, mul_assoc, hexp]
      ring_nf
    have hne := ((target_props k₁ k₂).1 a).2
    have hv : movingVec D 1 a = -Complex.I * strandTarget k₂ a := by
      refine turnPath_one ?_ (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hne)
      simp [D.fibreVec_ne_zero a, (show D.radius ≠ 0 by linarith [D.four_lt_radius])]
    have hq1 : (√(1 - (3 : ℝ)⁻¹) : ℂ)⁻¹ * (√(1 - (3 : ℝ)⁻¹) : ℂ) = 1 :=
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (by simpa using hq))
    refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · simp [movingCurve, mirrorTorus, componentPath, componentRadius, strandScale, hsa, circleAt,
        hq1]
    · simp [movingCurve, strandHeight, movingNumber, componentPath, componentRadius, hsa, h2]
    · simp [movingField, componentDirection]
    · simp only [movingField, strandSpeed, hv, componentPath, componentRadius,
        componentDirection, Sum.elim_inl, hsa]
      rw [← h2]
      push_cast
      ring
  · have hsb := hσ (.inr b)
    simp only [Sum.elim_inr] at hsb
    have hne := ((target_props k₁ k₂).2.1 b).2
    have hv : movingPlaceVec D 1 b = Complex.I * meridianTarget b := by
      refine turnPath_one ?_ (mul_ne_zero Complex.I_ne_zero hne)
      simp [D.antidiagVec_ne_zero b, (show D.radius ≠ 0 by linarith [D.four_lt_radius])]
    refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · simp [movingCurve, movingPlace, componentPath, componentRadius, meridianTarget, mirrorTorus]
    · have hI : Complex.exp (((-(π / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp
      simp only [movingCurve, componentPath, componentRadius, mirrorTorus, circleAt,
        Sum.elim_inr, hsb, one_mul, hexp]
      rw [show D.antidiagSign b * θ + (2 * meridianCentre b - π / 2) =
        (2 * meridianCentre b - -(D.antidiagSign b * θ)) + -(π / 2) by ring, ← hexp, hI,
        inv_mul_cancel₀ (by norm_num : (19 / 20 : ℝ) ≠ 0)]
      simp [mul_comm]
    · simp [movingField, hv, componentPath, componentRadius, componentDirection, meridianTarget,
        mirrorTorus]
    · simp [movingField, componentDirection]

/-- The moving numbers and places stay small and apart, for suitable bends. -/
theorem exists_bends : ∃ t t' : ℝ, ∀ v ∈ Icc (0 : ℝ) 1,
    (∀ a, ‖D.movingNumber t v a‖ ≤ 4 / 5 ∧ (1 - v) * ‖D.movingNumber t v a‖ ≤ 1 / 3) ∧
      (∀ b, ‖D.movingPlace t' v b‖ < 1 / 2) ∧
      Function.Injective (D.movingNumber t v) ∧ Function.Injective (D.movingPlace t' v) := by
  obtain ⟨hρ0, hρ⟩ := D.radius_inv_mem
  obtain ⟨hs, hm, hsi, hmi⟩ := target_props k₁ k₂
  have hρc : (D.radius⁻¹ : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_inv]
    exact Complex.ofReal_ne_zero.2 hρ0.ne'
  have hsmall : ∀ d : ℂ, 4 * (‖d‖ + 1) < D.radius → ‖(D.radius⁻¹ : ℂ) * d‖ ≤ 1 / 4 := fun d hd => by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith [D.four_lt_radius]),
      inv_mul_le_iff₀ (by linarith [D.four_lt_radius])]
    linarith [norm_nonneg d]
  obtain ⟨t, ht, hti⟩ := exists_bend (a := fun a => -((D.radius⁻¹ : ℂ) * D.fibre a))
    (fun a a' h => D.fibre_injective (mul_left_cancel₀ hρc (neg_injective h))) hsi
    (show (0 : ℝ) < 1 / 200 by norm_num)
  obtain ⟨t', ht', hti'⟩ := exists_bend (a := fun b => (D.radius⁻¹ : ℂ) * D.antidiag b)
    (fun b b' h => D.antidiag_injective (mul_left_cancel₀ hρc h)) hmi
    (show (0 : ℝ) < 1 / 200 by norm_num)
  refine ⟨t, t', fun v hv => ⟨fun a => ?_, fun b => ?_, hti v hv, hti' v hv⟩⟩
  · have ha := hsmall _ (D.fibre_lt a)
    have h := norm_bentPoint_le (t := t) hv (-((D.radius⁻¹ : ℂ) * D.fibre a)) (strandTarget k₂ a)
    rw [norm_neg] at h
    have hd : ‖strandTarget k₂ a - -((D.radius⁻¹ : ℂ) * D.fibre a)‖ ≤ 1 :=
      (norm_sub_le _ _).trans (by rw [norm_neg]; linarith [(hs a).1])
    obtain ⟨h0, h1⟩ := hv
    have hbend : |t| * (v * (1 - v)) * ‖strandTarget k₂ a - -((D.radius⁻¹ : ℂ) * D.fibre a)‖ ≤
        1 / 200 := by
      have hvv : v * (1 - v) ≤ 1 := by nlinarith
      exact (mul_le_mul (mul_le_mul (by assumption) hvv (by nlinarith) (by norm_num)) hd
          (norm_nonneg _)
        (by norm_num)).trans (by norm_num)
    have hle : ‖D.movingNumber t v a‖ ≤ (1 - v) * (1 / 4) + v * (3 / 4) + 1 / 200 := by
      refine h.trans (add_le_add (add_le_add ?_ ?_) hbend)
      · exact mul_le_mul_of_nonneg_left ha (by linarith)
      · exact mul_le_mul_of_nonneg_left (hs a).1 h0
    refine ⟨by linarith, (mul_le_mul_of_nonneg_left hle (by linarith)).trans ?_⟩
    nlinarith [sq_nonneg (v - 1 / 4)]
  · have hb := hsmall _ (D.antidiag_lt b)
    have h := norm_bentPoint_le (t := t') hv ((D.radius⁻¹ : ℂ) * D.antidiag b) (meridianTarget b)
    have hd : ‖meridianTarget b - (D.radius⁻¹ : ℂ) * D.antidiag b‖ ≤ 1 :=
      (norm_sub_le _ _).trans (by linarith [(hm b).1])
    obtain ⟨h0, h1⟩ := hv
    have hbend : |t'| * (v * (1 - v)) * ‖meridianTarget b - (D.radius⁻¹ : ℂ) * D.antidiag b‖ ≤
        1 / 200 := by
      have hvv : v * (1 - v) ≤ 1 := by nlinarith
      exact (mul_le_mul (mul_le_mul (by assumption) hvv (by nlinarith) (by norm_num)) hd
          (norm_nonneg _)
        (by norm_num)).trans (by norm_num)
    calc ‖D.movingPlace t' v b‖ ≤ (1 - v) * (1 / 4) + v * (2 / 5) + 1 / 200 :=
          h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb (by linarith))
            (mul_le_mul_of_nonneg_left (hm b).1 h0)) hbend)
      _ < 1 / 2 := by linarith

/-- The moving curves and fields are smooth in the time and the angle. -/
theorem contDiff_moving (t t' : ℝ) {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    (hden : ∀ a p, (1 - ((1 - v p : ℝ) : ℂ) * D.movingNumber t (v p) a *
      circleAt (D.fibreSign a) p.2) ≠ 0) (j : Fin k₁ ⊕ Fin k₂) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => D.movingCurve t t' (v p) j p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => D.movingField t (v p) j p.2) := by
  have hof : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p => (f p : ℂ) := fun h =>
    Complex.ofRealCLM.contDiff.comp h
  have he : ∀ σ : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℝ => circleAt σ p.2 := fun σ =>
    Complex.contDiff_exp.comp ((hof (contDiff_const.mul contDiff_snd)).mul contDiff_const)
  have hs : ContDiff ℝ ∞ fun p => ((1 - v p : ℝ) : ℂ) := hof (contDiff_const.sub hv)
  rcases j with a | b
  · have hz : ContDiff ℝ ∞ fun p => D.movingNumber t (v p) a := contDiff_bentPoint hv _ _ _
    have hd : ContDiff ℝ ∞ fun p => (1 - ((1 - v p : ℝ) : ℂ) * D.movingNumber t (v p) a *
        circleAt (D.fibreSign a) p.2) :=
      contDiff_const.sub ((hs.mul hz).mul (he _))
    constructor
    · refine (he _).prodMk ((((he _).pow 2).mul ?_).mul (hd.inv (hden a)))
      exact ((hof ((contDiff_const.sub hv).mul contDiff_const)).mul
        (Complex.conjCLE.contDiff.comp (he _))).add hz
    · refine contDiff_const.prodMk (ContDiff.mul ?_ ((hd.pow 2).inv fun p =>
        pow_ne_zero 2 (hden a p)))
      exact (((he _).pow 2).mul (contDiff_turnPath hv _ _)).mul
        (hof (contDiff_const.add (((contDiff_const.sub hv).pow 2).mul contDiff_const)))
  · exact ⟨(contDiff_bentPoint hv _ _ _).prodMk ((he _).mul (Complex.contDiff_exp.comp
      ((hof (hv.mul contDiff_const)).mul contDiff_const))),
      (contDiff_turnPath hv _ _).prodMk contDiff_const⟩

/-- The unit circle has period `2π`. -/
theorem periodic_circleAt {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Function.Periodic (circleAt σ) (2 * π) := fun θ => by
  refine Complex.exp_eq_exp_iff_exists_int.2 ?_
  rcases hσ with rfl | rfl
  · exact ⟨1, by push_cast; ring⟩
  · exact ⟨-1, by push_cast; ring⟩

/-- The move to standard position as a family of rays. -/
def movingFamily (t t' : ℝ) (h : ∀ v ∈ Icc (0 : ℝ) 1,
    (∀ a, ‖D.movingNumber t v a‖ ≤ 4 / 5 ∧ (1 - v) * ‖D.movingNumber t v a‖ ≤ 1 / 3) ∧
      (∀ b, ‖D.movingPlace t' v b‖ < 1 / 2) ∧
      Function.Injective (D.movingNumber t v) ∧ Function.Injective (D.movingPlace t' v)) :
    RayFamily (k₁ + k₂) where
  curve u i := D.movingCurve t t' (Real.smoothTransition u) (finSumFinEquiv.symm i)
  field u i := D.movingField t (Real.smoothTransition u) (finSumFinEquiv.symm i)
  contDiff_curve i := (D.contDiff_moving t t' (v := fun p => Real.smoothTransition p.1)
    (Real.smoothTransition.contDiff.comp contDiff_fst) (fun a p => strandDenominator_ne_zero
      (sub_nonneg.2 (Real.smoothTransition.le_one p.1)) (norm_circleAt _ _)
      ((h _ ⟨Real.smoothTransition.nonneg p.1, Real.smoothTransition.le_one p.1⟩).1 a).2) _).1
  contDiff_field i := (D.contDiff_moving t t' (v := fun p => Real.smoothTransition p.1)
    (Real.smoothTransition.contDiff.comp contDiff_fst) (fun a p => strandDenominator_ne_zero
      (sub_nonneg.2 (Real.smoothTransition.le_one p.1)) (norm_circleAt _ _)
      ((h _ ⟨Real.smoothTransition.nonneg p.1, Real.smoothTransition.le_one p.1⟩).1 a).2) _).2
  periodic_curve u i θ := by
    rcases finSumFinEquiv.symm i with a | b
    · simp [movingCurve, periodic_circleAt (D.fibreSign_eq a) θ]
    · simp [movingCurve, periodic_circleAt (D.antidiagSign_eq b) θ]
  periodic_field u i θ := by
    rcases finSumFinEquiv.symm i with a | b
    · simp [movingField, periodic_circleAt (D.fibreSign_eq a) θ]
    · rfl
  off u i θ := by
    have hv := h _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
    obtain ⟨hρ0, hρ⟩ := D.radius_inv_mem
    rcases finSumFinEquiv.symm i with a | b
    · have := norm_strandHeight_lt hρ0.le hρ (sub_nonneg.2 (Real.smoothTransition.le_one u))
        (sub_le_self _ (Real.smoothTransition.nonneg u)) (norm_circleAt (D.fibreSign a) θ)
        (hv.1 a).1 (hv.1 a).2
      simp only [movingCurve, norm_circleAt]
      linarith
    · have := hv.2.1 b
      simp only [movingCurve, norm_mul, norm_circleAt, Complex.norm_exp_ofReal_mul_I]
      linarith
  injective u i j s t₁ r hr he := by
    have hv := h _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
    obtain ⟨hρ0, hρ⟩ := D.radius_inv_mem
    have hs0 := sub_nonneg.2 (Real.smoothTransition.le_one u)
    have hlow : ∀ a θ, ‖(D.movingCurve t t' (Real.smoothTransition u) (.inl a) θ).2‖ < 3 / 2 :=
      fun a θ => norm_strandHeight_lt hρ0.le hρ hs0
        (sub_le_self _ (Real.smoothTransition.nonneg u)) (norm_circleAt (D.fibreSign a) θ)
        (hv.1 a).1 (hv.1 a).2
    suffices finSumFinEquiv.symm i = finSumFinEquiv.symm j ∧ ∃ k : ℤ, s - t₁ = k * (2 * π) from
      ⟨finSumFinEquiv.symm.injective this.1, this.2⟩
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he
    generalize finSumFinEquiv.symm i = p, finSumFinEquiv.symm j = q at e1 e2
    have n1 := congrArg (‖·‖) e1
    have n2 := congrArg (‖·‖) e2
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hr.le] at n1 n2 e1 e2
    rcases p with a | b <;> rcases q with a' | b' <;>
      simp only [movingCurve, norm_mul, norm_circleAt, Complex.norm_exp_ofReal_mul_I, mul_one]
        at n1 n2 e1 e2
    · obtain rfl : r = 1 := n1.symm
      rw [one_smul] at e1 e2
      rw [← e1] at e2
      obtain rfl := hv.2.2.1 (strandHeight_injective hs0 (norm_circleAt _ _) (hv.1 a).2 (hv.1
          a').2 e2)
      exact ⟨rfl, exists_int_of_circleAt_eq (D.fibreSign_eq a) e1⟩
    · exfalso
      have h1 := hv.2.1 b'
      have h2 := hlow a s
      simp only [movingCurve] at h2
      rw [n2] at h2
      nlinarith [norm_nonneg (D.movingPlace t' (Real.smoothTransition u) b')]
    · exfalso
      have h1 := hv.2.1 b
      have h2 := hlow a' t₁
      simp only [movingCurve] at h2
      rw [n1] at h1
      nlinarith [norm_nonneg (strandHeight D.radius⁻¹ (1 - Real.smoothTransition u)
        (D.movingNumber t (Real.smoothTransition u) a') (circleAt (D.fibreSign a') t₁))]
    · obtain rfl : r = 1 := n2.symm
      rw [one_smul] at e1 e2
      obtain rfl := hv.2.2.2 e1
      exact ⟨rfl, exists_int_of_circleAt_eq (D.antidiagSign_eq b)
        (mul_right_cancel₀ (Complex.exp_ne_zero _) e2)⟩
  velocity_ne u i θ c he := by
    have hv := h _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
    set j := finSumFinEquiv.symm i
    have hd : DifferentiableAt ℝ (D.movingCurve t t' (Real.smoothTransition u) j) θ := by
      have := (D.contDiff_moving t t' (v := fun _ => Real.smoothTransition u) contDiff_const
        (fun a _ => strandDenominator_ne_zero (sub_nonneg.2 (Real.smoothTransition.le_one u))
          (norm_circleAt _ _) (hv.1 a).2) j).1.comp
        (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun θ : ℝ => ((0 : ℝ), θ))
      exact this.differentiable (by simp) θ
    rcases hj : j with a | b
    all_goals rw [hj] at hd he
    · have h1 := ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt θ
        hd.hasDerivAt).unique (hasDerivAt_circleAt (D.fibreSign a) θ)
      rw [he] at h1
      simp only [ContinuousLinearMap.coe_fst', Prod.smul_fst, movingCurve] at h1
      have hσ : D.fibreSign a ≠ 0 := by rcases D.fibreSign_eq a with e | e <;> simp [e]
      have := coeff_eq_zero hσ (e := circleAt (D.fibreSign a) θ) (Complex.exp_ne_zero _) (a :=
          -1) (b := c) (by
        rw [neg_smul, one_smul, ← h1]
        exact neg_add_cancel _)
      norm_num at this
    · have h1 := ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt θ
        hd.hasDerivAt).unique ((hasDerivAt_circleAt (D.antidiagSign b) θ).mul_const
          (Complex.exp ((Real.smoothTransition u * (2 * meridianCentre b - π / 2) : ℝ) *
              Complex.I)))
      rw [he] at h1
      simp only [ContinuousLinearMap.coe_snd', Prod.smul_snd, movingCurve] at h1
      have hσ : D.antidiagSign b ≠ 0 := by rcases D.antidiagSign_eq b with e | e <;> simp [e]
      have := coeff_eq_zero hσ (e := circleAt (D.antidiagSign b) θ * Complex.exp
        ((Real.smoothTransition u * (2 * meridianCentre b - π / 2) : ℝ) * Complex.I))
        (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
        (a := -1) (b := c) (by
        rw [neg_smul, one_smul, ← mul_assoc, ← h1]
        exact neg_add_cancel _)
      norm_num at this
  field_ne u i θ c c' he := by
    have hv := h _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
    obtain ⟨hρ0, -⟩ := D.radius_inv_mem
    set j := finSumFinEquiv.symm i
    have hd : DifferentiableAt ℝ (D.movingCurve t t' (Real.smoothTransition u) j) θ := by
      have := (D.contDiff_moving t t' (v := fun _ => Real.smoothTransition u) contDiff_const
        (fun a _ => strandDenominator_ne_zero (sub_nonneg.2 (Real.smoothTransition.le_one u))
          (norm_circleAt _ _) (hv.1 a).2) j).1.comp
        (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun θ : ℝ => ((0 : ℝ), θ))
      exact this.differentiable (by simp) θ
    rcases hj : j with a | b
    all_goals rw [hj] at hd he
    · have h1 : (deriv (D.movingCurve t t' (Real.smoothTransition u) (.inl a)) θ).1 =
          (D.fibreSign a : ℂ) * Complex.I * circleAt (D.fibreSign a) θ :=
        ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt θ hd.hasDerivAt).unique
          (hasDerivAt_circleAt _ θ)
      have hσ : D.fibreSign a ≠ 0 := by rcases D.fibreSign_eq a with e | e <;> simp [e]
      have he1 := congrArg Prod.fst he
      simp only [movingField, Prod.fst_add, Prod.smul_fst, h1, movingCurve] at he1
      obtain ⟨rfl, rfl⟩ := coeff_eq_zero hσ (Complex.exp_ne_zero _) he1.symm
      have he2 := congrArg Prod.snd he
      simp only [movingField, zero_smul, add_zero, Prod.snd_zero] at he2
      refine strandSpeed_ne_zero (sub_nonneg.2 (Real.smoothTransition.le_one u))
        (norm_circleAt _ _) (hv.1 a).2 (turnPath_ne_zero ?_ _ _) he2
      simp [D.fibreVec_ne_zero a, (show D.radius ≠ 0 by linarith [D.four_lt_radius])]
    · have h1 : (deriv (D.movingCurve t t' (Real.smoothTransition u) (.inr b)) θ).2 =
          (D.antidiagSign b : ℂ) * Complex.I * circleAt (D.antidiagSign b) θ *
            Complex.exp ((Real.smoothTransition u * (2 * meridianCentre b - π / 2) : ℝ) *
                Complex.I) :=
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt θ hd.hasDerivAt).unique
          ((hasDerivAt_circleAt _ θ).mul_const _)
      have hσ : D.antidiagSign b ≠ 0 := by rcases D.antidiagSign_eq b with e | e <;> simp [e]
      have he1 := congrArg Prod.snd he
      simp only [movingField, Prod.snd_add, Prod.smul_snd, h1, movingCurve] at he1
      obtain ⟨rfl, rfl⟩ := coeff_eq_zero hσ
        (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
        (show _ = (0 : ℂ) by rw [← mul_assoc]; exact he1.symm)
      have he2 := congrArg Prod.fst he
      simp only [movingField, zero_smul, add_zero, Prod.fst_zero] at he2
      refine turnPath_ne_zero ?_ _ _ he2
      simp [D.antidiagVec_ne_zero b, (show D.radius ≠ 0 by linarith [D.four_lt_radius])]

/-- **Every end link is shown by a standard framed link**, with its signs. -/
theorem exists_isShownBy_standardFramed {K : SphereLink} (hK : D.IsEndLink K) :
    ∃ σ : Fin k₁ ⊕ Fin k₂ → Bool,
      (∀ j, signOf (σ j) = Sum.elim D.fibreSign D.antidiagSign j) ∧
        IsShownBy K (standardFramed k₁ k₂ σ) := by
  set σ : Fin k₁ ⊕ Fin k₂ → Bool := fun j =>
    decide (Sum.elim D.fibreSign D.antidiagSign j = 1) with hσdef
  have hσ : ∀ j, signOf (σ j) = Sum.elim D.fibreSign D.antidiagSign j := fun j => by
    rcases j with a | b
    · rcases D.fibreSign_eq a with e | e <;> simp [hσdef, signOf, e]
      norm_num
    · rcases D.antidiagSign_eq b with e | e <;> simp [hσdef, signOf, e]
      norm_num
  refine ⟨σ, hσ, ?_⟩
  obtain ⟨t, t', h⟩ := D.exists_bends
  set G := D.movingFamily t t' h
  set L := standardFramed k₁ k₂ σ
  obtain ⟨K₀, hK₀⟩ := exists_isSphereImage (L.mapEquiv Knot.mirrorMap)
  have hG0 : ∀ i, G.curve 0 i = D.endCurve (finSumFinEquiv.symm i) ∧
      G.field 0 i = D.endVec (finSumFinEquiv.symm i) := fun i => by
    show D.movingCurve t t' (Real.smoothTransition 0) _ = _ ∧
      D.movingField t (Real.smoothTransition 0) _ = _
    rw [Real.smoothTransition.zero]
    exact D.movingCurve_zero t t' _
  have h0 : IsRayImage K (G.curve 0) (G.field 0) := by
    rw [show G.curve 0 = fun i => D.endCurve (finSumFinEquiv.symm i) from funext fun i => (hG0 i).1,
      show G.field 0 = fun i => D.endVec (finSumFinEquiv.symm i) from funext fun i => (hG0 i).2]
    refine ⟨hK.1.trans (Set.ext fun v => ?_), hK.2.trans (Set.ext fun v => ?_)⟩
    · exact ⟨fun ⟨j, hj⟩ => ⟨finSumFinEquiv j, by beta_reduce; rw [Equiv.symm_apply_apply]; exact
        hj⟩,
        fun ⟨i, hi⟩ => ⟨_, hi⟩⟩
    · exact ⟨fun ⟨j, hj⟩ => ⟨finSumFinEquiv j, by beta_reduce; rw [Equiv.symm_apply_apply]; exact
        hj⟩,
        fun ⟨i, hi⟩ => ⟨_, hi⟩⟩
  have hk : ∀ j : Fin k₁ ⊕ Fin k₂, |componentRadius j| < 1 ∧
      (0 : ℝ) < Sum.elim (fun _ => strandScale) (fun _ => (19 / 20 : ℝ)⁻¹) j ∧
      |componentRadius j| ≠ 2 * √(1 - componentRadius j ^ 2) := by
    intro j
    refine ⟨by rw [abs_of_pos (componentRadius_mem j).1]; exact (componentRadius_mem j).2, ?_, ?_⟩
    · rcases j with a | b
      · exact inv_pos.2 (Real.sqrt_pos.2 (by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num))
      · norm_num
    · intro e
      have e2 := congrArg (· ^ 2) e
      simp only [sq_abs, mul_pow] at e2
      rw [Real.sq_sqrt (by nlinarith [componentRadius_mem j])] at e2
      rcases j with a | b
      · simp [componentRadius] at e2
        norm_num at e2
      · simp [componentRadius] at e2
        norm_num at e2
  have hG1 : ∀ i θ, unitPoint (G.curve 1 i θ) = L.toLink.mirror.toSphere i θ ∧
      tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 3) unitPoint ⟨G.curve 1 i θ, G.field 1 i θ⟩ =
        tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv
          ⟨L.toLink.mirror i θ, Knot.mirrorMap (L.framing i θ)⟩ := fun i θ => by
    obtain ⟨hr, hk0, hoff⟩ := hk (finSumFinEquiv.symm i)
    have e := D.movingCurve_one t t' σ hσ (finSumFinEquiv.symm i) θ
    have e1 : G.curve 1 i θ = D.movingCurve t t' 1 (finSumFinEquiv.symm i) θ :=
      congrArg (fun v => D.movingCurve t t' v (finSumFinEquiv.symm i) θ) Real.smoothTransition.one
    have e2 : G.field 1 i θ = D.movingField t 1 (finSumFinEquiv.symm i) θ :=
      congrArg (fun v => D.movingField t v (finSumFinEquiv.symm i) θ) Real.smoothTransition.one
    rw [e1, e2, e.1, e.2]
    exact ⟨(stereoInv_mirror_torusMap hr hk0 _).symm,
      (tangentMap_mirror_torusMap hr hk0 hoff _ _).symm⟩
  have ht : K₀.tangents = {v | ∃ i θ, ∃ c : ℝ, 0 < c ∧ v = ⟨L.toLink.mirror.toSphere i θ,
      c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toLink.mirror.toSphere i) θ (1 : ℝ)⟩} := by
    refine hK₀.1.trans (Set.ext fun v => ⟨?_, ?_⟩) <;> rintro ⟨i, θ, c, hc, rfl⟩ <;>
      refine ⟨i, θ, c, hc, ?_⟩ <;> rw [toSphere_velocity] <;> rfl
  have h1 : IsRayImage K₀ (G.curve 1) (G.field 1) := by
    refine ⟨ht.trans (Set.ext fun v => ?_), hK₀.2.trans (Set.ext fun v => ?_)⟩
    · have he : ∀ i, (fun s => unitPoint (G.curve 1 i s)) = L.toLink.mirror.toSphere i := fun i =>
        funext fun s => (hG1 i s).1
      constructor <;> rintro ⟨i, θ, c, hc, rfl⟩ <;> refine ⟨i, θ, c, hc, ?_⟩ <;>
        rw [he i, (hG1 i θ).1]
    · constructor <;> rintro ⟨i, θ, rfl⟩ <;> refine ⟨i, θ, ?_⟩ <;> rw [(hG1 i θ).2] <;> rfl
  obtain ⟨g, hg, hgm⟩ := exists_preserves_isMappedTo_of_rayFamily G h0 h1
  exact ⟨g, K₀, hg, hgm, ht, hK₀.2⟩

end Lasagna.SphereSquare.EndData

end
