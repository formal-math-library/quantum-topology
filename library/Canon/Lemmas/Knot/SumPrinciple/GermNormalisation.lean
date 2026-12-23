/-
Flat germ normalisation: a diffeomorphism of three-space that preserves a plane and its two sides
and carries the two crossing germs of a curve to those of the unit circle.
-/
import Canon.Knot.Basic
import Canon.Lemmas.IsotopyExtension.Ambient
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Flat germ normalisation

Let `γ` be a closed curve in `ℝ³` that lies in the half-space `x < 0` where `cos t < 0`, in the
half-space `x > 0` where `cos t > 0`, and crosses the plane `x = 0` transversally at two distinct
points.  Then a diffeomorphism of `ℝ³` with positive Jacobian determinant that preserves the plane
and each of its sides carries `γ t` to the point `(cos t, sin t, 0)` of the unit circle for all
parameters `t` with `|cos t|` small.

The diffeomorphism is a similarity of the plane that moves the two crossing points to `(0, ±1, 0)`
followed by the last stage of an ambient isotopy relative to the half-space `x ≤ 0`, given by
isotopy extension for the straight-line motion of the two crossing arcs onto arcs of the circle.

## Main results

* `IsotopyExtension.IsAmbientIsotopyRel.det_pos`: every stage of an ambient isotopy has positive
  Jacobian determinant.
* `Knot.exists_isAmbientIsotopyRel_eq_circle`: the isotopy for a curve that passes through
  `(0, ±1, 0)`.
* `Knot.exists_germ_normalisation`: the normalisation for curves.
* `Knot.Link.exists_germ_normalisation`: the normalisation for knots.
-/

open Set Function Filter
open scoped ContDiff Manifold Topology

namespace IsotopyExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every stage of an ambient isotopy has positive Jacobian determinant at every point: the determinant is continuous in time, never vanishes, and equals one
at the initial time. -/
theorem IsAmbientIsotopyRel.det_pos {B : Set E} {H : ℝ → E → E} (h : IsAmbientIsotopyRel B H)
    (u : ℝ) (x : E) : 0 < (fderiv ℝ (H u) x).det := by
  obtain ⟨hsm, h0, hu⟩ := h
  set g : ℝ × E → E := fun p => H p.1 p.2 with hg
  have hdiff : Differentiable ℝ g := hsm.differentiable (by simp)
  have hfd : ∀ v, fderiv ℝ (H v) x = (fderiv ℝ g (v, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    fun v => fderiv_snd_eq_comp_inr hdiff v x
  have hcont : Continuous fun v : ℝ => (fderiv ℝ (H v) x).det := by
    have h1 : Continuous fun v : ℝ => fderiv ℝ g (v, x) :=
      (hsm.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)
    have h2 : Continuous fun v : ℝ =>
        (fderiv ℝ g (v, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
      h1.clm_comp continuous_const
    simp_rw [hfd]
    exact ContinuousLinearMap.continuous_det.comp h2
  have hne : ∀ v, (fderiv ℝ (H v) x).det ≠ 0 := by
    intro v
    obtain ⟨⟨K, hK, hl, -⟩, -⟩ := hu v
    have hHv : ContDiff ℝ ∞ (H v) := hsm.comp (contDiff_const.prodMk contDiff_id)
    have hcomp : (fderiv ℝ K (H v x)).comp (fderiv ℝ (H v) x) = ContinuousLinearMap.id ℝ E := by
      have h1 := fderiv_comp x (hK.differentiable (by simp) (H v x))
        (hHv.differentiable (by simp) x)
      rw [← h1]
      have h2 : K ∘ H v = id := funext hl
      rw [h2]
      exact fderiv_id
    have h3 : (fderiv ℝ K (H v x)).det * (fderiv ℝ (H v) x).det = 1 := by
      have h4 : ((fderiv ℝ K (H v x)).comp (fderiv ℝ (H v) x)).det = 1 := by
        rw [hcomp]
        simp [ContinuousLinearMap.det]
      have h5 : ((fderiv ℝ K (H v x)).comp (fderiv ℝ (H v) x)).det =
          (fderiv ℝ K (H v x)).det * (fderiv ℝ (H v) x).det :=
        LinearMap.det_comp _ _
      rw [← h5, h4]
    intro hzero
    rw [hzero, mul_zero] at h3
    exact zero_ne_one h3
  have h1 : (fderiv ℝ (H 0) x).det = 1 := by
    have h2 : H 0 = id := funext h0
    rw [h2, fderiv_id]
    simp [ContinuousLinearMap.det]
  by_contra hcon
  have hlt : (fderiv ℝ (H u) x).det < 0 := lt_of_le_of_ne (not_lt.mp hcon) (hne u)
  have hmem : (0 : ℝ) ∈ uIcc ((fderiv ℝ (H 0) x).det) ((fderiv ℝ (H u) x).det) := by
    rw [h1, mem_uIcc]
    right
    exact ⟨hlt.le, zero_le_one⟩
  obtain ⟨v, -, hv⟩ := intermediate_value_uIcc (f := fun v : ℝ => (fderiv ℝ (H v) x).det)
    hcont.continuousOn hmem
  exact hne v hv

end IsotopyExtension

namespace Knot

/-- A similarity of the plane `x = 0` in `ℝ³`, extended by the identity on the first coordinate:
a linear automorphism of positive determinant that keeps the first coordinate of every point and
sends a given nonzero vector of the plane to `(0, 2, 0)`. -/
theorem exists_planeSimilarity {u : EuclideanSpace ℝ (Fin 3)} (hu0 : u 0 = 0) (hu : u ≠ 0) :
    ∃ A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      0 < (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det ∧
      (∀ p, A p 0 = p 0) ∧ A u = !₂[0, 2, 0] := by
  have hq : 0 < u 1 ^ 2 + u 2 ^ 2 := by
    by_contra hcon
    have h1 : u 1 ^ 2 + u 2 ^ 2 = 0 :=
      le_antisymm (not_lt.mp hcon) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have h2 : u 1 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
    have h3 : u 2 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
    apply hu
    ext i
    fin_cases i
    · simpa using hu0
    · simpa using h2
    · simpa using h3
  have hq0 : u 1 ^ 2 + u 2 ^ 2 ≠ 0 := hq.ne'
  set a : ℝ := 2 * u 1 / (u 1 ^ 2 + u 2 ^ 2) with ha
  set b : ℝ := 2 * u 2 / (u 1 ^ 2 + u 2 ^ 2) with hb
  have hab1 : a * u 1 + b * u 2 = 2 := by
    rw [ha, hb, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hq0]
    ring
  have hab2 : -b * u 1 + a * u 2 = 0 := by
    rw [ha, hb, neg_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← neg_div, ← add_div,
      div_eq_iff hq0]
    ring
  have hab : 0 < a ^ 2 + b ^ 2 := by
    have h1 : a ^ 2 + b ^ 2 = 4 / (u 1 ^ 2 + u 2 ^ 2) := by
      rw [ha, hb, div_pow, div_pow, ← add_div, div_eq_div_iff (pow_ne_zero 2 hq0) hq0]
      ring
    rw [h1]
    positivity
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun p => !₂[p 0, a * p 1 + b * p 2, -b * p 1 + a * p 2]
      map_add' := fun p p' => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by
        ext i; fin_cases i <;> simp <;> ring }
  have hL : ∀ p, L p = !₂[p 0, a * p 1 + b * p 2, -b * p 1 + a * p 2] := fun p => rfl
  have hdet : (LinearMap.toContinuousLinearMap L).det = a ^ 2 + b ^ 2 := by
    have h1 := LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L
    rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, ← h1, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, hL]
    ring
  have hdet0 : (LinearMap.toContinuousLinearMap L).det ≠ 0 := by
    rw [hdet]
    exact hab.ne'
  refine ⟨(LinearMap.toContinuousLinearMap L).toContinuousLinearEquivOfDetNeZero hdet0, ?_,
    fun p => rfl, ?_⟩
  · rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero, hdet]
    exact hab
  · show L u = _
    rw [hL, hab1, hab2, hu0]

/-- A differentiable function that is positive just before a point and negative just after it
vanishes at the point and has a nonpositive derivative there. -/
theorem eq_zero_and_deriv_nonpos_of_sign_change {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {t₀ a b : ℝ} (ha : a < t₀) (hb : t₀ < b) (hl : ∀ t ∈ Ioo a t₀, 0 < f t)
    (hr : ∀ t ∈ Ioo t₀ b, f t < 0) : f t₀ = 0 ∧ deriv f t₀ ≤ 0 := by
  have hcont : ContinuousAt f t₀ := (hf t₀).continuousAt
  have h1 : f t₀ ≤ 0 := by
    have ht : Tendsto f (𝓝[>] t₀) (𝓝 (f t₀)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT hb] with t ht using (hr t ht).le
  have h2 : 0 ≤ f t₀ := by
    have ht : Tendsto f (𝓝[<] t₀) (𝓝 (f t₀)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT ha] with t ht using (hl t ht).le
  have h0 : f t₀ = 0 := le_antisymm h1 h2
  refine ⟨h0, ?_⟩
  have hs : Tendsto (slope f t₀) (𝓝[>] t₀) (𝓝 (deriv f t₀)) :=
    (hasDerivAt_iff_tendsto_slope.1 (hf t₀).hasDerivAt).mono_left (nhdsGT_le_nhdsNE t₀)
  refine le_of_tendsto hs ?_
  filter_upwards [Ioo_mem_nhdsGT hb] with t ht
  rw [slope_def_field, h0, sub_zero]
  exact (div_neg_of_neg_of_pos (hr t ht) (sub_pos.2 ht.1)).le

/-- Isotopy extension at the two poles of the unit circle.  Let `γ` be a smooth curve in `ℝ³`
that lies in the half-space `x < 0` where `cos t < 0` and in the half-space `x > 0` where
`cos t > 0`, passes through `(0, 1, 0)` at `t = π/2` and through `(0, -1, 0)` at `t = -π/2`, and
crosses the plane `x = 0` there in the same direction as the unit circle.  Then an ambient isotopy
relative to the half-space `x ≤ 0` carries `γ t` to `(cos t, sin t, 0)` for all `t` within some
`δ > 0` of `π/2` or of `-π/2`. -/
theorem exists_isAmbientIsotopyRel_eq_circle {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ ∞ γ)
    (hneg : ∀ t, Real.cos t < 0 → γ t 0 < 0) (hpos : ∀ t, 0 < Real.cos t → 0 < γ t 0)
    (h₁ : γ (Real.pi / 2) = !₂[0, 1, 0]) (h₂ : γ (-(Real.pi / 2)) = !₂[0, -1, 0])
    (hd₁ : deriv (fun s => γ s 0) (Real.pi / 2) < 0)
    (hd₂ : 0 < deriv (fun s => γ s 0) (-(Real.pi / 2))) :
    ∃ H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsotopyExtension.IsAmbientIsotopyRel {p : EuclideanSpace ℝ (Fin 3) | p 0 ≤ 0} H ∧
      ∃ δ > 0, δ < Real.pi / 2 ∧ ∀ t, |t - Real.pi / 2| ≤ δ ∨ |t + Real.pi / 2| ≤ δ →
        H 1 (γ t) = !₂[Real.cos t, Real.sin t, 0] := by
  classical
  have hpi : 0 < Real.pi := Real.pi_pos
  set f : ℝ → ℝ := fun s => γ s 0 with hf
  set y : ℝ → ℝ := fun s => γ s 1 with hy
  have hfs : ContDiff ℝ ∞ f := (contDiff_euclidean.1 hγ) 0
  have hys : ContDiff ℝ ∞ y := (contDiff_euclidean.1 hγ) 1
  have hfd : Differentiable ℝ f := hfs.differentiable (by simp)
  have hf'c : Continuous (deriv f) := hfs.continuous_deriv (by simp)
  have hyc : Continuous y := hys.continuous
  have hy₁ : y (Real.pi / 2) = 1 := by simp [hy, h₁]
  have hy₂ : y (-(Real.pi / 2)) = -1 := by simp [hy, h₂]
  -- the size of the two parameter intervals
  have hev₁ : ∀ᶠ t in 𝓝 (Real.pi / 2), deriv f t < 0 ∧ 0 < y t :=
    (hf'c.continuousAt.eventually_lt continuousAt_const hd₁).and
      (continuousAt_const.eventually_lt hyc.continuousAt (by rw [hy₁]; exact one_pos))
  have hev₂ : ∀ᶠ t in 𝓝 (-(Real.pi / 2)), 0 < deriv f t ∧ y t < 0 :=
    (continuousAt_const.eventually_lt hf'c.continuousAt hd₂).and
      (hyc.continuousAt.eventually_lt continuousAt_const (by rw [hy₂]; norm_num))
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.eventually_nhds_iff.1 hev₁
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.eventually_nhds_iff.1 hev₂
  set δ : ℝ := min (min δ₁ δ₂) (Real.pi / 2) / 2 with hδ
  have hm : 0 < min (min δ₁ δ₂) (Real.pi / 2) := lt_min (lt_min hδ₁ hδ₂) (by positivity)
  have hδpos : 0 < δ := half_pos hm
  have hδlt : δ < min (min δ₁ δ₂) (Real.pi / 2) := half_lt_self hm
  have hδ1 : δ < δ₁ := lt_of_lt_of_le hδlt ((min_le_left _ _).trans (min_le_left _ _))
  have hδ2 : δ < δ₂ := lt_of_lt_of_le hδlt ((min_le_left _ _).trans (min_le_right _ _))
  have hδ3 : δ < Real.pi / 2 := lt_of_lt_of_le hδlt (min_le_right _ _)
  have hD₁ : ∀ t, |t - Real.pi / 2| ≤ δ → deriv f t < 0 ∧ 0 < y t ∧ 0 < Real.sin t := by
    intro t ht
    have h := hb₁ (y := t) (by rw [Real.dist_eq]; exact lt_of_le_of_lt ht hδ1)
    have h' := abs_le.1 ht
    exact ⟨h.1, h.2, Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩
  have hD₂ : ∀ t, |t + Real.pi / 2| ≤ δ → 0 < deriv f t ∧ y t < 0 ∧ Real.sin t < 0 := by
    intro t ht
    have h := hb₂ (y := t) (by
      rw [Real.dist_eq, sub_neg_eq_add]; exact lt_of_le_of_lt ht hδ2)
    have h' := abs_le.1 ht
    exact ⟨h.1, h.2, Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)⟩
  -- the sign of the cosine on the two intervals
  have hcos₁ : ∀ t, |t - Real.pi / 2| ≤ δ → Real.cos t = 0 → t = Real.pi / 2 := by
    intro t ht hcos
    have h' := abs_le.1 ht
    rcases lt_trichotomy t (Real.pi / 2) with h | h | h
    · exact absurd hcos (Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩).ne'
    · exact h
    · exact absurd hcos (Real.cos_neg_of_pi_div_two_lt_of_lt h (by linarith)).ne
  have hcos₂ : ∀ t, |t + Real.pi / 2| ≤ δ → Real.cos t = 0 → t = -(Real.pi / 2) := by
    intro t ht hcos
    have h' := abs_le.1 ht
    rcases lt_trichotomy t (-(Real.pi / 2)) with h | h | h
    · have h1 : Real.cos (-t) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
      rw [Real.cos_neg] at h1
      exact absurd hcos h1.ne
    · exact h
    · exact absurd hcos (Real.cos_pos_of_mem_Ioo ⟨h, by linarith⟩).ne'
  -- the straight-line motion of the curve onto the circle
  set C : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => !₂[Real.cos t, Real.sin t, 0] with hC
  have hCs : ContDiff ℝ ∞ C := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact Real.contDiff_cos
    · exact Real.contDiff_sin
    · exact contDiff_const
  set θ : ℝ → ℝ := Real.smoothTransition with hθ
  set c : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun s t => γ t + θ s • (C t - γ t) with hc
  have hcs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => c p.1 p.2) := by
    have e1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => γ p.2) := hγ.comp contDiff_snd
    have e2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => C p.2) := hCs.comp contDiff_snd
    have e3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => θ p.1) :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact e1.add (e3.smul (e2.sub e1))
  have hcsd : ∀ s, Differentiable ℝ (c s) := by
    intro s
    have e1 : ContDiff ℝ ∞ (c s) := hγ.add ((hCs.sub hγ).const_smul (θ s))
    exact e1.differentiable (by simp)
  have hθ0 : ∀ s, 0 ≤ θ s := Real.smoothTransition.nonneg
  have hθ1 : ∀ s, θ s ≤ 1 := Real.smoothTransition.le_one
  have hc0 : ∀ s t, c s t 0 = (1 - θ s) * f t + θ s * Real.cos t := by
    intro s t
    simp only [hc, hC, hf, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    simp
    ring
  have hc1 : ∀ s t, c s t 1 = (1 - θ s) * y t + θ s * Real.sin t := by
    intro s t
    simp only [hc, hC, hy, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    simp
    ring
  set ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0 with hℓdef
  have hℓ : ∀ p, ℓ p = p 0 := fun p => rfl
  have hxd : ∀ s t, HasDerivAt (fun t => c s t 0) (ℓ (deriv (c s) t)) t := fun s t =>
    ℓ.hasFDerivAt.comp_hasDerivAt t (hcsd s t).hasDerivAt
  have hvel : ∀ s t, ℓ (deriv (c s) t) = (1 - θ s) * deriv f t + θ s * (-Real.sin t) := by
    intro s t
    have e2 := hxd s t
    have e3 : HasDerivAt (fun t => (1 - θ s) * f t + θ s * Real.cos t)
        ((1 - θ s) * deriv f t + θ s * (-Real.sin t)) t :=
      ((hfd t).hasDerivAt.const_mul (1 - θ s)).add ((Real.hasDerivAt_cos t).const_mul (θ s))
    have e4 : (fun t => c s t 0) = fun t => (1 - θ s) * f t + θ s * Real.cos t :=
      funext fun t => hc0 s t
    rw [e4] at e2
    exact e2.unique e3
  have hcomb_pos : ∀ {τ a b : ℝ}, 0 ≤ τ → τ ≤ 1 → 0 < a → 0 < b → 0 < (1 - τ) * a + τ * b := by
    intro τ a b h0 h1 ha hb
    rcases eq_or_lt_of_le h1 with h | h
    · rw [h]
      simpa using hb
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) ha) (mul_nonneg h0 hb.le)
  have hcomb_neg : ∀ {τ a b : ℝ}, 0 ≤ τ → τ ≤ 1 → a < 0 → b < 0 → (1 - τ) * a + τ * b < 0 := by
    intro τ a b h0 h1 ha hb
    have h := hcomb_pos h0 h1 (neg_pos.2 ha) (neg_pos.2 hb)
    have e : (1 - τ) * -a + τ * -b = -((1 - τ) * a + τ * b) := by ring
    rw [e] at h
    exact neg_pos.1 h
  -- the two parameter intervals
  set D₁ : Set ℝ := Icc (Real.pi / 2 - δ) (Real.pi / 2 + δ) with hD₁def
  set D₂ : Set ℝ := Icc (-(Real.pi / 2) - δ) (-(Real.pi / 2) + δ) with hD₂def
  have hmem₁ : ∀ t, t ∈ D₁ ↔ |t - Real.pi / 2| ≤ δ := by
    intro t
    rw [hD₁def, mem_Icc, abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hmem₂ : ∀ t, t ∈ D₂ ↔ |t + Real.pi / 2| ≤ δ := by
    intro t
    rw [hD₂def, mem_Icc, abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hDc : IsCompact (D₁ ∪ D₂) := isCompact_Icc.union isCompact_Icc
  have hv₁ : ∀ s, ∀ t ∈ D₁, ℓ (deriv (c s) t) < 0 := by
    intro s t ht
    obtain ⟨e1, -, e3⟩ := hD₁ t ((hmem₁ t).1 ht)
    rw [hvel]
    exact hcomb_neg (hθ0 s) (hθ1 s) e1 (neg_lt_zero.2 e3)
  have hv₂ : ∀ s, ∀ t ∈ D₂, 0 < ℓ (deriv (c s) t) := by
    intro s t ht
    obtain ⟨e1, -, e3⟩ := hD₂ t ((hmem₂ t).1 ht)
    rw [hvel]
    exact hcomb_pos (hθ0 s) (hθ1 s) e1 (neg_pos.2 e3)
  -- every stage of the motion is injective on the two intervals
  have hinj : ∀ s, InjOn (c s) (D₁ ∪ D₂) := by
    intro s
    have hgc : Continuous fun t => c s t 0 :=
      continuous_iff_continuousAt.2 fun t => (hxd s t).continuousAt
    have ha₁ : StrictAntiOn (fun t => c s t 0) D₁ := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hgc.continuousOn
      intro t ht
      rw [(hxd s t).deriv]
      exact hv₁ s t (interior_subset ht)
    have ha₂ : StrictMonoOn (fun t => c s t 0) D₂ := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hgc.continuousOn
      intro t ht
      rw [(hxd s t).deriv]
      exact hv₂ s t (interior_subset ht)
    have hp₁ : ∀ t ∈ D₁, 0 < c s t 1 := by
      intro t ht
      obtain ⟨-, e2, e3⟩ := hD₁ t ((hmem₁ t).1 ht)
      rw [hc1]
      exact hcomb_pos (hθ0 s) (hθ1 s) e2 e3
    have hp₂ : ∀ t ∈ D₂, c s t 1 < 0 := by
      intro t ht
      obtain ⟨-, e2, e3⟩ := hD₂ t ((hmem₂ t).1 ht)
      rw [hc1]
      exact hcomb_neg (hθ0 s) (hθ1 s) e2 e3
    intro t ht t' ht' heq
    have hx : (fun t => c s t 0) t = (fun t => c s t 0) t' := by
      show c s t 0 = c s t' 0
      rw [heq]
    rcases ht with ht | ht <;> rcases ht' with ht' | ht'
    · exact ha₁.injOn ht ht' hx
    · have e1 := hp₁ t ht
      have e2 := hp₂ t' ht'
      rw [heq] at e1
      exact absurd e1 (not_lt.2 e2.le)
    · have e1 := hp₂ t ht
      have e2 := hp₁ t' ht'
      rw [heq] at e1
      exact absurd e1 (not_lt.2 e2.le)
    · exact ha₂.injOn ht ht' hx
  -- the half-space and its frontier
  have hBcl : IsClosed {p : EuclideanSpace ℝ (Fin 3) | p 0 ≤ 0} :=
    isClosed_le ℓ.continuous continuous_const
  have hfr : ∀ p ∈ frontier {p : EuclideanSpace ℝ (Fin 3) | p 0 ≤ 0}, p 0 = 0 := fun p hp =>
    frontier_le_subset_eq ℓ.continuous continuous_const hp
  have hsep : ∀ (s₀ : ℝ) (_ : Unit), ∀ t₁ ∈ D₁ ∪ D₂, ∀ ε > 0, ∃ U ∈ 𝓝 (c s₀ t₁),
      ∀ (_ : Unit), ∀ t' ∈ D₁ ∪ D₂, c s₀ t' ∈ U → ∃ t, |t - t₁| < ε ∧ ∀ s, c s t' = c s t := by
    intro s₀ _ t₁ ht₁ ε hε
    have hKc : IsCompact ((D₁ ∪ D₂) \ Metric.ball t₁ ε) := hDc.diff Metric.isOpen_ball
    have himc : IsClosed (c s₀ '' ((D₁ ∪ D₂) \ Metric.ball t₁ ε)) :=
      (hKc.image (hcsd s₀).continuous).isClosed
    refine ⟨(c s₀ '' ((D₁ ∪ D₂) \ Metric.ball t₁ ε))ᶜ, himc.isOpen_compl.mem_nhds ?_, ?_⟩
    · rintro ⟨t', ⟨ht'D, ht'b⟩, heq⟩
      have e1 := hinj s₀ ht'D ht₁ heq
      rw [e1] at ht'b
      exact ht'b (Metric.mem_ball_self hε)
    · intro _ t' ht' hU
      refine ⟨t', ?_, fun s => rfl⟩
      by_contra hcon
      apply hU
      refine ⟨t', ⟨ht', ?_⟩, rfl⟩
      rw [Metric.mem_ball, Real.dist_eq]
      exact hcon
  have hreg : ∀ (s₀ : ℝ) (_ : Unit), ∀ t₁ ∈ D₁ ∪ D₂,
      (deriv (c s₀) t₁ ≠ 0 ∧ c s₀ t₁ ∉ frontier {p : EuclideanSpace ℝ (Fin 3) | p 0 ≤ 0}) ∨
      ∃ ℓ' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, ℓ' (deriv (c s₀) t₁) ≠ 0 ∧
        (∀ᶠ x in 𝓝 (c s₀ t₁), x ∈ frontier {p : EuclideanSpace ℝ (Fin 3) | p 0 ≤ 0} →
          ℓ' x = ℓ' (c s₀ t₁)) ∧
        ∀ s, c s t₁ = c s₀ t₁ := by
    intro s₀ _ t₁ ht₁
    have hvne : ℓ (deriv (c s₀) t₁) ≠ 0 := by
      rcases ht₁ with h | h
      · exact (hv₁ s₀ t₁ h).ne
      · exact (hv₂ s₀ t₁ h).ne'
    by_cases hcos : Real.cos t₁ = 0
    · right
      have hfix : C t₁ = γ t₁ := by
        rcases ht₁ with h | h
        · rw [hcos₁ t₁ ((hmem₁ t₁).1 h) hcos, h₁]
          simp [hC]
        · rw [hcos₂ t₁ ((hmem₂ t₁).1 h) hcos, h₂]
          simp [hC]
      have hcfix : ∀ s, c s t₁ = γ t₁ := fun s => by simp [hc, hfix]
      refine ⟨ℓ, hvne, Filter.Eventually.of_forall fun x hx => ?_, fun s => by
        rw [hcfix, hcfix]⟩
      rw [hℓ, hℓ, hfr x hx, hcfix, ← hfix]
      simp [hC, hcos]
    · left
      have hx0 : c s₀ t₁ 0 ≠ 0 := by
        rw [hc0]
        rcases lt_or_gt_of_ne hcos with h | h
        · exact (hcomb_neg (hθ0 _) (hθ1 _) (hneg t₁ h) h).ne
        · exact (hcomb_pos (hθ0 _) (hθ1 _) (hpos t₁ h) h).ne'
      exact ⟨fun h0 => hvne (by rw [h0, map_zero]), fun hfrm => hx0 (hfr _ hfrm)⟩
  obtain ⟨H, hH, hH1⟩ := IsotopyExtension.exists_isAmbientIsotopyRel_of_family (I := Unit) hBcl
    (fun _ => D₁ ∪ D₂) (fun _ => c) (fun _ => hcs)
    (fun s₀ => by
      rw [iUnion_const]
      exact hDc.image (hcsd s₀).continuous) hsep hreg
  refine ⟨H, hH, δ, hδpos, hδ3, fun t ht => ?_⟩
  have htD : t ∈ D₁ ∪ D₂ := by
    rcases ht with h | h
    · exact Or.inl ((hmem₁ t).2 h)
    · exact Or.inr ((hmem₂ t).2 h)
  have e1 := hH1 () t htD
  have e2 : c 0 t = γ t := by simp [hc, hθ, Real.smoothTransition.zero]
  have e3 : c 1 t = C t := by simp [hc, hθ, Real.smoothTransition.one]
  rw [e2, e3] at e1
  exact e1

/-- A parameter at which the cosine is at most `sin δ` in absolute value lies, up to a multiple
of `2π`, within `δ` of `π/2` or of `-π/2`. -/
theorem exists_int_abs_sub_le_of_abs_cos_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < Real.pi / 2) {t : ℝ}
    (ht : |Real.cos t| ≤ Real.sin δ) :
    ∃ m : ℤ, |t - m * (2 * Real.pi) - Real.pi / 2| ≤ δ ∨
      |t - m * (2 * Real.pi) + Real.pi / 2| ≤ δ := by
  have hpi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  set m : ℤ := toIocDiv h2pi (-Real.pi) t with hm
  set t' : ℝ := t - m * (2 * Real.pi) with ht'
  have hmem : t' ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    have h := toIocMod_mem_Ioc h2pi (-Real.pi) t
    rw [← self_sub_toIocDiv_zsmul, zsmul_eq_mul] at h
    exact h
  have hcos : Real.cos t' = Real.cos t := Real.cos_sub_int_mul_two_pi t m
  rw [← hcos] at ht
  obtain ⟨hlo, hhi⟩ := abs_le.1 ht
  have hup : Real.pi / 2 + δ ∈ Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have hdn : Real.pi / 2 - δ ∈ Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have hcup : Real.cos (Real.pi / 2 + δ) = -Real.sin δ := by
    rw [add_comm, Real.cos_add_pi_div_two]
  have hcdn : Real.cos (Real.pi / 2 - δ) = Real.sin δ := Real.cos_pi_div_two_sub δ
  refine ⟨m, ?_⟩
  rcases le_or_gt 0 t' with h0 | h0
  · left
    have hmem' : t' ∈ Icc 0 Real.pi := ⟨h0, by linarith [hmem.2]⟩
    have e3 : Real.pi / 2 - δ ≤ t' :=
      (Real.strictAntiOn_cos.le_iff_ge hmem' hdn).1 (by rw [hcdn]; exact hhi)
    have e4 : t' ≤ Real.pi / 2 + δ :=
      (Real.strictAntiOn_cos.le_iff_ge hup hmem').1 (by rw [hcup]; exact hlo)
    rw [abs_le]
    constructor <;> linarith
  · right
    have hmem' : -t' ∈ Icc 0 Real.pi := ⟨by linarith, by linarith [hmem.1]⟩
    have hc' : Real.cos (-t') = Real.cos t' := Real.cos_neg t'
    have e3 : Real.pi / 2 - δ ≤ -t' :=
      (Real.strictAntiOn_cos.le_iff_ge hmem' hdn).1 (by rw [hcdn, hc']; exact hhi)
    have e4 : -t' ≤ Real.pi / 2 + δ :=
      (Real.strictAntiOn_cos.le_iff_ge hup hmem').1 (by rw [hcup, hc']; exact hlo)
    rw [abs_le]
    constructor <;> linarith

/-- Every point of the plane `x = 0` of `ℝ³` lies on the frontier of the half-space `x ≤ 0`. -/
theorem mem_frontier_halfSpace {p : EuclideanSpace ℝ (Fin 3)} (hp : p 0 = 0) :
    p ∈ frontier {p : EuclideanSpace ℝ (Fin 3) | p 0 ≤ 0} := by
  have hsurj : Function.Surjective
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
    fun r => ⟨EuclideanSpace.single 0 r, by simp⟩
  have h1 := ((EuclideanSpace.proj (0 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).isOpenMap hsurj).preimage_frontier_eq_frontier_preimage
      (ContinuousLinearMap.continuous _) (Iic (0 : ℝ))
  rw [frontier_Iic] at h1
  have h2 : p ∈ (EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ⁻¹' {0} := hp
  rw [h1] at h2
  exact h2

/-- **Flat germ normalisation.**  Let `γ` be a smooth closed curve in `ℝ³` that lies in the
half-space `x < 0` where `cos t < 0` and in the half-space `x > 0` where `cos t > 0`, so that it
meets the plane `x = 0` exactly at the parameters `±π/2` up to periods; assume that the two
crossing points are distinct and that the crossings are transverse.  Then there is a
diffeomorphism `Λ` of `ℝ³`, with inverse `Λ'` and positive Jacobian determinant, that preserves
the plane `x = 0` and the half-space `x > 0` (hence also `x < 0`) and satisfies
`Λ (γ t) = (cos t, sin t, 0)` whenever `|cos t| ≤ η`, for some `η > 0`. -/
theorem exists_germ_normalisation {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ (2 * Real.pi))
    (hneg : ∀ t, Real.cos t < 0 → γ t 0 < 0) (hpos : ∀ t, 0 < Real.cos t → 0 < γ t 0)
    (hne : γ (Real.pi / 2) ≠ γ (-(Real.pi / 2)))
    (htr₁ : deriv (fun s => γ s 0) (Real.pi / 2) ≠ 0)
    (htr₂ : deriv (fun s => γ s 0) (-(Real.pi / 2)) ≠ 0) :
    ∃ (Λ Λ' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (η : ℝ), 0 < η ∧
      ContDiff ℝ ∞ Λ ∧ ContDiff ℝ ∞ Λ' ∧ LeftInverse Λ' Λ ∧ RightInverse Λ' Λ ∧
      (∀ x, 0 < (fderiv ℝ Λ x).det) ∧ (∀ x, Λ x 0 = 0 ↔ x 0 = 0) ∧
      (∀ x, 0 < Λ x 0 ↔ 0 < x 0) ∧
      ∀ t, |Real.cos t| ≤ η → Λ (γ t) = !₂[Real.cos t, Real.sin t, 0] := by
  have hpi := Real.pi_pos
  set f : ℝ → ℝ := fun s => γ s 0 with hf
  have hfd : Differentiable ℝ f := ((contDiff_euclidean.1 hγ) 0).differentiable (by simp)
  -- the crossings have the direction of those of the circle
  obtain ⟨hz₁, hdn₁⟩ := eq_zero_and_deriv_nonpos_of_sign_change hfd (t₀ := Real.pi / 2)
    (a := 0) (b := Real.pi) (by linarith) (by linarith)
    (fun t ht => hpos t (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩))
    (fun t ht => hneg t (Real.cos_neg_of_pi_div_two_lt_of_lt ht.1 (by linarith [ht.2])))
  have hnfd : Differentiable ℝ (fun t => -f t) := hfd.neg
  obtain ⟨hz₂, hdn₂⟩ := eq_zero_and_deriv_nonpos_of_sign_change hnfd (t₀ := -(Real.pi / 2))
    (a := -Real.pi) (b := 0) (by linarith) (by linarith)
    (fun t ht => by
      have h1 : Real.cos (-t) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [ht.2]) (by linarith [ht.1])
      rw [Real.cos_neg] at h1
      exact neg_pos.2 (hneg t h1))
    (fun t ht => neg_lt_zero.2 (hpos t (Real.cos_pos_of_mem_Ioo ⟨ht.1, by linarith [ht.2]⟩)))
  have hd₁ : deriv f (Real.pi / 2) < 0 := lt_of_le_of_ne hdn₁ htr₁
  have hd₂ : 0 < deriv f (-(Real.pi / 2)) := by
    have e : deriv (fun t => -f t) (-(Real.pi / 2)) = -deriv f (-(Real.pi / 2)) := deriv.fun_neg
    rw [e] at hdn₂
    exact lt_of_le_of_ne (by linarith) (Ne.symm htr₂)
  have hza : γ (Real.pi / 2) 0 = 0 := hz₁
  have hzb : γ (-(Real.pi / 2)) 0 = 0 := neg_eq_zero.1 hz₂
  -- the similarity that moves the crossing points to `(0, ±1, 0)`
  have hu : γ (Real.pi / 2) - γ (-(Real.pi / 2)) ≠ 0 := sub_ne_zero.2 hne
  have hu0 : (γ (Real.pi / 2) - γ (-(Real.pi / 2))) 0 = 0 := by
    rw [PiLp.sub_apply, hza, hzb, sub_zero]
  obtain ⟨A, hAdet, hA0, hAu⟩ := exists_planeSimilarity hu0 hu
  set m : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • (γ (Real.pi / 2) + γ (-(Real.pi / 2)))
    with hm
  have hm0 : m 0 = 0 := by
    rw [hm, PiLp.smul_apply, PiLp.add_apply, hza, hzb]
    simp
  have hA0' : ∀ p, (A (p - m)) 0 = p 0 := fun p => by
    rw [hA0, PiLp.sub_apply, hm0, sub_zero]
  set γ₁ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => A (γ t - m) with hγ₁
  have hγ₁s : ContDiff ℝ ∞ γ₁ := A.contDiff.comp (hγ.sub contDiff_const)
  have hγ₁0 : ∀ t, γ₁ t 0 = γ t 0 := fun t => hA0' (γ t)
  have hγ₁a : γ₁ (Real.pi / 2) = !₂[0, 1, 0] := by
    have e : γ (Real.pi / 2) - m = (1 / 2 : ℝ) • (γ (Real.pi / 2) - γ (-(Real.pi / 2))) := by
      rw [hm]
      module
    show A (γ (Real.pi / 2) - m) = _
    rw [e, map_smul, hAu]
    ext i
    fin_cases i <;> simp
  have hγ₁b : γ₁ (-(Real.pi / 2)) = !₂[0, -1, 0] := by
    have e : γ (-(Real.pi / 2)) - m =
        (-(1 / 2) : ℝ) • (γ (Real.pi / 2) - γ (-(Real.pi / 2))) := by
      rw [hm]
      module
    show A (γ (-(Real.pi / 2)) - m) = _
    rw [e, map_smul, hAu]
    ext i
    fin_cases i <;> simp
  have hfun : (fun s => γ₁ s 0) = f := funext hγ₁0
  obtain ⟨H, hH, δ, hδ, hδ', hHγ⟩ := exists_isAmbientIsotopyRel_eq_circle hγ₁s
    (fun t ht => by rw [hγ₁0]; exact hneg t ht) (fun t ht => by rw [hγ₁0]; exact hpos t ht)
    hγ₁a hγ₁b (by rw [hfun]; exact hd₁) (by rw [hfun]; exact hd₂)
  have hdetH := hH.det_pos 1
  obtain ⟨hsm, -, hst⟩ := hH
  obtain ⟨⟨K, hK, hKl, hKr⟩, hfix, hBB, hCC⟩ := hst 1
  have hH1 : ContDiff ℝ ∞ (H 1) := hsm.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun p => H 1 (A (p - m)), fun q => A.symm (K q) + m, Real.sin δ,
    Real.sin_pos_of_pos_of_lt_pi hδ (by linarith),
    hH1.comp (A.contDiff.comp (contDiff_id.sub contDiff_const)),
    (A.symm.contDiff.comp hK).add contDiff_const, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    show A.symm (K (H 1 (A (p - m)))) + m = p
    rw [hKl, A.symm_apply_apply, sub_add_cancel]
  · intro q
    show H 1 (A (A.symm (K q) + m - m)) = q
    rw [add_sub_cancel_right, A.apply_symm_apply, hKr]
  · intro x
    have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => A (p - m))
        (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) x := by
      have h2 := (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const m)
      rw [ContinuousLinearMap.comp_id] at h2
      exact h2
    have hd : HasFDerivAt (fun p => H 1 (A (p - m)))
        ((fderiv ℝ (H 1) (A (x - m))).comp
          (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) x :=
      ((hH1.differentiable (by simp)) (A (x - m))).hasFDerivAt.comp x h1
    have hmul : ((fderiv ℝ (H 1) (A (x - m))).comp
        (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))).det =
        (fderiv ℝ (H 1) (A (x - m))).det *
          (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det :=
      LinearMap.det_comp _ _
    rw [hd.fderiv, hmul]
    exact mul_pos (hdetH _) hAdet
  · intro x
    constructor
    · intro h
      have h2 : H 1 (H 1 (A (x - m))) = H 1 (A (x - m)) := hfix _ (mem_frontier_halfSpace h)
      have h3 : H 1 (A (x - m)) = A (x - m) := hKl.injective h2
      rw [← hA0' x, ← h3]
      exact h
    · intro h
      show H 1 (A (x - m)) 0 = 0
      rw [hfix _ (mem_frontier_halfSpace (by rw [hA0']; exact h)), hA0']
      exact h
  · intro x
    constructor
    · intro h
      by_contra hcon
      have h1 : A (x - m) ∈ {p : EuclideanSpace ℝ (Fin 3) | p 0 ≤ 0} := by
        show (A (x - m)) 0 ≤ 0
        rw [hA0']
        exact not_lt.1 hcon
      exact absurd h (not_lt.2 (hBB h1))
    · intro h
      have h1 : A (x - m) ∈ {p : EuclideanSpace ℝ (Fin 3) | p 0 ≤ 0}ᶜ := by
        show ¬ (A (x - m)) 0 ≤ 0
        rw [hA0']
        exact not_le.2 h
      exact not_le.1 (hCC h1)
  · intro t ht
    obtain ⟨n, hn⟩ := exists_int_abs_sub_le_of_abs_cos_le hδ hδ' ht
    have e1 : γ (t - n * (2 * Real.pi)) = γ t := hper.sub_int_mul_eq n
    have e2 := hHγ (t - n * (2 * Real.pi)) hn
    rw [Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi] at e2
    show H 1 (A (γ t - m)) = _
    rw [← e1]
    exact e2

namespace Link

/-- **Flat germ normalisation for knots.**  Let `k` be a knot in `ℝ³` that lies in the half-space
`x < 0` where `cos t < 0` and in the half-space `x > 0` where `cos t > 0`, and that crosses the
plane `x = 0` transversally.  Then there is a smooth bijection `Λ` of `ℝ³` with positive Jacobian
determinant that preserves the half-space `x > 0` and the plane `x = 0` and satisfies
`Λ (k t) = (cos t, sin t, 0)` whenever `|cos t| ≤ η`, for some `η > 0`. -/
theorem exists_germ_normalisation
    (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hneg : ∀ t, Real.cos t < 0 → k 0 t 0 < 0) (hpos : ∀ t, 0 < Real.cos t → 0 < k 0 t 0)
    (htr : ∀ t, Real.cos t = 0 → deriv (fun s => k 0 s 0) t ≠ 0) :
    ∃ (Λ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (η : ℝ), 0 < η ∧
      ContDiff ℝ ∞ Λ ∧ Function.Bijective Λ ∧ (∀ x, 0 < (fderiv ℝ Λ x).det) ∧
      (∀ x, 0 < Λ x 0 ↔ 0 < x 0) ∧ (∀ x, Λ x 0 = 0 ↔ x 0 = 0) ∧
      ∀ t, |Real.cos t| ≤ η → Λ (k 0 t) = !₂[Real.cos t, Real.sin t, 0] := by
  have hne : k 0 (Real.pi / 2) ≠ k 0 (-(Real.pi / 2)) := by
    intro h
    obtain ⟨-, n, hn⟩ := k.injective h
    have h2 : (1 : ℝ) = 2 * n := by
      have h3 : Real.pi * 1 = Real.pi * (2 * n) := by linarith
      exact mul_left_cancel₀ Real.pi_pos.ne' h3
    have h3 : (1 : ℤ) = 2 * n := by exact_mod_cast h2
    omega
  obtain ⟨Λ, Λ', η, hη, hΛ, -, hl, hr, hdet, h0, hp, heq⟩ :=
    Knot.exists_germ_normalisation (k.contDiff 0) (k.periodic 0) hneg hpos hne
      (htr _ Real.cos_pi_div_two) (htr _ (by rw [Real.cos_neg, Real.cos_pi_div_two]))
  exact ⟨Λ, η, hη, hΛ, ⟨hl.injective, hr.surjective⟩, hdet, hp, h0, heq⟩

end Link

end Knot
