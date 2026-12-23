/-
The algebraic number of zeros of a normal section and the winding of its boundary values.
-/
import Canon.Lemmas.Knot.GordonLitherland.BoundarySum
import Canon.Lemmas.Knot.GordonLitherland.ZeroDensity
import Canon.Knot.Complement
import Canon.Lemmas.Braid.AngularForm
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# The index sum of a normal section

A field `U` normal to a surface `F` in space and a function `b` give near every point a map to
the plane, well defined up to the sign of its first coordinate.  The pullback of the angular
form of the plane, cut off near the origin, is a twisted one-form whose exterior derivative is
concentrated near the common zeros.  By the formula of Stokes the winding of the pair along the
edge is `2π` times the sum of the signs of the index density at the zeros.

## Main results

* `Knot.EdgeParam.curl_sectionForm`: the exterior derivative of the cut-off angular form.
* `Knot.sum_integral_angVel_eq_two_pi_mul_sum_sign`: the index sum.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter MeasureTheory

noncomputable section

namespace Knot

/-- A cut-off of the squared radius: smooth, zero near the origin and one beyond `δ`, together
with its quotient by the squared radius. -/
theorem exists_radialCutoff {δ : ℝ} (hδ : 0 < δ) :
    ∃ χ h : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ h ∧ (∀ u, u * h u = χ u) ∧ χ 0 = 0 ∧
      (∀ u, δ ≤ u → χ u = 1) ∧ ∀ u, δ < u → deriv χ u = 0 := by
  set χ : ℝ → ℝ := fun u => Real.smoothTransition ((2 * u - δ) / δ) with hχ
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const δ)
  have h0 : ∀ u, u ≤ δ / 2 → χ u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  have h1 : ∀ u, δ ≤ u → χ u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ]; linarith)
  refine ⟨χ, fun u => χ u / u, hχs, ?_, fun u => ?_, h0 0 (by linarith), h1, fun u hu => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u < δ / 2
    · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) ?_
      filter_upwards [Iio_mem_nhds hu] with v hv
      rw [h0 v (mem_Iio.1 hv).le, zero_div]
    · exact hχs.contDiffAt.div contDiffAt_id (by linarith [not_lt.1 hu])
  · rcases eq_or_ne u 0 with rfl | hu
    · simp [h0 0 (by linarith)]
    · exact mul_div_cancel₀ _ hu
  · have he : χ =ᶠ[𝓝 u] fun _ => (1 : ℝ) :=
      (eventually_gt_nhds hu).mono fun v hv => h1 v hv.le
    rw [he.deriv_eq, deriv_const]

/-- The angular form of the plane has total mass `2π` at the origin, read with a radial
cut-off. -/
theorem integral_deriv_cutoff {χ : ℝ → ℝ} {δ : ℝ} (hχ : ContDiff ℝ ∞ χ) (hδ : 0 < δ)
    (h0 : χ 0 = 0) (h1 : ∀ u, δ ≤ u → χ u = 1) (hd : ∀ u, δ < u → deriv χ u = 0) :
    ∫ w : ℝ × ℝ, 2 * deriv χ (w.1 ^ 2 + w.2 ^ 2) = 2 * Real.pi := by
  rw [← integral_comp_polarCoord_symm]
  have hrad : ∀ p : ℝ × ℝ, p.1 • (2 * deriv χ ((polarCoord.symm p).1 ^ 2 +
      (polarCoord.symm p).2 ^ 2)) = (p.1 * (2 * deriv χ (p.1 ^ 2))) * 1 := fun p => by
    rw [polarCoord_symm_apply]
    simp only [smul_eq_mul, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  simp only [hrad]
  rw [polarCoord_target, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun r : ℝ => r * (2 * deriv χ (r ^ 2))) (fun _ : ℝ => (1 : ℝ))]
  set R := δ + 1 with hR
  have hcut : ∫ r in Ioi (0 : ℝ), r * (2 * deriv χ (r ^ 2)) =
      ∫ r in Ioc (0 : ℝ) R, r * (2 * deriv χ (r ^ 2)) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self fun r hr => ?_
    have hr' : R < r := by
      by_contra hle
      exact hr.2 ⟨hr.1, not_lt.1 hle⟩
    rw [hd _ (by nlinarith), mul_zero, mul_zero]
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) R, HasDerivAt (fun r => χ (r ^ 2))
      (r * (2 * deriv χ (r ^ 2))) r := fun r _ => by
    have h := ((hχ.differentiable (by simp) _).hasDerivAt).comp r (hasDerivAt_pow 2 r)
    exact h.congr_deriv (by simp; ring)
  rw [hcut, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_id.mul (continuous_const.mul
        ((hχ.continuous_deriv (by simp)).comp (continuous_pow 2)))).intervalIntegrable _ _)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, h0, sub_zero]
  rw [h1 _ (by rw [hR]; nlinarith)]
  simp [Real.pi_nonneg, two_mul]

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}
  {U : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {b : EuclideanSpace ℝ (Fin 3) → ℝ} {W : Set (EuclideanSpace ℝ (Fin 3))}

/-- The twisted one-form of a normal field and a function: the angular form of the pair, cut
off by a function `h` of the squared radius. -/
def sectionForm (h : ℝ → ℝ) (U : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (b : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  h (‖U x‖ ^ 2 + b x ^ 2) • ((innerSL ℝ (U x)).smulRight (fderiv ℝ b x) -
    b x • (ContinuousLinearMap.bilinearComp (innerSL ℝ)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) (fderiv ℝ U x) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))

/-- The values of the twisted form. -/
theorem sectionForm_apply (h : ℝ → ℝ) (x n w : EuclideanSpace ℝ (Fin 3)) :
    sectionForm h U b x n w = h (‖U x‖ ^ 2 + b x ^ 2) *
      (⟪U x, n⟫_ℝ * fderiv ℝ b x w - b x * ⟪fderiv ℝ U x w, n⟫_ℝ) := by
  simp [sectionForm, real_inner_comm n (fderiv ℝ U x w)]

/-- The twisted form is smooth where its ingredients are. -/
theorem contDiffOn_sectionForm {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hW : IsOpen W)
    (hU : ContDiffOn ℝ ∞ U W) (hb : ContDiffOn ℝ ∞ b W) :
    ContDiffOn ℝ ∞ (sectionForm h U b) W := by
  have hDb : ContDiffOn ℝ ∞ (fderiv ℝ b) W := hb.fderiv_of_isOpen hW (by simp)
  have hDU : ContDiffOn ℝ ∞ (fderiv ℝ U) W := hU.fderiv_of_isOpen hW (by simp)
  refine contDiffOn_clm_apply.2 fun n => contDiffOn_clm_apply.2 fun w => ?_
  simp only [sectionForm_apply]
  exact (hh.comp_contDiffOn ((hU.norm_sq ℝ).add (hb.pow 2))).mul
    (((hU.inner ℝ contDiffOn_const).mul (hDb.clm_apply contDiffOn_const)).sub
      (hb.mul ((hDU.clm_apply contDiffOn_const).inner ℝ contDiffOn_const)))

namespace EdgeParam

variable (c : EdgeParam F C)

/-- The pair formed by the normal component and the function, in the parameters of a chart. -/
def sectionMap (U : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (b : EuclideanSpace ℝ (Fin 3) → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (⟪U (c.param q), c.normal q⟫_ℝ, b (c.param q))

/-- The pair is smooth. -/
theorem contDiffOn_sectionMap (hU : ContDiffOn ℝ ∞ U W) (hb : ContDiffOn ℝ ∞ b W) :
    ContDiffOn ℝ ∞ (c.sectionMap U b) (c.dom ∩ c.param ⁻¹' W) :=
  ((hU.comp (c.contDiffOn_param.mono inter_subset_left) fun _ hq => hq.2).inner ℝ
      (c.contDiffOn_normal.mono inter_subset_left)).prodMk
    (hb.comp (c.contDiffOn_param.mono inter_subset_left) fun _ hq => hq.2)

/-- On the surface a normal field is the multiple of the unit normal by its component. -/
theorem eq_sectionMap_fst_smul (hUn : ∀ x ∈ F, ∀ w ∈ tangentConeAt ℝ F x, ⟪U x, w⟫_ℝ = 0)
    {q : ℝ × ℝ} (hq : q ∈ c.dom) (h0 : 0 ≤ q.2) :
    U (c.param q) = (c.sectionMap U b q).1 • c.normal q :=
  c.eq_smul_normal hq fun ξ =>
    hUn _ (c.param_mem hq h0) _ ((c.mem_tangentConeAt_iff hq h0).2 (mem_range_self ξ))

/-- On the surface the squared radius of the pair is that of the field and the function. -/
theorem sectionMap_sq (hUn : ∀ x ∈ F, ∀ w ∈ tangentConeAt ℝ F x, ⟪U x, w⟫_ℝ = 0)
    {q : ℝ × ℝ} (hq : q ∈ c.dom) (h0 : 0 ≤ q.2) :
    (c.sectionMap U b q).1 ^ 2 + (c.sectionMap U b q).2 ^ 2 =
      ‖U (c.param q)‖ ^ 2 + b (c.param q) ^ 2 := by
  conv_rhs => rw [c.eq_sectionMap_fst_smul (b := b) hUn hq h0, norm_smul, c.norm_normal hq,
    mul_one, Real.norm_eq_abs, sq_abs]
  rfl

/-- The derivative of the pair, on the surface, in terms of those of the field and the
function. -/
theorem fderiv_sectionMap (hW : IsOpen W) (hU : ContDiffOn ℝ ∞ U W) (hb : ContDiffOn ℝ ∞ b W)
    (hUn : ∀ x ∈ F, ∀ w ∈ tangentConeAt ℝ F x, ⟪U x, w⟫_ℝ = 0)
    {q : ℝ × ℝ} (hq : q ∈ c.dom) (h0 : 0 ≤ q.2) (hqW : c.param q ∈ W) (ξ : ℝ × ℝ) :
    fderiv ℝ (c.sectionMap U b) q ξ =
      (⟪fderiv ℝ U (c.param q) (fderiv ℝ c.param q ξ), c.normal q⟫_ℝ,
        fderiv ℝ b (c.param q) (fderiv ℝ c.param q ξ)) := by
  have hN := ((c.contDiffOn_normal.contDiffAt (c.isOpen_dom.mem_nhds hq)).differentiableAt
    (by simp)).hasFDerivAt
  have hUd := ((hU.contDiffAt (hW.mem_nhds hqW)).differentiableAt (by simp)).hasFDerivAt.comp q
    (c.hasFDerivAt_param hq)
  have hbd := ((hb.contDiffAt (hW.mem_nhds hqW)).differentiableAt (by simp)).hasFDerivAt.comp q
    (c.hasFDerivAt_param hq)
  have hNN : ⟪c.normal q, fderiv ℝ c.normal q ξ⟫_ℝ = 0 := by
    have h1 : (fun r => ⟪c.normal r, c.normal r⟫_ℝ) =ᶠ[𝓝 q] fun _ => (1 : ℝ) :=
      Filter.mem_of_superset (c.isOpen_dom.mem_nhds hq) fun r hr =>
        show ⟪c.normal r, c.normal r⟫_ℝ = 1 by
          rw [real_inner_self_eq_norm_sq, c.norm_normal hr, one_pow]
    have h2 := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A ξ) (h1.fderiv_eq (𝕜 := ℝ))
    rw [fderiv_inner_apply (𝕜 := ℝ) hN.differentiableAt hN.differentiableAt,
      real_inner_comm (c.normal q) (fderiv ℝ c.normal q ξ)] at h2
    simp at h2
    linarith
  have he := ((hUd.inner ℝ hN).prodMk hbd).fderiv
  rw [show c.sectionMap U b = fun r => (⟪(U ∘ c.param) r, c.normal r⟫_ℝ, (b ∘ c.param) r) from rfl,
    he]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    fderivInnerCLM_apply, Function.comp_apply]
  rw [c.eq_sectionMap_fst_smul (b := b) hUn hq h0, inner_smul_left, hNN, mul_zero, zero_add]

/-- The Jacobian of the pair is the index density. -/
theorem det_fderiv_sectionMap (hW : IsOpen W) (hU : ContDiffOn ℝ ∞ U W)
    (hb : ContDiffOn ℝ ∞ b W) (hUn : ∀ x ∈ F, ∀ w ∈ tangentConeAt ℝ F x, ⟪U x, w⟫_ℝ = 0)
    {q : ℝ × ℝ} (hq : q ∈ c.dom) (h0 : 0 ≤ q.2) (hqW : c.param q ∈ W) :
    (fderiv ℝ (c.sectionMap U b) q).det = c.jac U b q := by
  rw [det_plane, c.fderiv_sectionMap hW hU hb hUn hq h0 hqW,
    c.fderiv_sectionMap hW hU hb hUn hq h0 hqW]
  simp only [jac]
  ring

/-- The exterior derivative of the cut-off angular form is the index density times twice the
derivative of the cut-off. -/
theorem curl_sectionForm {χ h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hχ : ∀ u, u * h u = χ u)
    (hW : IsOpen W) (hU : ContDiffOn ℝ ∞ U W) (hb : ContDiffOn ℝ ∞ b W)
    (hUn : ∀ x ∈ F, ∀ w ∈ tangentConeAt ℝ F x, ⟪U x, w⟫_ℝ = 0)
    {q : ℝ × ℝ} (hq : q ∈ c.upper) (hqW : c.param q ∈ W) :
    c.curl (sectionForm h U b) q =
      2 * deriv χ ((c.sectionMap U b q).1 ^ 2 + (c.sectionMap U b q).2 ^ 2) * c.jac U b q := by
  set g := c.sectionMap U b with hg
  have hd1 : c.dom ∩ c.param ⁻¹' W ∈ 𝓝 q := inter_mem (c.isOpen_dom.mem_nhds hq.1)
    ((c.hasFDerivAt_param hq.1).continuousAt.preimage_mem_nhds (hW.mem_nhds hqW))
  have hgs : ContDiffAt ℝ ∞ g q := (c.contDiffOn_sectionMap hU hb).contDiffAt hd1
  have hgd : HasFDerivAt g (fderiv ℝ g q) q :=
    (hgs.differentiableAt (by simp)).hasFDerivAt
  have hgdd : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) q) q :=
    ((hgs.fderiv_right (m := 1) (by norm_num; exact ENat.LEInfty.out)).differentiableAt one_ne_zero).hasFDerivAt
  have hsymm : IsSymmSndFDerivAt ℝ g q :=
    hgs.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
  have hev : ∀ ξ, (fun r => c.pullForm (sectionForm h U b) r ξ) =ᶠ[𝓝 q] fun r =>
      h ((g r).1 ^ 2 + (g r).2 ^ 2) *
        ((g r).1 * (fderiv ℝ g r ξ).2 - (g r).2 * (fderiv ℝ g r ξ).1) := by
    intro ξ
    filter_upwards [hd1, c.isOpen_upper.mem_nhds hq] with r hr hru
    rw [pullForm, sectionForm_apply, c.fderiv_sectionMap hW hU hb hUn hr.1 (le_of_lt hru.2) hr.2,
      c.sectionMap_sq hUn hr.1 (le_of_lt hru.2)]
    rfl
  have h1 := hgd.fst
  have h2 := hgd.snd
  have hhu : DifferentiableAt ℝ h ((g q).1 ^ 2 + (g q).2 ^ 2) := hh.differentiable (by simp) _
  have hder : ∀ ξ η : ℝ × ℝ, fderiv ℝ (fun r => c.pullForm (sectionForm h U b) r ξ) q η =
      deriv h ((g q).1 ^ 2 + (g q).2 ^ 2) *
          (2 * ((g q).1 * (fderiv ℝ g q η).1 + (g q).2 * (fderiv ℝ g q η).2)) *
          ((g q).1 * (fderiv ℝ g q ξ).2 - (g q).2 * (fderiv ℝ g q ξ).1) +
        h ((g q).1 ^ 2 + (g q).2 ^ 2) *
          ((fderiv ℝ g q η).1 * (fderiv ℝ g q ξ).2 + (g q).1 * (fderiv ℝ (fderiv ℝ g) q η ξ).2 -
            (fderiv ℝ g q η).2 * (fderiv ℝ g q ξ).1 -
            (g q).2 * (fderiv ℝ (fderiv ℝ g) q η ξ).1) := by
    intro ξ η
    have ha := hgdd.clm_apply (hasFDerivAt_const ξ q)
    have hu := (h1.pow 2).add (h2.pow 2)
    have hp := (hhu.hasDerivAt.comp_hasFDerivAt q hu).mul
      ((h1.mul ha.snd).sub (h2.mul ha.fst))
    rw [((hev ξ).fderiv_eq.trans hp.fderiv)]
    simp
    ring
  rw [curl, hder, hder, hsymm (0, 1) (1, 0), ← c.det_fderiv_sectionMap hW hU hb hUn hq.1
    (le_of_lt hq.2) hqW, ← hg, det_plane]
  set u := (g q).1 ^ 2 + (g q).2 ^ 2 with hu
  have hχu : deriv χ u = h u + u * deriv h u := by
    have hd : HasDerivAt χ (1 * h u + u * deriv h u) u := by
      rw [show χ = fun v => v * h v from funext fun v => (hχ v).symm]
      exact (hasDerivAt_id u).mul hhu.hasDerivAt
    rw [hd.deriv, one_mul]
  rw [hχu, hu]
  ring

/-- Near a transverse zero off the edge the pair is an injective map onto a neighbourhood of
the origin, with a Jacobian of constant sign. -/
theorem exists_sectionMap_localDiffeo (hW : IsOpen W) (hU : ContDiffOn ℝ ∞ U W)
    (hb : ContDiffOn ℝ ∞ b W) (hUn : ∀ x ∈ F, ∀ w ∈ tangentConeAt ℝ F x, ⟪U x, w⟫_ℝ = 0)
    {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ c.upper) {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O)
    (hOW : O ⊆ W) (hqO : c.param q₀ ∈ O) {σ : ℝ} (hσ : 0 < σ * c.jac U b q₀)
    (hz : c.sectionMap U b q₀ = 0) :
    ∃ G : Set (ℝ × ℝ), IsOpen G ∧ q₀ ∈ G ∧ G ⊆ c.upper ∩ c.param ⁻¹' O ∧
      InjOn (c.sectionMap U b) G ∧ (∀ q ∈ G, 0 < σ * c.jac U b q) ∧
      c.sectionMap U b '' G ∈ 𝓝 (0 : ℝ × ℝ) := by
  have hop : IsOpen (c.upper ∩ c.param ⁻¹' O) :=
    (c.contDiffOn_param.continuousOn.mono inter_subset_left).isOpen_inter_preimage
      c.isOpen_upper hO
  have hd : c.dom ∩ c.param ⁻¹' W ∈ 𝓝 q₀ := mem_of_superset (hop.mem_nhds ⟨hq₀, hqO⟩)
    fun q hq => ⟨hq.1.1, hOW hq.2⟩
  have hgs : ContDiffAt ℝ ∞ (c.sectionMap U b) q₀ :=
    (c.contDiffOn_sectionMap hU hb).contDiffAt hd
  have hdet := c.det_fderiv_sectionMap hW hU hb hUn hq₀.1 (le_of_lt hq₀.2) (hOW hqO)
  have hne : (fderiv ℝ (c.sectionMap U b) q₀).det ≠ 0 := by
    rw [hdet]
    intro h0
    simp [h0] at hσ
  have hstrict : HasStrictFDerivAt (c.sectionMap U b)
      ((fderiv ℝ (c.sectionMap U b) q₀).toContinuousLinearEquivOfDetNeZero hne :
        ℝ × ℝ →L[ℝ] ℝ × ℝ) q₀ := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hgs.hasStrictFDerivAt (by simp)
  set e := hstrict.toOpenPartialHomeomorph (c.sectionMap U b) with he
  have hcont : ContinuousAt (fun q => (fderiv ℝ (c.sectionMap U b) q).det) q₀ :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      (hgs.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hjc : ∀ᶠ q in 𝓝 q₀, 0 < σ * c.jac U b q := by
    have h1 : ∀ᶠ q in 𝓝 q₀, 0 < σ * (fderiv ℝ (c.sectionMap U b) q).det :=
      (continuousAt_const.mul hcont).eventually (eventually_gt_nhds (by simpa [hdet] using hσ))
    filter_upwards [h1, hop.mem_nhds ⟨hq₀, hqO⟩] with q hq hq'
    rwa [c.det_fderiv_sectionMap hW hU hb hUn hq'.1.1 (le_of_lt hq'.1.2) (hOW hq'.2)] at hq
  obtain ⟨G, hG, hGo, hqG⟩ := eventually_nhds_iff.1 (hjc.and
    ((e.open_source.eventually_mem hstrict.mem_toOpenPartialHomeomorph_source).and
      (hop.eventually_mem ⟨hq₀, hqO⟩)))
  refine ⟨G, hGo, hqG, fun q hq => (hG q hq).2.2, ?_, fun q hq => (hG q hq).1, ?_⟩
  · rw [← hstrict.toOpenPartialHomeomorph_coe]
    exact e.injOn.mono fun q hq => (hG q hq).2.1
  · have h1 := hstrict.map_nhds_eq_of_equiv
    rw [← hz, ← h1]
    exact image_mem_map (hGo.mem_nhds hqG)

end EdgeParam

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The integral of the exterior derivative of the cut-off form near one transverse zero. -/
theorem setIntegral_mul_curl_eq_two_pi_mul {σ : ℝ} (hσ : |σ| = 1) (c : EdgeParam F C)
    {χ h : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hχs : ContDiff ℝ ∞ χ) (hh : ContDiff ℝ ∞ h)
    (hχh : ∀ u, u * h u = χ u) (hχ0 : χ 0 = 0) (hχ1 : ∀ u, δ ≤ u → χ u = 1)
    (hχd : ∀ u, δ < u → deriv χ u = 0)
    (hW : IsOpen W) (hU : ContDiffOn ℝ ∞ U W)
    (hb : ContDiffOn ℝ ∞ b W) (hUn : ∀ x ∈ F, ∀ w ∈ tangentConeAt ℝ F x, ⟪U x, w⟫_ℝ = 0)
    (hFW : F ⊆ W) {G : Set (ℝ × ℝ)} (hG : IsOpen G) (hGu : G ⊆ c.upper)
    (hinj : InjOn (c.sectionMap U b) G) (hjac : ∀ q ∈ G, 0 < σ * c.jac U b q)
    (hδG : ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 ≤ δ → w ∈ c.sectionMap U b '' G)
    {η : EuclideanSpace ℝ (Fin 3) → ℝ} (hout : ∀ q ∈ c.upper, q ∉ G → η (c.param q) = 0)
    (hone : ∀ q ∈ G, (c.sectionMap U b q).1 ^ 2 + (c.sectionMap U b q).2 ^ 2 ≤ δ →
      η (c.param q) = 1) :
    ∫ q in c.upper, η (c.param q) * c.curl (sectionForm h U b) q = 2 * Real.pi * σ := by
  have hqW : ∀ q ∈ c.upper, c.param q ∈ W := fun q hq =>
    hFW (c.param_mem hq.1 (le_of_lt hq.2))
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero c.isOpen_upper.measurableSet hGu
    fun q hq => by rw [hout q hq.1 hq.2, zero_mul]]
  set F₀ : ℝ × ℝ → ℝ := fun w => 2 * deriv χ (w.1 ^ 2 + w.2 ^ 2) with hF₀
  have heq : ∀ q ∈ G, η (c.param q) * c.curl (sectionForm h U b) q =
      σ * (|(fderiv ℝ (c.sectionMap U b) q).det| * F₀ (c.sectionMap U b q)) := by
    intro q hq
    have hj : c.jac U b q = σ * |c.jac U b q| := by
      rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
      · have h0 := hjac q hq
        rw [one_mul] at h0 ⊢
        rw [abs_of_pos h0]
      · have h0 := hjac q hq
        rw [abs_of_neg (by linarith)]
        ring
    rw [c.curl_sectionForm hh hχh hW hU hb hUn (hGu hq) (hqW q (hGu hq)),
      c.det_fderiv_sectionMap hW hU hb hUn (hGu hq).1 (le_of_lt (hGu hq).2) (hqW q (hGu hq))]
    by_cases hu : (c.sectionMap U b q).1 ^ 2 + (c.sectionMap U b q).2 ^ 2 ≤ δ
    · rw [hone q hq hu, hF₀]
      conv_lhs => rw [hj]
      ring
    · simp [hF₀, hχd _ (not_le.1 hu)]
  rw [setIntegral_congr_fun hG.measurableSet heq, integral_const_mul]
  have hderiv : ∀ q ∈ G, HasFDerivWithinAt (c.sectionMap U b)
      (fderiv ℝ (c.sectionMap U b) q) G q := fun q hq =>
    ((((c.contDiffOn_sectionMap hU hb).mono fun r hr =>
      (⟨(hGu hr).1, hqW r (hGu hr)⟩ : r ∈ c.dom ∩ c.param ⁻¹' W)).contDiffAt
        (hG.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [show (∫ q in G, |(fderiv ℝ (c.sectionMap U b) q).det| * F₀ (c.sectionMap U b q)) =
      ∫ w in c.sectionMap U b '' G, F₀ w by
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hG.measurableSet hderiv hinj]
    rfl]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_,
    integral_deriv_cutoff hχs hδ hχ0 hχ1 hχd, mul_comm]
  rw [hF₀]
  simp only
  rw [hχd _ (not_le.1 fun hle => hw (hδG w hle)), mul_zero]

/-- **The index sum.**  The winding along the edge of the pair formed by the normal component of
`U` and by `b` is `2π` times the sum of the signs of the index density at the common zeros. -/
theorem sum_integral_angVel_eq_two_pi_mul_sum_sign (hF : L.IsSpanningSurface F) (hW : IsOpen W)
    (hFW : F ⊆ W) (hU : ContDiffOn ℝ ∞ U W) (hb : ContDiffOn ℝ ∞ b W)
    (hUn : ∀ x ∈ F, ∀ w ∈ tangentConeAt ℝ F x, ⟪U x, w⟫_ℝ = 0)
    {Z : Finset (EuclideanSpace ℝ (Fin 3))} (hZ : ∀ x, x ∈ Z ↔ x ∈ F ∧ b x = 0 ∧ U x = 0)
    (hZL : ∀ x ∈ Z, x ∉ L.carrier) {k : EuclideanSpace ℝ (Fin 3) → ℤ}
    (hk : ∀ z ∈ Z, ∃ c : EdgeParam F L.carrier, z ∈ c.chart.source ∧
      ((0 < c.jac U b (c.coord z) ∧ k z = 1) ∨ (c.jac U b (c.coord z) < 0 ∧ k z = -1)))
    {ν : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (hνs : ∀ j, ContDiff ℝ ∞ (ν j))
    (hν : ∀ j t, ‖ν j t‖ = 1 ∧ ∀ w ∈ tangentConeAt ℝ F (L j t), ⟪ν j t, w⟫_ℝ = 0)
    (hsign : ∀ j t, ∀ w ∈ posTangentConeAt F (L j t), (∀ a : ℝ, w ≠ a • deriv (L j) t) →
      0 < ⟪ν j t, cross (deriv (L j) t) w⟫_ℝ) :
    ∑ j, ∫ t in (0 : ℝ)..2 * Real.pi,
        Link.AngularForm.angVel (fun t => ⟪U (L j t), ν j t⟫_ℝ) (fun t => b (L j t)) t =
      2 * Real.pi * ∑ z ∈ Z, (k z : ℝ) := by
  classical
  have hFc : IsCompact F := hF.1
  have hint := hF.2.2.1
  have hedge := hF.2.2.2
  have hCc : IsClosed L.carrier := L.isClosed_carrier
  obtain ⟨O, hOmem, hOdisj⟩ := Z.finite_toSet.t2_separation
  rcases F.eq_empty_or_nonempty with hFe | ⟨p₀, hp₀⟩
  · have : IsEmpty (Fin n) := ⟨fun i => Set.notMem_empty _ (hFe ▸ hF.apply_mem i 0)⟩
    simp [Finset.eq_empty_of_forall_notMem fun x hx =>
      Set.notMem_empty x (hFe ▸ ((hZ x).1 hx).1)]
  have : Nonempty (EdgeParam F L.carrier) :=
    ⟨(exists_edgeParam hCc hint hedge hp₀).choose⟩
  choose! d hd hdk using hk
  have hlocal : ∀ z ∈ Z, ∃ (G : Set (ℝ × ℝ)) (V : Set (EuclideanSpace ℝ (Fin 3))),
      IsOpen G ∧ G ⊆ (d z).upper ∧ InjOn ((d z).sectionMap U b) G ∧
      (∀ q ∈ G, 0 < (k z : ℝ) * (d z).jac U b q ∧ (d z).param q ∈ O z) ∧
      (d z).sectionMap U b '' G ∈ 𝓝 (0 : ℝ × ℝ) ∧
      IsOpen V ∧ z ∈ V ∧ V ⊆ (d z).chart.source ∩ W ∩ O z ∧ Disjoint V L.carrier ∧
      ∀ q ∈ (d z).upper, (d z).param q ∈ V → q ∈ G := by
    intro z hz
    obtain ⟨hzF, hzb, hzU⟩ := (hZ z).1 hz
    obtain ⟨hq₀d, hq₀0, hq₀p⟩ := (d z).coord_mem_dom (hd z hz) hzF
    have hq₀ : (d z).coord z ∈ (d z).upper := ⟨hq₀d, lt_of_le_of_ne hq₀0 fun h =>
      hZL z hz (hq₀p ▸ ((d z).param_mem_edge_iff hq₀d).2 h.symm)⟩
    have hσ : 0 < (k z : ℝ) * (d z).jac U b ((d z).coord z) := by
      rcases hdk z hz with ⟨h, he⟩ | ⟨h, he⟩ <;> simp [he, h]
    have hzero : (d z).sectionMap U b ((d z).coord z) = 0 := by
      simp [EdgeParam.sectionMap, hq₀p, hzb, hzU]
    obtain ⟨G, hGo, hqG, hGs, hinj, hj, him⟩ :=
      (d z).exists_sectionMap_localDiffeo hW hU hb hUn hq₀
        ((hW.inter (hOmem z).2)) inter_subset_left
        (by rw [hq₀p]; exact ⟨hFW hzF, (hOmem z).1⟩) hσ hzero
    refine ⟨G, ((d z).chart.source ∩ (d z).coord ⁻¹' G) ∩ (W ∩ O z) ∩ (L.carrier)ᶜ, hGo,
      fun q hq => (hGs hq).1, hinj, fun q hq => ⟨hj q hq, (hGs hq).2.2⟩, him, ?_,
      ⟨⟨⟨hd z hz, hqG⟩, hFW hzF, (hOmem z).1⟩, hZL z hz⟩,
      fun x hx => ⟨⟨hx.1.1.1, hx.1.2.1⟩, hx.1.2.2⟩,
      disjoint_left.2 fun x hx => hx.2, fun q hq hqV => ?_⟩
    · exact (((d z).contDiffOn_coord.continuousOn.isOpen_inter_preimage (d z).chart.open_source
        hGo).inter (hW.inter (hOmem z).2)).inter hCc.isOpen_compl
    · have h : (d z).coord ((d z).param q) ∈ G := hqV.1.1.2
      rwa [(d z).coord_param hq.1] at h
  choose! G V hGo hGu hinj hGj hGim hVo hzV hVs hVL hVG using hlocal
  have hball : ∀ z ∈ Z, ∃ r > 0, Metric.closedBall z r ⊆ V z := fun z hz =>
    Metric.nhds_basis_closedBall.mem_iff.1 ((hVo z hz).mem_nhds (hzV z hz))
  choose! r hr hrV using hball
  set T : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ z ∈ Z, Metric.ball z (r z / 2) with hT
  have hK : IsCompact (F \ T) :=
    hFc.diff (isOpen_biUnion fun z _ => Metric.isOpen_ball)
  have hsq : ContinuousOn (fun x => ‖U x‖ ^ 2 + b x ^ 2) W :=
    ((hU.continuousOn.norm).pow 2).add (hb.continuousOn.pow 2)
  obtain ⟨m, hm, hmK⟩ : ∃ m > 0, ∀ x ∈ F \ T, m < ‖U x‖ ^ 2 + b x ^ 2 := by
    rcases (F \ T).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne (hsq.mono fun x hx => hFW hx.1)
    have hpos : 0 < ‖U x₀‖ ^ 2 + b x₀ ^ 2 := by
      refine (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne fun h => ?_
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h.symm
      have hx₀Z : x₀ ∈ Z := (hZ x₀).2 ⟨hx₀.1, by simpa using h2, by simpa using h1⟩
      exact hx₀.2 (mem_biUnion hx₀Z (Metric.mem_ball_self (half_pos (hr x₀ hx₀Z))))
    exact ⟨_, half_pos hpos, fun x hx => (half_lt_self hpos).trans_le (hmin hx)⟩
  have hdisc : ∀ z ∈ Z, ∃ ρ > 0, Metric.ball (0 : ℝ × ℝ) ρ ⊆ (d z).sectionMap U b '' G z :=
    fun z hz => Metric.mem_nhds_iff.1 (hGim z hz)
  choose! ρ hρ hρG using hdisc
  obtain ⟨δ, hδ, hδm, hδρ⟩ : ∃ δ > 0, δ ≤ m ∧ ∀ z ∈ Z, δ < ρ z ^ 2 := by
    have hlim : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ m ∧ ∀ z ∈ Z, δ < ρ z ^ 2 := by
      refine (((eventually_le_nhds hm).filter_mono nhdsWithin_le_nhds)).and ?_
      exact (Finset.eventually_all Z).2 fun z hz =>
        (eventually_lt_nhds (pow_pos (hρ z hz) 2)).filter_mono nhdsWithin_le_nhds
    obtain ⟨δ, h, hδ⟩ := (hlim.and self_mem_nhdsWithin).exists
    exact ⟨δ, hδ, h⟩
  have hδG : ∀ z ∈ Z, ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 ≤ δ → w ∈ (d z).sectionMap U b '' G z := by
    intro z hz w hw
    have h1 := hρ z hz
    have h2 := hδρ z hz
    refine hρG z hz (mem_ball_zero_iff.2 ?_)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_lt (abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg w.2]) h1.le)
      (abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg w.1]) h1.le)
  have hnear : ∀ x ∈ F, ‖U x‖ ^ 2 + b x ^ 2 ≤ δ → ∃ z ∈ Z, x ∈ Metric.ball z (r z / 2) := by
    intro x hx hle
    by_contra hne
    have := hmK x ⟨hx, fun hxT => by
      obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 hxT
      exact hne ⟨z, hz, hxz⟩⟩
    linarith
  -- bumps at the zeros
  have hbump : ∀ z ∈ Z, ∃ η : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ η ∧
      HasCompactSupport η ∧ tsupport η ⊆ V z ∧ ∀ x ∈ Metric.ball z (r z / 2), η x = 1 := by
    intro z hz
    let B : ContDiffBump z := ⟨r z / 2, r z, half_pos (hr z hz), half_lt_self (hr z hz)⟩
    exact ⟨B, B.contDiff, B.hasCompactSupport, B.tsupport_eq ▸ hrV z hz, fun x hx =>
      B.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)⟩
  choose! η hηs hηc hηV hη1 using hbump
  have hVO : ∀ z ∈ Z, ∀ z' ∈ Z, ∀ x, x ∈ O z → x ∈ V z' → z = z' := fun z hz z' hz' x h1 h2 =>
    by_contra fun hne => disjoint_left.1 (hOdisj hz hz' hne) h1 (hVs z' hz' h2).2
  have hsum1 : ∀ z ∈ Z, ∀ x ∈ Metric.ball z (r z / 2), ∑ z' ∈ Z, η z' x = 1 := by
    intro z hz x hx
    rw [Finset.sum_eq_single_of_mem z hz fun z' hz' hne => ?_, hη1 z hz x hx]
    refine image_eq_zero_of_notMem_tsupport fun hx' => hne ?_
    have hxV : x ∈ V z :=
      hrV z hz (Metric.closedBall_subset_closedBall (half_le_self (hr z hz).le)
        (Metric.ball_subset_closedBall hx))
    exact (hVO z' hz' z hz x (hVs z' hz' (hηV z' hz' hx')).2 hxV)
  obtain ⟨s, c, φ, hφ, hsumφ⟩ := exists_edgePartition hFc hCc hint hedge hW hFW
  obtain ⟨χ, h, hχs, hh, hχh, hχ0, hχ1, hχd⟩ := exists_radialCutoff hδ
  set ψ : s ⊕ Z → EuclideanSpace ℝ (Fin 3) → ℝ := Sum.elim
    (fun i x => φ i x * (1 - ∑ z ∈ Z, η z x)) (fun z => η z.1) with hψ
  set e : s ⊕ Z → EdgeParam F L.carrier := Sum.elim c (fun z => d z.1) with he
  have hψs : ∀ i, ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧
      tsupport (ψ i) ⊆ (e i).chart.source ∩ W := by
    rintro (i | ⟨z, hz⟩)
    · exact ⟨(hφ i).1.mul (contDiff_const.sub (ContDiff.sum fun z hz => hηs z hz)),
        (hφ i).2.1.mul_right, (tsupport_mul_subset_left (f := φ i)
          (g := fun x => 1 - ∑ z ∈ Z, η z x)).trans (hφ i).2.2⟩
    · exact ⟨hηs z hz, hηc z hz, fun x hx => (hVs z hz (hηV z hz hx)).1⟩
  have hψ1 : ∀ x ∈ F, ∑ i, ψ i x = 1 := by
    intro x hx
    rw [Fintype.sum_sum_type]
    simp only [hψ, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_mul, hsumφ x hx, Finset.sum_coe_sort Z fun z => η z x]
    ring
  have hΩ := contDiffOn_sectionForm hh hW hU hb
  have hstokes := sum_setIntegral_mul_curl_eq hW hFW hΩ hψs hψ1
  have hLF : ∀ j t, L j t ∈ F := fun j t => hF.apply_mem j t
  rw [sum_setIntegral_axis_eq hLF hFW hΩ hψs hψ1 (fun j => (hνs j).continuous) hν hsign,
    Fintype.sum_sum_type] at hstokes
  have hold : ∀ i : s, ∫ q in (e (Sum.inl i)).upper, ψ (Sum.inl i) ((e (Sum.inl i)).param q) *
      (e (Sum.inl i)).curl (sectionForm h U b) q = 0 := by
    intro i
    refine setIntegral_eq_zero_of_forall_eq_zero fun q hq => ?_
    simp only [hψ, he, Sum.elim_inl] at hq ⊢
    have hqF := (c i).param_mem hq.1 (le_of_lt hq.2)
    rw [(c i).curl_sectionForm hh hχh hW hU hb hUn hq (hFW hqF),
      (c i).sectionMap_sq hUn hq.1 (le_of_lt hq.2)]
    by_cases hu : ‖U ((c i).param q)‖ ^ 2 + b ((c i).param q) ^ 2 ≤ δ
    · obtain ⟨z, hz, hxz⟩ := hnear _ hqF hu
      rw [hsum1 z hz _ hxz, sub_self, mul_zero, zero_mul]
    · rw [hχd _ (not_le.1 hu), mul_zero, zero_mul, mul_zero]
  have hnew : ∀ z : Z, ∫ q in (e (Sum.inr z)).upper, ψ (Sum.inr z) ((e (Sum.inr z)).param q) *
      (e (Sum.inr z)).curl (sectionForm h U b) q = 2 * Real.pi * (k z.1 : ℝ) := by
    rintro ⟨z, hz⟩
    simp only [hψ, he, Sum.elim_inr]
    refine setIntegral_mul_curl_eq_two_pi_mul (σ := (k z : ℝ)) ?_ (d z) hδ hχs hh hχh hχ0 hχ1 hχd
      hW hU hb hUn hFW (hGo z hz) (hGu z hz) (hinj z hz) (fun q hq => (hGj z hz q hq).1)
      (hδG z hz) (fun q hq hqG => image_eq_zero_of_notMem_tsupport fun hx =>
        hqG (hVG z hz q hq (hηV z hz hx))) fun q hq hu => ?_
    · rcases hdk z hz with ⟨_, hkz⟩ | ⟨_, hkz⟩ <;> simp [hkz]
    · have hqu := hGu z hz hq
      rw [(d z).sectionMap_sq hUn hqu.1 (le_of_lt hqu.2)] at hu
      obtain ⟨z', hz', hxz⟩ := hnear _ ((d z).param_mem hqu.1 (le_of_lt hqu.2)) hu
      obtain rfl := hVO z hz z' hz' _ (hGj z hz q hq).2 (hrV z' hz'
        (Metric.closedBall_subset_closedBall (half_le_self (hr z' hz').le)
          (Metric.ball_subset_closedBall hxz)))
      exact hη1 z hz _ hxz
  rw [Finset.sum_eq_zero fun i _ => hold i, zero_add, Finset.sum_congr rfl fun z _ => hnew z,
    Finset.sum_coe_sort Z fun z => 2 * Real.pi * (k z : ℝ), ← Finset.mul_sum] at hstokes
  rw [hstokes]
  refine Finset.sum_congr rfl fun j _ => intervalIntegral.integral_congr fun t _ => ?_
  set x := L j t with hx
  have hxF : x ∈ F := hLF j t
  have hxL : x ∈ L.carrier := mem_iUnion.2 ⟨j, t, rfl⟩
  have hxT : x ∉ T := fun hxT => by
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 hxT
    exact disjoint_left.1 (hVL z hz) (hrV z hz (Metric.closedBall_subset_closedBall
      (half_le_self (hr z hz).le) (Metric.ball_subset_closedBall hxz))) hxL
  have hbig : δ ≤ ‖U x‖ ^ 2 + b x ^ 2 := hδm.trans (hmK x ⟨hxF, hxT⟩).le
  obtain ⟨a, hxd⟩ := exists_edgeParam hCc hint hedge hxF
  obtain ⟨hqd, hq0, hqp⟩ := a.coord_mem_dom hxd hxF
  have hnorm := a.eq_smul_normal hqd (a := ν j t) fun ξ => (hν j t).2 _ (by
    have h1 := (a.mem_tangentConeAt_iff hqd hq0).2 (mem_range_self ξ)
    rwa [hqp] at h1)
  have hUx := a.eq_sectionMap_fst_smul (b := b) hUn hqd hq0
  rw [hqp] at hUx
  have hpar : U x = ⟪U x, ν j t⟫_ℝ • ν j t := by
    have h1 : ⟪a.normal (a.coord x), ν j t⟫_ℝ ^ 2 = 1 := by
      have h2 := (hν j t).1
      rw [hnorm, norm_smul, a.norm_normal hqd, mul_one, Real.norm_eq_abs,
        real_inner_comm] at h2
      rw [← sq_abs, h2, one_pow]
    have h3 : ⟪U x, ν j t⟫_ℝ =
        (a.sectionMap U b (a.coord x)).1 * ⟪a.normal (a.coord x), ν j t⟫_ℝ := by
      rw [hUx, inner_smul_left, conj_trivial]
    rw [h3, hnorm, smul_smul, ← hnorm, real_inner_comm (a.normal (a.coord x)) (ν j t), mul_assoc,
      ← sq, h1, mul_one]
    exact hUx
  have hνν : ⟪ν j t, deriv (ν j) t⟫_ℝ = 0 := by
    have h1 : HasDerivAt (fun s => ⟪ν j s, ν j s⟫_ℝ)
        (⟪ν j t, deriv (ν j) t⟫_ℝ + ⟪deriv (ν j) t, ν j t⟫_ℝ) t :=
      ((hνs j).differentiable (by simp) t).hasDerivAt.inner ℝ
        ((hνs j).differentiable (by simp) t).hasDerivAt
    rw [show (fun s => ⟪ν j s, ν j s⟫_ℝ) = fun _ => (1 : ℝ) from funext fun s => by
      rw [real_inner_self_eq_norm_sq, (hν j s).1, one_pow], real_inner_comm (ν j t)] at h1
    linarith [h1.unique (hasDerivAt_const t (1 : ℝ))]
  have hUd : HasDerivAt (fun s => U (L j s)) (fderiv ℝ U x (deriv (L j) t)) t :=
    ((hU.contDiffAt (hW.mem_nhds (hFW hxF))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((L.contDiff j).differentiable (by simp) t).hasDerivAt
  have hbd : HasDerivAt (fun s => b (L j s)) (fderiv ℝ b x (deriv (L j) t)) t :=
    ((hb.contDiffAt (hW.mem_nhds (hFW hxF))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((L.contDiff j).differentiable (by simp) t).hasDerivAt
  have had := hUd.inner ℝ ((hνs j).differentiable (by simp) t).hasDerivAt
  have hn2 : ‖U x‖ ^ 2 = ⟪U x, ν j t⟫_ℝ ^ 2 := by
    conv_lhs => rw [hpar, norm_smul, (hν j t).1, mul_one, Real.norm_eq_abs, sq_abs]
  have hpos : 0 < ‖U x‖ ^ 2 + b x ^ 2 := hδ.trans_le hbig
  have hone : h (‖U x‖ ^ 2 + b x ^ 2) = 1 / (‖U x‖ ^ 2 + b x ^ 2) := by
    rw [eq_div_iff hpos.ne', mul_comm, hχh, hχ1 _ hbig]
  show Link.AngularForm.angVel _ _ t = _
  rw [Link.AngularForm.angVel, had.deriv, hbd.deriv, sectionForm_apply, hone, ← hn2]
  have h0 : ⟪U x, deriv (ν j) t⟫_ℝ = 0 := by
    rw [hpar, inner_smul_left, hνν, mul_zero]
  rw [← hx, h0]
  ring

end Knot
