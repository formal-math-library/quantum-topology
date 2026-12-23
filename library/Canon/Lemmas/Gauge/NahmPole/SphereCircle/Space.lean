/-
The metric and the orientation of the product of a sphere, a circle and an interval.
-/
import Canon.Lemmas.FurtherTheory.Gauge.ProductChartCollar
import Canon.Lemmas.Gauge.NahmPole.SphereCircle.Charts
import Canon.Lemmas.Manifold.InducedMetric
import Canon.Lemmas.Manifold.Orientation.OfForm

/-!
# The metric and the orientation of `S² × S¹ × [0, 1]`

The metric is `K⁻¹ (dn² + dθ²) + dt²`, with the round metric `dn²` of the unit sphere and the angle
`θ` of the circle. In the standard charts it is `K⁻¹ |dx|²/|x|² + dy²`. The standard charts at both
ends are oriented.

## Main definitions

* `KapustinWitten.SphereCircle.metric K`: the metric.
* `KapustinWitten.SphereCircle.orientation`: the orientation.

## Main results

* `KapustinWitten.SphereCircle.IsStandardChart.gram_eq`: the metric in the charts.
* `KapustinWitten.SphereCircle.IsStandardChart.isOrientedChart`: the charts are oriented.
-/

open Set Bundle Manifold
open Module (Basis finrank)
open FurtherTheory
open FurtherTheory.IntervalProduct (tangential height dHeight E3 E4)
open scoped Manifold ContDiff RealInnerProductSpace ComplexConjugate

noncomputable section

namespace KapustinWitten

section

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {z : Coord}

/-- The differential of the parametrisation of a chart; its values on the unit vectors are the
coordinate vectors. -/
abbrev dParam (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (z : Coord) : Coord →L[ℝ] E4 :=
  mfderivWithin 𝓘(ℝ, Coord) (𝓡∂ 4) (param φ) (domain φ) z

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- The chain rule for a function in the coordinates of a chart. -/
theorem mfderiv_dParam {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : W → V}
    {F : Coord → V} {F' : Coord →L[ℝ] V} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hz : z ∈ domain φ) (hf : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, V) f (param φ z))
    (hF : HasFDerivAt F F' z) (h : ∀ w ∈ domain φ, f (param φ w) = F w) (u : Coord) :
    (mfderiv (𝓡∂ 4) 𝓘(ℝ, V) f (param φ z) : E4 →L[ℝ] V) (dParam φ z u) = F' u := by
  have h1 := mfderiv_comp_mfderivWithin z hf
    ((contMDiffOn_param hφ z hz).mdifferentiableWithinAt (by simp))
    (uniqueDiffOn_domain φ z hz).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at h1
  have h2 : fderivWithin ℝ (f ∘ param φ) (domain φ) z = F' :=
    (fderivWithin_congr h (h z hz)).trans
      (hF.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_domain φ z hz))
  exact (congrArg (fun L : Coord →L[ℝ] V => L u) (h2.symm.trans h1)).symm

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- The coordinate vectors are a basis. -/
theorem bijective_dParam (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hz : z ∈ domain φ) :
    Function.Bijective (dParam φ z) :=
  have h := FurtherTheory.NahmPole.injective_mfderivWithin_param hφ hz
  ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (dParam φ z : Coord →ₗ[ℝ] E4)) (by simp)).1 h⟩

end

namespace SphereCircle

variable {s : ℝ} {φ : OpenPartialHomeomorph Space (EuclideanHalfSpace 4)} {z : Coord}

/-- The phase is a unit. -/
theorem conj_phase_mul_phase (q : Space) : conj (phase q) * phase q = 1 := by
  rw [Complex.conj_mul', phase, basePhase, Complex.norm_exp_ofReal_mul_I]
  simp

/-! ### The differentials -/

/-- The differential of the projection to the sphere on the model spaces. -/
abbrev dPoint (q : Space) : E4 →L[ℝ] E3 := mfderiv (𝓡∂ 4) 𝓘(ℝ, E3) point q

/-- The differential of the projection to the circle on the model spaces. -/
abbrev dPhase (q : Space) : E4 →L[ℝ] ℂ := mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ) phase q

namespace IsStandardChart

variable (hφ : IsStandardChart s φ) (hz : z ∈ domain φ) (u : Coord)
include hφ hz

/-- The derivative of the norm of the tangential coordinates. -/
theorem hasFDerivAt_norm : HasFDerivAt (fun w : Coord => ‖tangential w‖)
    ((‖tangential z‖⁻¹ • innerSL ℝ (tangential z)).comp tangential) z := by
  have h0 := norm_ne_zero_iff.2 (hφ.ne_zero z hz)
  have h := (hasStrictFDerivAt_norm_sq (tangential z)).hasFDerivAt.sqrt (pow_ne_zero 2 h0)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  refine (h.comp z tangential.hasFDerivAt).congr_fderiv ?_
  congr 1
  ext v
  simp
  field_simp

/-- The differential of the projection to the sphere. -/
theorem dPoint_dParam : dPoint (param φ z) (dParam φ z u) = ‖tangential z‖⁻¹ •
    (tangential u - ⟪‖tangential z‖⁻¹ • tangential z, tangential u⟫ •
      ‖tangential z‖⁻¹ • tangential z) := by
  have h0 := norm_ne_zero_iff.2 (hφ.ne_zero z hz)
  refine (mfderiv_dParam hφ.mem hz (contMDiff_point.mdifferentiableAt (by simp))
    (((hasDerivAt_inv h0).comp_hasFDerivAt z (hφ.hasFDerivAt_norm hz)).smul
      tangential.hasFDerivAt) hφ.point_param u).trans ?_
  refine Eq.trans (α := E3) ?_ rfl
  simp only [smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul,
    Function.comp_apply]
  module

/-- The differential of the projection to the circle. -/
theorem dPhase_dParam : dPhase (param φ z) (dParam φ z u) =
    (s * ‖tangential z‖⁻¹ * ⟪‖tangential z‖⁻¹ • tangential z, tangential u⟫ : ℝ) * Complex.I *
      phase (param φ z) := by
  have h0 := norm_ne_zero_iff.2 (hφ.ne_zero z hz)
  refine (mfderiv_dParam hφ.mem hz (contMDiff_phase.mdifferentiableAt (by simp))
    (((((Complex.ofRealCLM.hasFDerivAt.comp z ((hφ.hasFDerivAt_norm hz).log h0)).const_mul
      (s : ℂ)).mul_const Complex.I)).cexp) hφ.phase_param u).trans ?_
  rw [hφ.phase_param z hz]
  refine Eq.trans (α := ℂ) ?_ rfl
  simp [real_inner_smul_left]
  ring

/-- The differential of the parameter of the interval. -/
theorem dHeight_dParam : dHeight (param φ z) (dParam φ z u) = s * u 3 := by
  let L : Coord →L[ℝ] ℝ := ContinuousLinearMap.proj 3
  have h : HasFDerivAt (fun w : Coord => if s = 1 then w 3 else 1 - w 3) (s • L) z := by
    rcases hφ.sign with rfl | rfl
    · simp only [if_true, one_smul]
      exact L.hasFDerivAt
    · simp only [if_neg (show (-1 : ℝ) ≠ 1 by norm_num)]
      exact (L.hasFDerivAt.const_sub 1).congr_fderiv (neg_one_smul ℝ L).symm
  exact mfderiv_dParam hφ.mem hz (IntervalProduct.contMDiff_height.mdifferentiableAt (by simp)) h
    hφ.height_param u

end IsStandardChart

/-- The differentials vanish together only at `0`. -/
theorem eq_zero_of_differentials {q : Space} {v : E4} (h1 : dPoint q v = 0) (h2 : dPhase q v = 0)
    (h3 : dHeight q v = 0) : v = 0 := by
  obtain ⟨s, φ, hq, hφ⟩ := exists_isStandardChart q
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ domain φ, param φ z = q := ⟨_, coords_mem_domain hq, param_coords hq⟩
  obtain ⟨u, rfl⟩ := (bijective_dParam hφ.mem hz).2 v
  have h0 := norm_ne_zero_iff.2 (hφ.ne_zero z hz)
  have hs : s ≠ 0 := by rcases hφ.sign with rfl | rfl <;> norm_num
  rw [hφ.dPoint_dParam hz] at h1
  rw [hφ.dPhase_dParam hz, hφ.phase_param z hz] at h2
  rw [hφ.dHeight_dParam hz] at h3
  have h4 : ⟪‖tangential z‖⁻¹ • tangential z, tangential u⟫ = 0 := by
    simpa [hs, h0, Complex.exp_ne_zero] using h2
  have h5 : tangential u = 0 := by simpa [h4, h0] using h1
  have h6 : u 3 = 0 := by simpa [hs] using h3
  have h7 : u = 0 := funext fun μ => Fin.lastCases h6 (fun a => congrArg (fun x : E3 => x a) h5) μ
  rw [h7, map_zero]

/-! ### The metric -/

/-- There is such a metric. -/
theorem exists_metric {K : ℝ} (hK : 0 < K) :
    ∃ g : ContMDiffRiemannianMetric (𝓡∂ 4) ∞ E4 (fun x : Space => TangentSpace (𝓡∂ 4) x),
      ∀ (q : Space) (v w : E4), g.inner q v w = K⁻¹ * (⟪dPoint q v, dPoint q w⟫ +
        (conj (dPhase q v) * dPhase q w).re) + dHeight q v * dHeight q w := by
  let ι : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ
  let ι' : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerSL ℝ
  let β : E3 × ℂ × ℝ →L[ℝ] E3 × ℂ × ℝ →L[ℝ] ℝ :=
    K⁻¹ • (ι.bilinearComp (.fst ℝ E3 (ℂ × ℝ)) (.fst ℝ E3 (ℂ × ℝ)) +
      ι'.bilinearComp ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp (.snd ℝ E3 (ℂ × ℝ)))
        ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp (.snd ℝ E3 (ℂ × ℝ)))) +
      (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
        ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (.snd ℝ E3 (ℂ × ℝ)))
        ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (.snd ℝ E3 (ℂ × ℝ)))
  have hβ (v w : E3 × ℂ × ℝ) : β v w = K⁻¹ * (⟪v.1, w.1⟫ + ⟪v.2.1, w.2.1⟫) + v.2.2 * w.2.2 := rfl
  let f (q : Space) : E3 × ℂ × ℝ := (point q, phase q, height q)
  have hf : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E3 × ℂ × ℝ) ∞ f :=
    contMDiff_point.prodMk_space (contMDiff_phase.prodMk_space IntervalProduct.contMDiff_height)
  let D (q : Space) : E4 →L[ℝ] E3 × ℂ × ℝ := mfderiv (𝓡∂ 4) 𝓘(ℝ, E3 × ℂ × ℝ) f q
  have hD (q : Space) (v : E4) : D q v = (dPoint q v, dPhase q v, dHeight q v) := by
    have h := (hf.mdifferentiableAt (x := q) (by simp)).hasMFDerivAt
    have h1 := ((ContinuousLinearMap.fst ℝ E3 (ℂ × ℝ)).hasMFDerivAt.comp q h).mfderiv
    have h2 := (((ContinuousLinearMap.fst ℝ ℂ ℝ).comp
      (.snd ℝ E3 (ℂ × ℝ))).hasMFDerivAt.comp q h).mfderiv
    have h3 := (((ContinuousLinearMap.snd ℝ ℂ ℝ).comp
      (.snd ℝ E3 (ℂ × ℝ))).hasMFDerivAt.comp q h).mfderiv
    exact Prod.ext (congrArg (fun L : E4 →L[ℝ] E3 => L v) h1).symm
      (Prod.ext (congrArg (fun L : E4 →L[ℝ] ℂ => L v) h2).symm
        (congrArg (fun L : E4 →L[ℝ] ℝ => L v) h3).symm)
  have hinj (q : Space) : Function.Injective (D q) := (injective_iff_map_eq_zero (D q)).2
    fun v hv => by
      rw [hD] at hv
      exact eq_zero_of_differentials (congrArg Prod.fst hv) (congrArg (fun x => x.2.1) hv)
        (congrArg (fun x => x.2.2) hv)
  have hpos (v : E3 × ℂ × ℝ) (hv : v ≠ 0) : 0 < β v v := by
    rw [hβ, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have h1 : 0 ≤ K⁻¹ * (‖v.1‖ ^ 2 + ‖v.2.1‖ ^ 2) := by positivity
    refine lt_of_le_of_ne (add_nonneg h1 (mul_self_nonneg _)) fun h => hv ?_
    have h2 := (add_eq_zero_iff_of_nonneg h1 (mul_self_nonneg v.2.2)).1 h.symm
    have h3 := (add_eq_zero_iff_of_nonneg (sq_nonneg ‖v.1‖) (sq_nonneg ‖v.2.1‖)).1
      ((mul_eq_zero.1 h2.1).resolve_left (inv_pos.2 hK).ne')
    exact Prod.ext (by simpa using h3.1) (Prod.ext (by simpa using h3.2) (by simpa using h2.2))
  obtain ⟨g, hg⟩ := exists_inducedMetric (β := β) (fun v w => by
    rw [hβ, hβ, real_inner_comm v.1, real_inner_comm v.2.1, mul_comm v.2.2]) hpos hf hinj
  refine ⟨g, fun q v w => (hg q v w).trans ?_⟩
  refine (congrArg₂ (fun a b => β a b) (hD q v) (hD q w)).trans ?_
  rw [hβ, Complex.inner, mul_comm (dPhase q w)]

/-- The metric `K⁻¹ (dn² + dθ²) + dt²`, for `K > 0`. -/
def metric (K : ℝ) (hK : 0 < K) :
    ContMDiffRiemannianMetric (𝓡∂ 4) ∞ E4 (fun x : Space => TangentSpace (𝓡∂ 4) x) :=
  (exists_metric hK).choose

/-- The values of the metric. -/
theorem metric_inner {K : ℝ} (hK : 0 < K) (q : Space) (v w : E4) :
    (metric K hK).inner q v w = K⁻¹ * (⟪dPoint q v, dPoint q w⟫ +
      (conj (dPhase q v) * dPhase q w).re) + dHeight q v * dHeight q w :=
  (exists_metric hK).choose_spec q v w

/-- The Gram matrix in the charts: `K⁻¹ |dx|² / |x|² + dy²`. -/
theorem IsStandardChart.gram_eq (hφ : IsStandardChart s φ) {K : ℝ} (hK : 0 < K)
    (hz : z ∈ domain φ) (μ ν : Fin 4) :
    gram (metric K hK) φ z μ ν = K⁻¹ * (‖tangential z‖ ^ 2)⁻¹ *
        ⟪tangential (Pi.single μ 1), tangential (Pi.single ν 1)⟫ +
      (Pi.single μ 1 : Coord) 3 * (Pi.single ν 1 : Coord) 3 := by
  have h0 := norm_ne_zero_iff.2 (hφ.ne_zero z hz)
  have hs : s * s = 1 := by rcases hφ.sign with rfl | rfl <;> norm_num
  refine (metric_inner hK (param φ z) (dParam φ z (Pi.single μ 1))
    (dParam φ z (Pi.single ν 1))).trans ?_
  rw [hφ.dPoint_dParam hz, hφ.dPoint_dParam hz, hφ.dPhase_dParam hz, hφ.dPhase_dParam hz,
    hφ.dHeight_dParam hz, hφ.dHeight_dParam hz]
  have hn : ⟪‖tangential z‖⁻¹ • tangential z, ‖tangential z‖⁻¹ • tangential z⟫ = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  generalize ‖tangential z‖⁻¹ • tangential z = n at hn ⊢
  have h2 (a b : ℝ) : (conj (a * Complex.I * phase (param φ z)) *
      (b * Complex.I * phase (param φ z))).re = a * b := by
    rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [show (a * -Complex.I * conj (phase (param φ z)) * (b * Complex.I * phase (param φ z))) =
      -(a * b) * (Complex.I * Complex.I) * (conj (phase (param φ z)) * phase (param φ z)) by ring,
      conj_phase_mul_phase, Complex.I_mul_I]
    simp
  rw [h2]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, hn]
  rw [real_inner_comm n (tangential (Pi.single μ 1))]
  linear_combination (K⁻¹ * ‖tangential z‖⁻¹ ^ 2 * ⟪n, tangential (Pi.single μ 1)⟫ *
    ⟪n, tangential (Pi.single ν 1)⟫ + (Pi.single μ 1 : Coord) 3 * (Pi.single ν 1 : Coord) 3) * hs

/-! ### The orientation -/

/-- The differential of the map to `ℝ³ × ℝ` that is given near a point by the identity of `ℝ³` and
the parameter of the interval, up to a positive factor on `ℝ³`. -/
def coframe (q : Space) : E4 →L[ℝ] E3 × ℝ :=
  (dPoint q + (Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (conj (phase q))).comp
    (dPhase q))).smulRight (point q)).prod (dHeight q)

/-- Its values in the coordinates. -/
theorem IsStandardChart.coframe_dParam (hφ : IsStandardChart s φ) (hz : z ∈ domain φ) (u : Coord) :
    coframe (param φ z) (dParam φ z u) =
      (‖tangential z‖⁻¹ • (tangential u +
        ((s - 1) * ⟪‖tangential z‖⁻¹ • tangential z, tangential u⟫) •
          ‖tangential z‖⁻¹ • tangential z), s * u 3) := by
  refine Prod.ext ?_ (hφ.dHeight_dParam hz u)
  change dPoint (param φ z) (dParam φ z u) +
    (conj (phase (param φ z)) * dPhase (param φ z) (dParam φ z u)).im • point (param φ z) = _
  rw [hφ.dPoint_dParam hz, hφ.dPhase_dParam hz, hφ.point_param z hz, mul_left_comm,
    conj_phase_mul_phase, mul_one, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  module

/-- The standard basis of `ℝ³ × ℝ`. -/
def stdBasis : Basis (Fin 3 ⊕ Fin 1) ℝ (E3 × ℝ) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.prod (Basis.singleton (Fin 1) ℝ)

/-- The numbering of its vectors. -/
def index : Fin 3 ⊕ Fin 1 ≃ Fin (finrank ℝ E4) :=
  finSumFinEquiv.trans (finCongr finrank_euclideanSpace_fin).symm

/-- The volume form of `ℝ³ × ℝ`. -/
def volumeForm : (E3 × ℝ) [⋀^Fin (finrank ℝ E4)]→ₗ[ℝ] ℝ := (stdBasis.reindex index).det

/-- The form that gives the orientation. -/
def form (q : Space) : E4 [⋀^Fin (finrank ℝ E4)]→ₗ[ℝ] ℝ :=
  volumeForm.compLinearMap (coframe q : E4 →ₗ[ℝ] E3 × ℝ)

/-- It is positive on the coordinate frame. -/
theorem IsStandardChart.form_frame_pos (hφ : IsStandardChart s φ) (hz : z ∈ domain φ) :
    0 < form (param φ z)
      fun μ => dParam φ z (Pi.single (finCongr finrank_euclideanSpace_fin μ) 1) := by
  have h0 := norm_pos_iff.2 (hφ.ne_zero z hz)
  set n := ‖tangential z‖⁻¹ • tangential z with hn
  have hn1 : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
    have h : ‖n‖ ^ 2 = 1 := by
      rw [hn, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne', one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h
    linear_combination h
  have ht (a : Fin 3) : tangential (Pi.single a.castSucc 1) = EuclideanSpace.single a 1 := by
    ext b
    rw [IntervalProduct.tangential_apply]
    simp [Pi.single_apply]
  have ht3 : tangential (Pi.single 3 1) = 0 := by
    ext b
    rw [IntervalProduct.tangential_apply, Pi.single_eq_of_ne
      (show b.castSucc ≠ (3 : Fin 4) from (Fin.castSucc_lt_last b).ne)]
    rfl
  have hM : stdBasis.toMatrix ((fun μ => coframe (param φ z) (dParam φ z
        (Pi.single (finCongr finrank_euclideanSpace_fin μ) 1))) ∘ index) =
      Matrix.fromBlocks (‖tangential z‖⁻¹ • (1 + (s - 1) • Matrix.of fun b a => n a * n b)) 0 0
        (s • 1) := by
    have hi (a : Fin 3) :
        finCongr finrank_euclideanSpace_fin (index (Sum.inl a)) = a.castSucc := rfl
    have hi' (a : Fin 1) : finCongr finrank_euclideanSpace_fin (index (Sum.inr a)) = 3 := by
      rw [Subsingleton.elim a 0]
      rfl
    have hb (x : E3 × ℝ) (b : Fin 3) : stdBasis.repr x (Sum.inl b) = x.1 b := by
      simp [stdBasis]
    have hb' (x : E3 × ℝ) (b : Fin 1) : stdBasis.repr x (Sum.inr b) = x.2 := by
      simp [stdBasis]
    ext i j
    rcases i with b | b <;> rcases j with a | a
    · rw [Basis.toMatrix_apply, hb, Function.comp_apply, hi, hφ.coframe_dParam hz, ht, ← hn]
      simp only [PiLp.smul_apply, PiLp.add_apply, EuclideanSpace.inner_single_right,
        PiLp.single_apply, smul_eq_mul, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply,
        Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
      simp [mul_assoc]
    · rw [Basis.toMatrix_apply, hb, Function.comp_apply, hi', hφ.coframe_dParam hz, ht3]
      simp
    · rw [Basis.toMatrix_apply, hb', Function.comp_apply, hi, hφ.coframe_dParam hz,
        Pi.single_eq_of_ne (show (3 : Fin 4) ≠ a.castSucc from (Fin.castSucc_lt_last a).ne')]
      simp
    · rw [Basis.toMatrix_apply, hb', Function.comp_apply, hi', hφ.coframe_dParam hz,
        Subsingleton.elim b a]
      simp
  have hs : s ≠ 0 := by rcases hφ.sign with rfl | rfl <;> norm_num
  rw [form, AlternatingMap.compLinearMap_apply, volumeForm, Basis.det_reindex, Basis.det_apply]
  refine lt_of_lt_of_eq (b := (‖tangential z‖ ^ 3)⁻¹ * (s * s))
    (mul_pos (by positivity) (mul_self_pos.2 hs)) ((congrArg Matrix.det hM).trans ?_).symm
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_fin_three]
  simp
  linear_combination ((‖tangential z‖ ^ 3)⁻¹ * s * (s - 1)) * hn1

/-- The form does not vanish. -/
theorem form_ne_zero (q : Space) : form q ≠ 0 := by
  obtain ⟨s, φ, hq, hφ⟩ := exists_isStandardChart q
  have h := hφ.form_frame_pos (coords_mem_domain hq)
  rw [param_coords hq] at h
  intro h0
  rw [h0] at h
  exact lt_irrefl 0 h

/-- The orientation. -/
def orientation : Manifold.Orientation (𝓡∂ 4) Space where
  toFun q := rayOfNeZero ℝ (form q) (form_ne_zero q)
  locally_const := eventually_map_tangentCoordChange_rayOfNeZero form form_ne_zero fun q v => by
    refine (stdBasis.reindex index).continuous_det.continuousAt.comp (continuousAt_pi.2 fun i => ?_)
    have h1 := (continuousAt_mvfderiv_comp_tangentCoordChange
      ((contMDiff_point q).of_le (by simp))).clm_apply (continuousAt_const (y := v i))
    have h2 := (continuousAt_mvfderiv_comp_tangentCoordChange
      ((contMDiff_phase q).of_le (by simp))).clm_apply (continuousAt_const (y := v i))
    have h3 := (continuousAt_mvfderiv_comp_tangentCoordChange
      ((IntervalProduct.contMDiff_height q).of_le (by simp))).clm_apply
        (continuousAt_const (y := v i))
    exact (h1.add ((Complex.continuous_im.continuousAt.comp
      ((Complex.continuous_conj.continuousAt.comp contMDiff_phase.continuous.continuousAt).mul
        h2)).smul contMDiff_point.continuous.continuousAt)).prodMk h3

/-- The charts are oriented. -/
theorem IsStandardChart.isOrientedChart (hφ : IsStandardChart s φ) :
    IsOrientedChart orientation φ := by
  refine ⟨hφ.mem, fun z hz => ?_⟩
  let b : Basis (Fin (finrank ℝ E4)) ℝ E4 := ((Pi.basisFun ℝ (Fin 4)).map
    (LinearEquiv.ofBijective (dParam φ z : Coord →ₗ[ℝ] E4) (bijective_dParam hφ.mem hz))).reindex
      (finCongr finrank_euclideanSpace_fin).symm
  have hb (μ) : b μ = dParam φ z (Pi.single (finCongr finrank_euclideanSpace_fin μ) 1) := by
    simp [b]
  refine ⟨b, hb, (Basis.orientation_eq_rayOfNeZero_iff _ _ _).2 ?_⟩
  exact (hφ.form_frame_pos hz).trans_eq (congrArg (form (param φ z)) (funext hb).symm)

end SphereCircle

end KapustinWitten

end
