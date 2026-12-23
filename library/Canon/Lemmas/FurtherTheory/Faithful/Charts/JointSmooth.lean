/-
The decomposition of equivariant one-forms is jointly smooth in the parameter and the point.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HodgeFamily
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Joint smoothness of the Hodge decomposition

A family of functions on the plane that depends smoothly on a parameter in the mean, after a smooth
change of variables, and whose derivatives `∂` form a smooth family up to holomorphic functions, is
jointly smooth.  This applies to the exact part of a smooth family of equivariant one-forms.

## Main results

* `FurtherTheory.Faithful.exists_cauchy_weights`: the Cauchy formula with a cut-off.
* `FurtherTheory.Faithful.contDiffOn_of_wirtinger`: smoothness in the mean and joint smoothness.
* `FurtherTheory.Faithful.IsFormTrivialisation.contDiffAt`: the Hodge decomposition.
-/

open Complex MeasureTheory Set Filter Topology Metric Function
open LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff ENNReal MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

section Cauchy

variable {θ u : ℂ → ℂ} {ρ : ℝ} {z : ℂ}

/-- The Wirtinger derivatives of a translated function. -/
theorem wirtinger_comp_add (u : ℂ → ℂ) (z t : ℂ) :
    wirtinger (fun t => u (z + t)) t = wirtinger u (z + t) ∧
      wirtingerBar (fun t => u (z + t)) t = wirtingerBar u (z + t) := by
  simp only [wirtinger, wirtingerBar, fderiv_comp_add_left, and_self]

/-- The Wirtinger derivatives of a function that is smooth at a point are smooth there. -/
theorem contDiffAt_wirtinger_pair (hu : ContDiffAt ℝ ∞ u z) :
    ContDiffAt ℝ ∞ (wirtinger u) z ∧ ContDiffAt ℝ ∞ (wirtingerBar u) z := by
  have hv : ∀ v, ContDiffAt ℝ ∞ (fun y => fderiv ℝ u y v) z := fun v =>
    (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact ⟨((hv 1).sub (contDiffAt_const.mul (hv I))).div_const 2,
    ((hv 1).add (contDiffAt_const.mul (hv I))).div_const 2⟩

/-- The derivative `∂` has no larger support. -/
theorem tsupport_wirtinger_subset_tsupport : tsupport (wirtinger θ) ⊆ tsupport θ :=
  closure_minimal (fun _ ht => by_contra fun h => ht (wirtinger_of_notMem_tsupport h).1)
    (isClosed_tsupport θ)

/-- A product with a smooth function of compact support is smooth everywhere. -/
theorem contDiff_mul_comp_add (hθ : ContDiff ℝ ∞ θ) (hθs : tsupport θ ⊆ closedBall 0 ρ)
    (hu : ∀ t ∈ closedBall 0 ρ, ContDiffAt ℝ ∞ u (z + t)) :
    ContDiff ℝ ∞ (fun t => θ t * u (z + t)) ∧ HasCompactSupport (fun t => θ t * u (z + t)) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun t => ?_, ?_⟩
  · by_cases ht : t ∈ tsupport θ
    · exact hθ.contDiffAt.mul ((hu t (hθs ht)).comp t (f := fun t => z + t) (by fun_prop))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds ht] with s hs
      rw [image_eq_zero_of_notMem_tsupport hs, zero_mul]
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) ρ) fun t ht => ?_
    rw [image_eq_zero_of_notMem_tsupport fun h => ht (hθs h), zero_mul]

/-- The Wirtinger derivatives of such a product. -/
theorem wirtinger_mul_comp_add (hθ : ContDiff ℝ ∞ θ) (hθs : tsupport θ ⊆ closedBall 0 ρ)
    (hu : ∀ t ∈ closedBall 0 ρ, ContDiffAt ℝ ∞ u (z + t)) (t : ℂ) :
    wirtinger (fun t => θ t * u (z + t)) t =
        wirtinger θ t * u (z + t) + θ t * wirtinger u (z + t) ∧
      wirtingerBar (fun t => θ t * u (z + t)) t =
        wirtingerBar θ t * u (z + t) + θ t * wirtingerBar u (z + t) := by
  by_cases ht : t ∈ tsupport θ
  · have h := wirtinger_mul (f := θ) (g := fun t => u (z + t)) ((hθ.differentiable (by simp)) t)
      (((hu t (hθs ht)).comp t (f := fun t => z + t) (by fun_prop)).differentiableAt (by simp))
    rwa [(wirtinger_comp_add u z t).1, (wirtinger_comp_add u z t).2] at h
  · have e : (fun t => θ t * u (z + t)) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds ht] with s hs
      rw [image_eq_zero_of_notMem_tsupport hs, zero_mul]
    rw [(wirtinger_congr e).1, (wirtinger_congr e).2, (wirtinger_of_notMem_tsupport ht).1,
      (wirtinger_of_notMem_tsupport ht).2, image_eq_zero_of_notMem_tsupport ht]
    simp [wirtinger, wirtingerBar]

/-- **The Cauchy formula with a cut-off**: weights that recover a smooth function from its values
and its derivative `∂̄` near a point. -/
theorem exists_cauchy_weights (hρ : 0 < ρ) : ∃ C κ : ℂ → ℂ, Integrable C ∧
    (∀ t ∉ closedBall 0 ρ, C t = 0) ∧ ContDiff ℝ ∞ κ ∧ tsupport κ ⊆ closedBall 0 ρ ∧
    ∀ (u : ℂ → ℂ) z, (∀ t ∈ closedBall 0 ρ, ContDiffAt ℝ ∞ u (z + t)) →
      u z = (∫ t, κ t * u (z + t)) + ∫ t, C t * wirtingerBar u (z + t) := by
  let β : ContDiffBump (0 : ℂ) := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  set θ : ℂ → ℂ := fun t => (β t : ℂ) with hθ
  have hθd : ContDiff ℝ ∞ θ := ofRealCLM.contDiff.comp β.contDiff
  have hθs : tsupport θ ⊆ closedBall 0 ρ := by
    refine closure_minimal (fun t ht => ?_) isClosed_closedBall
    have : t ∈ Function.support β := fun h => ht (by simp [hθ, h])
    rw [β.support_eq] at this
    exact ball_subset_closedBall this
  have hθ1 : θ =ᶠ[𝓝 0] fun _ => 1 := β.eventuallyEq_one.mono fun t ht => by simp [hθ, ht]
  have hb0 : ∀ᶠ t in 𝓝 0, wirtingerBar θ t = 0 := hθ1.eventuallyEq_nhds.mono fun t ht => by
    rw [(wirtinger_congr ht).2]
    simp [wirtingerBar]
  set c : ℂ := -(Real.pi : ℂ)⁻¹ with hc
  set κ : ℂ → ℂ := fun t => c * (wirtingerBar θ t / t) with hκ
  have hκd : ContDiff ℝ ∞ κ := contDiff_iff_contDiffAt.2 fun t => by
    by_cases ht : t = 0
    · subst ht
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (hb0.mono fun s hs => by simp only [hκ, hs, zero_div, mul_zero])
    · simp only [hκ, div_eq_mul_inv]
      exact contDiffAt_const.mul ((contDiff_wirtinger hθd).2.contDiffAt.mul (contDiffAt_id.inv ht))
  have hκs : tsupport κ ⊆ closedBall 0 ρ := closure_minimal (fun t ht => hθs (by_contra fun h =>
    ht (by simp only [hκ, (wirtinger_of_notMem_tsupport h).2, zero_div, mul_zero])))
    isClosed_closedBall
  have hCi : ∀ {f : ℂ → ℂ}, Continuous f → HasCompactSupport f →
      Integrable fun t => c * (f t / t) := fun hf hfc =>
    ((locallyIntegrable_inv.integrable_smul_left_of_hasCompactSupport hf hfc).congr
      (Eventually.of_forall fun t => by simp [div_eq_mul_inv])).const_mul c
  refine ⟨fun t => c * (θ t / t), κ, hCi hθd.continuous ((isCompact_closedBall (0 : ℂ)
    ρ).of_isClosed_subset (isClosed_tsupport θ) hθs), fun t ht => ?_, hκd, hκs, fun u z hu => ?_⟩
  · simp only [image_eq_zero_of_notMem_tsupport fun h => ht (hθs h), zero_div, mul_zero]
  · obtain ⟨h1, h2⟩ := contDiff_mul_comp_add hθd hθs hu
    obtain ⟨h5, h6⟩ := contDiff_mul_comp_add hκd hκs hu
    obtain ⟨h7, h8⟩ := contDiff_mul_comp_add hθd hθs fun t ht =>
      (contDiffAt_wirtinger_pair (hu t ht)).2
    have h3 := integral_wirtingerBar_div (h1.of_le (by simp)) h2
    have h4 : θ 0 = 1 := hθ1.self_of_nhds
    have e : ∀ t, κ t * u (z + t) + c * (θ t / t) * wirtingerBar u (z + t) =
        c * (wirtingerBar (fun t => θ t * u (z + t)) t / t) := fun t => by
      rw [(wirtinger_mul_comp_add hθd hθs hu t).2]
      ring
    rw [← integral_add (h5.continuous.integrable_of_hasCompactSupport h6)
      ((hCi h7.continuous h8).congr (Eventually.of_forall fun t => by ring))]
    simp only [e]
    rw [integral_const_mul, h3, add_zero, h4, one_mul, hc]
    have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp

/-- The formula with the conjugate derivative. -/
theorem exists_cauchy_weights_conj (hρ : 0 < ρ) : ∃ C κ : ℂ → ℂ, Integrable C ∧
    (∀ t ∉ closedBall 0 ρ, C t = 0) ∧ ContDiff ℝ ∞ κ ∧ tsupport κ ⊆ closedBall 0 ρ ∧
    ∀ (u : ℂ → ℂ) z, (∀ t ∈ closedBall 0 ρ, ContDiffAt ℝ ∞ u (z + t)) →
      u z = (∫ t, κ t * u (z + t)) + ∫ t, C t * wirtinger u (z + t) := by
  obtain ⟨C, κ, h1, h2, h3, h4, h5⟩ := exists_cauchy_weights hρ
  refine ⟨fun t => conj (C t), fun t => conj (κ t), ?_, fun t ht => by simp [h2 t ht],
    conjCLE.contDiff.comp h3, ?_, fun u z hu => ?_⟩
  · exact conjCLE.toContinuousLinearMap.integrable_comp h1
  · exact closure_minimal (fun t ht => h4 (subset_tsupport _ fun h => ht (by simp [h])))
      isClosed_closedBall
  · have h6 := h5 (fun y => conj (u y)) z fun t ht => conjCLE.contDiff.contDiffAt.comp _ (hu t ht)
    have h7 := congrArg conj h6
    rw [conj_conj, map_add, ← integral_conj, ← integral_conj] at h7
    rw [h7]
    congr 1
    · simp only [map_mul, conj_conj]
    · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ closedBall 0 ρ
      · simp only [map_mul, (wirtinger_conj ((hu t ht).differentiableAt (by simp))).2, conj_conj]
      · simp [h2 t ht]

/-- Integration by parts. -/
theorem integral_mul_wirtinger_comp_add (hθ : ContDiff ℝ ∞ θ) (hθs : tsupport θ ⊆ closedBall 0 ρ)
    (hu : ∀ t ∈ closedBall 0 ρ, ContDiffAt ℝ ∞ u (z + t)) :
    ∫ t, θ t * wirtinger u (z + t) = -∫ t, wirtinger θ t * u (z + t) := by
  obtain ⟨h1, h2⟩ := contDiff_mul_comp_add hθ hθs hu
  have h := (integral_wirtinger_eq_zero (h1.of_le (by simp)) h2).1
  obtain ⟨h3, h4⟩ := contDiff_mul_comp_add hθ hθs fun t ht =>
    (contDiffAt_wirtinger_pair (hu t ht)).1
  obtain ⟨h5, h6⟩ := contDiff_mul_comp_add (contDiff_wirtinger hθ).1
    (tsupport_wirtinger_subset_tsupport.trans hθs) hu
  simp only [(wirtinger_mul_comp_add hθ hθs hu _).1] at h
  rw [integral_add (h5.continuous.integrable_of_hasCompactSupport h6)
    (h3.continuous.integrable_of_hasCompactSupport h4)] at h
  exact eq_neg_of_add_eq_zero_right h

end Cauchy

section Pairing

universe u

variable {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {K : Set ℂ} {Ω : Set ℂ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **A smooth family of functions paired with a smooth curve of integrable functions** is
smooth. -/
theorem contDiffOn_integral_mul (hK : IsCompact K) (hU : IsOpen U) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    {F : P → ℂ → ℂ} (hF : ContDiffOn ℝ ∞ (uncurry F) (U ×ˢ Ω)) {ξ : P → Lp ℂ p (volume.restrict K)}
    (hξ : ContDiffOn ℝ ∞ ξ U) : ContDiffOn ℝ ∞ (fun q => ∫ z in K, F q z * ξ q z) U := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  set μ := Measure.comap (Subtype.val : K → ℂ) volume with hμ
  have hm : MeasurePreserving (Subtype.val : K → ℂ) μ (volume.restrict K) :=
    measurePreserving_subtype_coe hK.measurableSet
  have : IsFiniteMeasure μ := ⟨by
    rw [← preimage_univ (f := Subtype.val), hm.measure_preimage nullMeasurableSet_univ,
      Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have : p.conjExponent.HolderConjugate p := .symm
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩
  let T := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := p) ℝ _ hm
  let j : ULift.{u} ℂ ≃L[ℝ] ℂ := (LinearIsometryEquiv.ulift ℝ ℂ).toContinuousLinearEquiv
  let S := ContinuousMap.toLp (α := K) (E := ℂ) p.conjExponent μ ℝ ∘L
    (j : ULift.{u} ℂ →L[ℝ] ℂ).compLeftContinuous ℝ K
  let B := (ContinuousLinearMap.mul ℝ ℂ).lpPairing μ p p.conjExponent
  have hF' : ContDiffOn ℝ ∞ (uncurry fun q z => j.symm (F q z)) (U ×ˢ Ω) :=
    j.symm.contDiff.comp_contDiffOn hF
  have h1 : ContDiffOn ℝ ∞
      (fun q => B (T (ξ q)) (S (restrictFamily K (fun q z => j.symm (F q z)) q))) U :=
    (B.contDiff.comp_contDiffOn (T.contDiff.comp_contDiffOn hξ)).clm_apply
      (S.contDiff.comp_contDiffOn (contDiffOn_restrictFamily hF' hU hΩ hKΩ))
  refine h1.congr fun q hq => ?_
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  have h2 := hm.integral_comp (MeasurableEmbedding.subtype_coe hK.measurableSet)
    fun z => F q z * ξ q z
  rw [← h2]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving (ξ q) hm,
    ContinuousMap.coeFn_toLp (p := p.conjExponent) (𝕜 := ℝ) μ
      ((j : ULift.{u} ℂ →L[ℝ] ℂ).compLeftContinuous ℝ K
        (restrictFamily K (fun q z => j.symm (F q z)) q))] with z h3 h4
  have h5 := restrictFamily_apply (F := fun q z => j.symm (F q z))
    (continuousOn_member hF'.continuousOn hKΩ hq) z
  refine Eq.trans ?_ (congrArg₂ (· * ·) h3 h4).symm
  exact (mul_comm _ _).trans (congrArg (ξ q z * ·) (congrArg j h5).symm)

/-- **A smooth family of functions against an integrable weight**, as a function of a translation
and the parameter. -/
theorem contDiffOn_integral_mul_comp_add {ρ : ℝ} (hρ : 0 < ρ) (hU : IsOpen U) {C : ℂ → ℂ}
    (hC : Integrable C) (hCs : ∀ t ∉ closedBall 0 ρ, C t = 0) {z₀ : ℂ} {g : P → ℂ → ℂ}
    (hg : ContDiffOn ℝ ∞ (uncurry g) (U ×ˢ ball z₀ (3 * ρ))) :
    ContDiffOn ℝ ∞ (fun x : P × ℂ => ∫ t, C t * g x.1 (x.2 + t)) (U ×ˢ ball z₀ ρ) := by
  have hF : ContDiffOn ℝ ∞ (uncurry fun (x : P × ℂ) t => g x.1 (x.2 + t))
      ((U ×ˢ ball z₀ ρ) ×ˢ ball 0 (2 * ρ)) := by
    refine hg.comp (f := fun y : (P × ℂ) × ℂ => (y.1.1, y.1.2 + y.2)) (by fun_prop) ?_
    rintro ⟨⟨q, z⟩, t⟩ ⟨⟨hq, hz⟩, ht⟩
    refine ⟨hq, ?_⟩
    rw [mem_ball, dist_eq_norm] at hz ⊢
    rw [mem_ball_zero_iff] at ht
    calc ‖z + t - z₀‖ = ‖(z - z₀) + t‖ := by ring_nf
      _ ≤ ‖z - z₀‖ + ‖t‖ := norm_add_le _ _
      _ < 3 * ρ := by linarith
  have h := contDiffOn_integral_mul (p := 1) (isCompact_closedBall (0 : ℂ) ρ) (hU.prod isOpen_ball)
    isOpen_ball (closedBall_subset_ball (by linarith)) hF
    (ξ := fun _ => (hC.integrableOn (s := closedBall 0 ρ)).toL1 C) contDiffOn_const
  refine h.congr fun x _ => ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 0 ρ) fun t ht => by
    rw [hCs t ht, zero_mul]]
  refine integral_congr_ae ?_
  filter_upwards [(hC.integrableOn (s := closedBall 0 ρ)).coeFn_toL1] with t ht
  rw [ht, mul_comm]

/-- The Jacobian of a smooth family of maps of the plane is smooth. -/
theorem contDiffOn_det_fderiv (hU : IsOpen U) (hΩ : IsOpen Ω) {w : P → ℂ → ℂ}
    (hw : ContDiffOn ℝ ∞ (uncurry w) (U ×ˢ Ω)) :
    ContDiffOn ℝ ∞ (fun x : P × ℂ => (fderiv ℝ (w x.1) x.2).det) (U ×ˢ Ω) := by
  have hd : ∀ v : ℂ, ContDiffOn ℝ ∞ (fun x : P × ℂ => fderiv ℝ (w x.1) x.2 v) (U ×ˢ Ω) :=
    fun v => by
    refine ((hw.fderiv_of_isOpen (hU.prod hΩ) le_rfl).clm_apply
      (contDiffOn_const (c := ((0, v) : P × ℂ)))).congr fun x hx => ?_
    have h1 := ((hw.differentiableOn (by simp)).differentiableAt
      ((hU.prod hΩ).mem_nhds hx)).hasFDerivAt
    have h2 := h1.comp (f := fun y => (x.1, y)) x.2 ((hasFDerivAt_const x.1 x.2).prodMk
      (hasFDerivAt_id x.2))
    have h3 : fderiv ℝ (w x.1) x.2 = _ := h2.fderiv
    rw [h3]
    rfl
  simp only [det_fderiv, wirtinger, wirtingerBar, normSq_eq_norm_sq]
  exact ((((hd 1).sub (contDiffOn_const.mul (hd I))).div_const 2).norm_sq ℝ).sub
    ((((hd 1).add (contDiffOn_const.mul (hd I))).div_const 2).norm_sq ℝ)

/-- **A smooth weight against a family that is smooth in the mean after a change of variables**. -/
theorem contDiffOn_integral_mul_of_comp {ρ : ℝ} (hU : IsOpen U) {κ : ℂ → ℂ} (hκ : ContDiff ℝ ∞ κ)
    (hκs : tsupport κ ⊆ closedBall 0 ρ) {z₀ : ℂ} {w : P → ℂ → ℂ} (hΩ : IsOpen Ω)
    (hw : ContDiffOn ℝ ∞ (uncurry w) (U ×ˢ Ω)) (hwi : ∀ q ∈ U, InjOn (w q) Ω)
    (hdet : ∀ q ∈ U, ∀ y ∈ Ω, (fderiv ℝ (w q) y).det ≠ 0) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hwK : ∀ q ∈ U, ball z₀ (3 * ρ) ⊆ w q '' K) {x : P → ℂ → ℂ}
    {ξ : P → Lp ℂ p (volume.restrict K)} (hξ : ContDiffOn ℝ ∞ ξ U)
    (hx : ∀ q ∈ U, ∀ᵐ y ∂volume.restrict K, x q (w q y) = ξ q y) :
    ContDiffOn ℝ ∞ (fun y : P × ℂ => ∫ t, κ t * x y.1 (y.2 + t)) (U ×ˢ ball z₀ ρ) := by
  set F : P × ℂ → ℂ → ℂ := fun y v => (|(fderiv ℝ (w y.1) v).det| : ℝ) * κ (w y.1 v - y.2) with hF
  have hFs : ContDiffOn ℝ ∞ (uncurry F) ((U ×ˢ ball z₀ ρ) ×ˢ Ω) := by
    have hp : ContDiffOn ℝ ∞ (fun y : (P × ℂ) × ℂ => (y.1.1, y.2)) ((U ×ˢ ball z₀ ρ) ×ˢ Ω) := by
      fun_prop
    have hm : MapsTo (fun y : (P × ℂ) × ℂ => (y.1.1, y.2)) ((U ×ˢ ball z₀ ρ) ×ˢ Ω) (U ×ˢ Ω) :=
      fun y hy => ⟨hy.1.1, hy.2⟩
    refine ContDiffOn.mul ?_ (hκ.comp_contDiffOn ((hw.comp hp hm).sub (by fun_prop)))
    exact ofRealCLM.contDiff.comp_contDiffOn (((contDiffOn_det_fderiv hU hΩ hw).comp hp hm).abs
      fun y hy => hdet _ hy.1.1 _ hy.2)
  refine (contDiffOn_integral_mul (ξ := fun y : P × ℂ => ξ y.1) hK (hU.prod isOpen_ball) hΩ hKΩ hFs
    (hξ.comp contDiffOn_fst fun y hy => hy.1)).congr fun y hy => ?_
  have hq := hy.1
  have hd : ∀ v ∈ K, HasFDerivWithinAt (w y.1) (fderiv ℝ (w y.1) v) K v := fun v hv =>
    ((((hw.differentiableOn (by simp)).differentiableAt ((hU.prod hΩ).mem_nhds
      (⟨hq, hKΩ hv⟩ : (y.1, v) ∈ U ×ˢ Ω))).comp v (f := fun v => (y.1, v))
        (by fun_prop)).hasFDerivAt).hasFDerivWithinAt
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume hK.measurableSet hd
    ((hwi _ hq).mono hKΩ) fun v => κ (v - y.2) * x y.1 v
  have h2 : ∫ t, κ t * x y.1 (y.2 + t) = ∫ v, κ (v - y.2) * x y.1 v := by
    rw [← integral_add_right_eq_self (fun v => κ (v - y.2) * x y.1 v) y.2]
    simp only [add_sub_cancel_right, add_comm]
  rw [h2, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := w y.1 '' K) fun v hv => ?_, h1]
  · refine integral_congr_ae ?_
    filter_upwards [hx _ hq] with v hv
    rw [hv, Complex.real_smul, mul_assoc]
  · have : v - y.2 ∉ closedBall 0 ρ := fun h => hv (hwK _ hq ?_)
    · rw [image_eq_zero_of_notMem_tsupport fun h => this (hκs h), zero_mul]
    · rw [mem_closedBall_zero_iff, ← dist_eq_norm] at h
      have h3 := dist_triangle v y.2 z₀
      have h4 : dist y.2 z₀ < ρ := hy.2
      exact mem_ball.2 (by linarith [dist_nonneg (x := y.2) (y := z₀)])

/-- **Joint smoothness.**  For a smooth family `b` of forms on the plane with `b = ∂x + a`, `a`
holomorphic, the functions `x` are jointly smooth as soon as they depend smoothly on the parameter
in the mean, after a smooth change of variables. -/
theorem contDiffOn_of_wirtinger {ρ : ℝ} (hρ : 0 < ρ) (hU : IsOpen U) {z₀ : ℂ} {w : P → ℂ → ℂ}
    (hΩ : IsOpen Ω) (hw : ContDiffOn ℝ ∞ (uncurry w) (U ×ˢ Ω)) (hwi : ∀ q ∈ U, InjOn (w q) Ω)
    (hdet : ∀ q ∈ U, ∀ y ∈ Ω, (fderiv ℝ (w q) y).det ≠ 0) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hwK : ∀ q ∈ U, ball z₀ (3 * ρ) ⊆ w q '' K) {x a b : P → ℂ → ℂ}
    {ξ : P → Lp ℂ p (volume.restrict K)} (hξ : ContDiffOn ℝ ∞ ξ U)
    (hx : ∀ q ∈ U, ∀ᵐ y ∂volume.restrict K, x q (w q y) = ξ q y)
    (hxs : ∀ q ∈ U, ContDiffOn ℝ ∞ (x q) (ball z₀ (3 * ρ)))
    (ha : ∀ q ∈ U, DifferentiableOn ℂ (a q) (ball z₀ (3 * ρ)))
    (hb : ContDiffOn ℝ ∞ (uncurry b) (U ×ˢ ball z₀ (3 * ρ)))
    (hab : ∀ q ∈ U, ∀ z ∈ ball z₀ (3 * ρ), b q z = wirtinger (x q) z + a q z) :
    ContDiffOn ℝ ∞ (uncurry x) (U ×ˢ ball z₀ (ρ / 3)) := by
  obtain ⟨C, κ, hC, hCs, hκ, hκs, hcau⟩ := exists_cauchy_weights hρ
  obtain ⟨D, μ, hD, hDs, hμ, hμs, hbar⟩ := exists_cauchy_weights_conj (show 0 < ρ / 3 by positivity)
  have hadd : ∀ {r s : ℝ} {z : ℂ}, z ∈ ball z₀ r → ∀ t ∈ closedBall 0 s, z + t ∈ ball z₀ (r + s) :=
    fun {r s z} hz t ht => by
    rw [mem_closedBall_zero_iff] at ht
    rw [mem_ball, dist_eq_norm] at hz ⊢
    calc ‖z + t - z₀‖ = ‖(z - z₀) + t‖ := by ring_nf
      _ ≤ ‖z - z₀‖ + ‖t‖ := norm_add_le _ _
      _ < r + s := by linarith
  have h3 : 3 * (ρ / 3) = ρ := by ring
  have hsub : ball z₀ ρ ⊆ ball z₀ (3 * ρ) := ball_subset_ball (by linarith)
  have hxa : ∀ q ∈ U, ∀ z ∈ ball z₀ (3 * ρ), ContDiffAt ℝ ∞ (x q) z ∧ ContDiffAt ℝ ∞ (a q) z ∧
      ContDiffAt ℝ ∞ (b q) z := fun q hq z hz => by
    have h1 : ContDiffAt ℂ ∞ (a q) z := ((ha q hq).analyticAt (isOpen_ball.mem_nhds hz)).contDiffAt
    exact ⟨(hxs q hq).contDiffAt (isOpen_ball.mem_nhds hz), h1.restrict_scalars ℝ,
      (hb.contDiffAt ((hU.prod isOpen_ball).mem_nhds (⟨hq, hz⟩ : (q, z) ∈ U ×ˢ _))).comp z
        (f := fun z => (q, z)) (by fun_prop)⟩
  have has : ContDiffOn ℝ ∞ (uncurry a) (U ×ˢ ball z₀ ρ) := by
    have h1 := contDiffOn_integral_mul_comp_add hρ hU
      (hκ.continuous.integrable_of_hasCompactSupport ((isCompact_closedBall (0 : ℂ)
        ρ).of_isClosed_subset (isClosed_tsupport κ) hκs))
      (fun t ht => image_eq_zero_of_notMem_tsupport fun h => ht (hκs h)) hb
    have h2 := contDiffOn_integral_mul_of_comp hU (contDiff_wirtinger hκ).1
      (tsupport_wirtinger_subset_tsupport.trans hκs) hΩ hw hwi hdet hK hKΩ hwK hξ hx
    refine (h1.add h2).congr fun y hy => ?_
    have hm : ∀ t ∈ closedBall 0 ρ, y.2 + t ∈ ball z₀ (3 * ρ) := fun t ht =>
      ball_subset_ball (by linarith) (hadd hy.2 t ht)
    have h4 := hcau (a y.1) y.2 fun t ht => (hxa _ hy.1 _ (hm t ht)).2.1
    have h5 : ∫ t, C t * wirtingerBar (a y.1) (y.2 + t) = 0 := by
      refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans (integral_zero _ _)
      by_cases ht : t ∈ closedBall 0 ρ
      · simp only [(wirtinger_of_differentiableAt ((ha _ hy.1).differentiableAt
          (isOpen_ball.mem_nhds (hm t ht)))).2, mul_zero]
      · simp only [hCs t ht, zero_mul]
    have h6 := integral_mul_wirtinger_comp_add hκ hκs fun t ht => (hxa _ hy.1 _ (hm t ht)).1
    obtain ⟨i1, i2⟩ := contDiff_mul_comp_add hκ hκs fun t ht => (hxa _ hy.1 _ (hm t ht)).2.1
    obtain ⟨i3, i4⟩ := contDiff_mul_comp_add hκ hκs fun t ht =>
      (contDiffAt_wirtinger_pair (hxa _ hy.1 _ (hm t ht)).1).1
    have h7 : ∫ t, κ t * b y.1 (y.2 + t) =
        (∫ t, κ t * wirtinger (x y.1) (y.2 + t)) + ∫ t, κ t * a y.1 (y.2 + t) := by
      rw [← integral_add (i3.continuous.integrable_of_hasCompactSupport i4)
        (i1.continuous.integrable_of_hasCompactSupport i2)]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ closedBall 0 ρ
      · simp only [hab _ hy.1 _ (hm t ht), mul_add]
      · simp only [image_eq_zero_of_notMem_tsupport fun h => ht (hκs h), zero_mul, add_zero]
    rw [h5, add_zero] at h4
    change a y.1 y.2 = _ + _
    rw [h7, h6, h4]
    abel
  have hD' := contDiffOn_integral_mul_comp_add (show 0 < ρ / 3 by positivity) hU hD hDs
    (g := fun q z => b q z - a q z) (by
      rw [h3]
      exact (hb.mono (prod_mono_right hsub)).sub has)
  have hμ' := contDiffOn_integral_mul_of_comp (ρ := ρ / 3) hU hμ hμs hΩ hw hwi hdet hK hKΩ
    (fun q hq => by rw [h3]; exact hsub.trans (hwK q hq)) hξ hx
  refine (hμ'.add hD').congr fun y hy => ?_
  have hm : ∀ t ∈ closedBall 0 (ρ / 3), y.2 + t ∈ ball z₀ (3 * ρ) := fun t ht =>
    ball_subset_ball (by linarith) (hadd hy.2 t ht)
  refine (hbar (x y.1) y.2 fun t ht => (hxa _ hy.1 _ (hm t ht)).1).trans ?_
  refine congrArg (_ + ·) (integral_congr_ae (Eventually.of_forall fun t => ?_))
  by_cases ht : t ∈ closedBall 0 (ρ / 3)
  · simp only [hab _ hy.1 _ (hm t ht), add_sub_cancel_right]
  · simp only [hDs t ht, zero_mul]

/-- **Uniform inverses**: the members of a smooth family of maps of the plane near one of them, that
is invertible to first order at a point, are injective on one ball around the point and cover one
ball around its value. -/
theorem exists_injOn_ball {w : P → ℂ → ℂ} {q₀ : P} {y₀ : ℂ}
    (hw : ContDiffAt ℝ 1 (uncurry w) (q₀, y₀)) (hdet : (fderiv ℝ (w q₀) y₀).det ≠ 0)
    (hΩ : Ω ∈ 𝓝 y₀) : ∃ ε > 0, ∃ ρ > 0, closedBall y₀ ε ⊆ Ω ∧
      ∀ᶠ q in 𝓝 q₀, InjOn (w q) (ball y₀ ε) ∧ ball (w q₀ y₀) ρ ⊆ w q '' closedBall y₀ (ε / 2) := by
  set A := (fderiv ℝ (w q₀) y₀).toContinuousLinearEquivOfDetNeZero hdet with hA
  have hD := hw.hasStrictFDerivAt one_ne_zero
  have hAD : ∀ v, fderiv ℝ (uncurry w) (q₀, y₀) (0, v) = A v := fun v => by
    have h2 := hD.hasFDerivAt.comp (f := fun y => (q₀, y)) y₀ ((hasFDerivAt_const q₀ y₀).prodMk
      (hasFDerivAt_id y₀))
    have h3 : fderiv ℝ (w q₀) y₀ = _ := h2.fderiv
    rw [hA, ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply, h3]
    rfl
  set r := A.toNonlinearRightInverse with hr
  have hr0 : 0 < r.nnnorm := A.nnnorm_symm_pos
  obtain ⟨s, hs, happ⟩ := hD.approximates_deriv_on_nhds (c := r.nnnorm⁻¹ / 2)
    (Or.inr (by positivity))
  obtain ⟨s₁, hs₁, s₂, hs₂, hsub⟩ := mem_nhds_prod_iff.1 hs
  obtain ⟨ε, hε, hεs⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hs₂ hΩ)
  set δ : ℝ := (r.nnnorm : ℝ)⁻¹ / 2 * (ε / 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hc : ContinuousAt (fun q => w q y₀) q₀ :=
    hw.continuousAt.comp (f := fun q => (q, y₀)) (by fun_prop)
  refine ⟨ε, hε, δ / 2, by positivity, hεs.trans inter_subset_right, ?_⟩
  filter_upwards [hs₁, Metric.tendsto_nhds.1 hc (δ / 2) (by positivity)] with q hq hqd
  have happ' : ApproximatesLinearOn (w q) (A : ℂ →L[ℝ] ℂ) (closedBall y₀ ε) (r.nnnorm⁻¹ / 2) :=
    fun x hx y hy => by
    have h := happ (q, x) (hsub ⟨hq, (hεs hx).1⟩) (q, y) (hsub ⟨hq, (hεs hy).1⟩)
    rw [Prod.mk_sub_mk, sub_self, hAD] at h
    refine h.trans_eq ?_
    simp [Prod.norm_def]
  refine ⟨(happ'.injOn (Or.inr (NNReal.half_lt_self (inv_ne_zero hr0.ne')))).mono
    ball_subset_closedBall, fun z hz => ?_⟩
  refine happ'.surjOn_closedBall_of_nonlinearRightInverse r (by positivity : 0 ≤ ε / 2)
    (closedBall_subset_closedBall (by linarith)) ?_
  have h1 := dist_triangle z (w q₀ y₀) (w q y₀)
  have h2 : dist z (w q₀ y₀) < δ / 2 := hz
  rw [dist_comm] at hqd
  rw [mem_closedBall, NNReal.coe_div, NNReal.coe_inv, NNReal.coe_two, sub_half]
  linarith

end Pairing

section Hodge

universe u

variable {Γ : Type*} [Group Γ] {P V : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : P → Γ →* SL(2, ℝ)}
  {R : P → Γ →* (V ≃ₗᵢ[ℂ] V)} {q₀ : P} {U : Set P} {w : P → ℂ → ℂ} {A : P → ℂ → V →L[ℂ] V}

/-- **The exact part of a smooth family of equivariant one-forms is jointly smooth.** -/
theorem IsFormTrivialisation.contDiffAt [FiniteDimensional ℂ V]
    (T : IsFormTrivialisation ι R q₀ U w A) (h : IsProperCocompact (ι q₀))
    (hR : ∀ v, (∀ γ, R q₀ γ v = v) → v = 0) {b x : P → ℂ → V}
    (hb : ContDiffOn ℝ ∞ (uncurry b) (U ×ˢ upperHalfPlaneSet))
    (hbγ : ∀ q ∈ U, IsEquivariantForm (ι q) (R q) (b q))
    (hx : ∀ q ∈ U, x q ∈ equivariantMaps (ι q) (R q))
    (ha : ∀ q ∈ U, DifferentiableOn ℂ (fun z => b q z - dz (x q) z) upperHalfPlaneSet) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : ContDiffAt ℝ ∞ (uncurry x) (q₀, z) := by
  have hH := isOpen_upperHalfPlaneSet
  have hws : ContDiffAt ℝ ∞ (uncurry w) (q₀, z) :=
    T.contDiffOn_map.contDiffAt ((T.isOpen.prod hH).mem_nhds ⟨T.mem, hz⟩)
  have hdet : ∀ q ∈ U, ∀ y ∈ upperHalfPlaneSet, (fderiv ℝ (w q) y).det ≠ 0 := fun q hq y hy => by
    rw [det_fderiv, normSq_eq_norm_sq, normSq_eq_norm_sq, ← dz_eq_wirtinger,
      ← dzbar_eq_wirtingerBar]
    exact T.jacobian_ne q hq y hy
  obtain ⟨ε, hε, ρ, hρ, hεU, hev⟩ := exists_injOn_ball (hws.of_le (by simp)) (hdet q₀ T.mem z hz)
    (hH.mem_nhds hz)
  rw [T.map_self z hz] at hev
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hH z hz
  obtain ⟨U₁, hU₁, hU₁o, hq₁, ξ, hξ, hξx⟩ := T.exists_contDiffOn h hR hb hbγ hx ha
    (isCompact_closedBall z (ε / 2))
    ((closedBall_subset_closedBall (by linarith)).trans hεU)
  obtain ⟨U₂, hU₂, hU₂o, hq₂⟩ := _root_.mem_nhds_iff.1 (hev.and (hU₁o.mem_nhds hq₁))
  set σ := min ρ r / 3 with hσ
  have hσ0 : 0 < σ := by positivity
  have h3 : 3 * σ = min ρ r := by rw [hσ]; ring
  have hσH : ball z (3 * σ) ⊆ upperHalfPlaneSet := by
    rw [h3]; exact (ball_subset_ball (min_le_right _ _)).trans hrU
  have hU₂U : U₂ ⊆ U := fun q hq => hU₁ (hU₂ hq).2
  have hbd : ∀ q ∈ U₂, ∀ y ∈ upperHalfPlaneSet, DifferentiableAt ℝ (x q) y := fun q hq y hy =>
    ((hx q (hU₂U hq)).2.differentiableOn (by norm_num)).differentiableAt (hH.mem_nhds hy)
  have hball : ball z ε ⊆ upperHalfPlaneSet := ball_subset_closedBall.trans hεU
  set e := stdOrthonormalBasis ℂ V with he
  have key : ∀ i, ContDiffOn ℝ ∞ (uncurry fun q z => innerSL ℂ (e i) (x q z))
      (U₂ ×ˢ ball z (σ / 3)) := fun i => by
    set l : V →L[ℂ] ℂ := innerSL ℂ (e i) with hl
    refine contDiffOn_of_wirtinger hσ0 hU₂o isOpen_ball
      (T.contDiffOn_map.mono (prod_mono hU₂U hball)) (fun q hq => (hU₂ hq).1.1)
      (fun q hq y hy => hdet q (hU₂U hq) y (hball hy)) (isCompact_closedBall z (ε / 2))
      (closedBall_subset_ball (by linarith)) (fun q hq => ?_)
      (ξ := fun q => (l.restrictScalars ℝ).compLpL 2 _ (ξ q))
      (a := fun q z => l (b q z - dz (x q) z)) (b := fun q z => l (b q z)) ?_ (fun q hq => ?_)
      (fun q hq => ?_) (fun q hq => ?_) ?_ fun q hq y hy => ?_
    · rw [h3]
      exact (ball_subset_ball (min_le_left _ _)).trans (hU₂ hq).1.2
    · exact ContinuousLinearMap.contDiff _ |>.comp_contDiffOn (hξ.mono fun q hq => (hU₂ hq).2)
    · filter_upwards [hξx q (hU₂ hq).2,
        (l.restrictScalars ℝ).coeFn_compLpL (ξ q)] with y h1 h2
      rw [h2, h1]
      rfl
    · exact (l.restrictScalars ℝ).contDiff.comp_contDiffOn ((hx q (hU₂U hq)).2.mono hσH)
    · exact l.differentiable.comp_differentiableOn ((ha q (hU₂U hq)).mono hσH)
    · exact (l.restrictScalars ℝ).contDiff.comp_contDiffOn (hb.mono (prod_mono hU₂U hσH))
    · rw [← dz_eq_wirtinger, (dz_clm l (hbd q hq y (hσH hy))).1, map_sub]
      abel
  have hm : U₂ ×ˢ ball z (σ / 3) ∈ 𝓝 (q₀, z) :=
    (hU₂o.prod isOpen_ball).mem_nhds ⟨hq₂, mem_ball_self (by positivity)⟩
  have hs : ContDiffAt ℝ ∞ (fun p : P × ℂ => ∑ i, (inner ℂ (e i) (x p.1 p.2) : ℂ) • e i) (q₀, z) :=
    ContDiffAt.sum fun i _ => ((key i).contDiffAt hm).smul contDiffAt_const
  exact hs.congr_of_eventuallyEq (Eventually.of_forall fun p => (e.sum_repr' _).symm)

end Hodge

end FurtherTheory.Faithful
