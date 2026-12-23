/-
The round metric on the bifold of the empty web.
-/
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Canon.Lemmas.GaugeAnalysis.EmptyWebFlat.Bundle

/-!
# The round metric on the bifold of the empty web

The pair of square roots at a point of a chart, divided by its norm, is a point of the unit sphere
of pairs.  Changes of charts change it by signs, so its derivatives give a metric.

## Main definitions

* `GaugeAnalysis.EmptyWebValue.unitPair`: the point of the unit sphere.
* `GaugeAnalysis.EmptyWebValue.roundMetric`: the metric.
-/

open scoped ContDiff Topology RealInnerProductSpace Matrix
open Set Filter InstantonWeb InstantonWeb.FlatModel GaugeAnalysis.WebAtlas GaugeAnalysis.EmptyWebFlat

noncomputable section

namespace GaugeAnalysis.EmptyWebValue

/-- Pairs of complex numbers with the Euclidean norm. -/
abbrev Pairs : Type := WithLp 2 (ℂ × ℂ)

/-- The pair of square roots at a point of a chart, divided by its norm. -/
def unitPair (i : Bool × Bool) (x : E3) : Pairs :=
  ‖WithLp.toLp 2 (rootPair i x)‖⁻¹ • WithLp.toLp 2 (rootPair i x)

variable {r : ℝ} {i j : Bool × Bool} {x : E3}

theorem toLp_rootPair_ne_zero (i : Bool × Bool) (x : E3) :
    (WithLp.toLp 2 (rootPair i x) : Pairs) ≠ 0 := by
  intro h
  have h' : rootPair i x = 0 := congrArg WithLp.ofLp h
  exact twist_ne_zero i.1 (v := (phase (x 0), (split x).2)) (phase_ne_zero _) h'

theorem norm_unitPair (i : Bool × Bool) (x : E3) : ‖unitPair i x‖ = 1 := by
  rw [unitPair, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (toLp_rootPair_ne_zero i x))]

theorem contDiff_toLp_rootPair (i : Bool × Bool) :
    ContDiff ℝ ∞ fun x => (WithLp.toLp 2 (rootPair i x) : Pairs) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.contDiff.comp (contDiff_rootPair i)

theorem contDiff_unitPair (i : Bool × Bool) : ContDiff ℝ ∞ (unitPair i) :=
  (((contDiff_toLp_rootPair i).norm ℝ (toLp_rootPair_ne_zero i)).inv
    fun x => norm_ne_zero_iff.2 (toLp_rootPair_ne_zero i x)).smul (contDiff_toLp_rootPair i)

/-- The derivative of the pair of roots. -/
theorem fderiv_rootPair (i : Bool × Bool) (x v : E3) :
    fderiv ℝ (rootPair i) x v = twist i.1 ((v 0 : ℂ) * Complex.I * phase (x 0), (split v).2) := by
  have h0 : HasFDerivAt (fun y : E3 => phase (y 0)) (ContinuousLinearMap.smulRight
      (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ) (Complex.I * phase (x 0))) x := by
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
        (Complex.I * phase (x 0)) (x 0) := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := x 0)).mul_const Complex.I).cexp
      simpa [phase, mul_comm (Complex.exp _)] using this
    exact (HasFDerivAt.comp (f := fun y : E3 => y 0) x h1.hasFDerivAt
      (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp)
  have h2 : HasFDerivAt (fun y : E3 => (split y).2) ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp
      (split : E3 →L[ℝ] ℝ × ℂ)) x :=
    ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (split : E3 →L[ℝ] ℝ × ℂ)).hasFDerivAt
  obtain ⟨s, e⟩ := i
  cases s
  · rw [show rootPair (false, e) = fun y => (phase (y 0), (split y).2) from rfl,
      (h0.prodMk h2).fderiv]
    simp [twist, mul_assoc]
  · rw [show rootPair (true, e) = fun y => ((split y).2, phase (y 0)) from rfl,
      (h2.prodMk h0).fderiv]
    simp [twist, mul_assoc]

/-- The map to the sphere is an immersion. -/
theorem fderiv_unitPair_injective (i : Bool × Bool) (x : E3) :
    Function.Injective (fderiv ℝ (unitPair i) x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hP : DifferentiableAt ℝ (fun x => (WithLp.toLp 2 (rootPair i x) : Pairs)) x :=
    (contDiff_toLp_rootPair i).differentiable (by simp) x
  have hn : DifferentiableAt ℝ (fun x => ‖(WithLp.toLp 2 (rootPair i x) : Pairs)‖) x :=
    hP.norm ℝ (toLp_rootPair_ne_zero i x)
  have hF : DifferentiableAt ℝ (unitPair i) x := (contDiff_unitPair i).differentiable (by simp) x
  have h1 : (fun x => (WithLp.toLp 2 (rootPair i x) : Pairs)) =
      fun x => ‖(WithLp.toLp 2 (rootPair i x) : Pairs)‖ • unitPair i x := funext fun y => by
    rw [unitPair, smul_inv_smul₀ (norm_ne_zero_iff.2 (toLp_rootPair_ne_zero i y))]
  have h2 := congrArg (fun L : E3 →L[ℝ] Pairs => L v) (congrArg (fun f => fderiv ℝ f x) h1)
  have h3 : fderiv ℝ (fun x => (WithLp.toLp 2 (rootPair i x) : Pairs)) x v =
      WithLp.toLp 2 (fderiv ℝ (rootPair i) x v) := by
    have h4 := ((WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.toContinuousLinearMap.hasFDerivAt
      (x := rootPair i x)).comp x
        ((contDiff_rootPair i).differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun L : E3 →L[ℝ] Pairs => L v) h4.fderiv
  obtain ⟨c, hc⟩ : ∃ c : ℝ, fderiv ℝ (rootPair i) x v = c • rootPair i x := by
    refine ⟨fderiv ℝ (fun x => ‖(WithLp.toLp 2 (rootPair i x) : Pairs)‖) x v *
      ‖(WithLp.toLp 2 (rootPair i x) : Pairs)‖⁻¹, ?_⟩
    rw [h3, fderiv_fun_smul hn hF] at h2
    have h4 := congrArg WithLp.ofLp h2
    simpa [hv, unitPair, smul_smul] using h4
  have e := congrArg (twist i.1) ((fderiv_rootPair i x v).symm.trans hc)
  rw [rootPair, ← twist_smul, twist_twist, twist_twist] at e
  have e1 : (v 0 : ℂ) * Complex.I = c :=
    mul_right_cancel₀ (phase_ne_zero (x 0)) ((congrArg Prod.fst e).trans (Complex.real_smul ..))
  have e2 : (split v).2 = c • (split x).2 := congrArg Prod.snd e
  have e3 : c = 0 := by simpa using (congrArg Complex.re e1).symm
  have e4 : v 0 = 0 := by simpa [e3] using congrArg Complex.im e1
  rw [e3, zero_smul] at e2
  exact split.injective ((Prod.ext e4 e2 : split v = 0).trans (map_zero split).symm)

/-! ### Changes of charts -/

/-- The sign of a truth value. -/
def signLine (a : Bool) : ℂ ≃ₗᵢ[ℝ] ℂ := if a then .neg ℝ else .refl ℝ ℂ

/-- The change of the signs of the two components of a pair. -/
def signPair (a b : Bool) : Pairs ≃ₗᵢ[ℝ] Pairs := .withLpProdCongr 2 (signLine a) (signLine b)

/-- Numbers whose squares are on one ray differ by a sign and a factor. -/
theorem eq_sqrt_smul_signLine {a b : ℂ} {l : ℝ} (hl : 0 < l) (h : a ^ 2 = (l : ℂ) * b ^ 2) :
    a = Real.sqrt l • signLine (opposite a b) b := by
  have hs := Real.sqrt_pos.2 hl
  have hs' : ((Real.sqrt l : ℝ) : ℂ) ^ 2 = (l : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hl.le]
  rcases eq_or_ne b 0 with rfl | hb
  · rw [map_zero, smul_zero]
    simpa using h
  rw [← hs', ← mul_pow] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with e | e
  · rw [e, opposite_smul hb, decide_eq_false (not_lt.2 hs.le)]
    simp [signLine]
  · rw [e, show -((Real.sqrt l : ℂ) * b) = ((-Real.sqrt l : ℝ) : ℂ) * b by simp, opposite_smul hb,
      decide_eq_true (neg_lt_zero.2 hs)]
    simp [signLine]

/-- Over one point the points of the unit sphere differ by signs. -/
theorem unitPair_eq (hr : 0 < r) {y : E3} (h : coverPoint r i x = coverPoint r j y) :
    unitPair j y = signPair (opposite (entry false (rootPair j y)) (entry false (rootPair i x)))
      (opposite (entry true (rootPair j y)) (entry true (rootPair i x))) (unitPair i x) := by
  obtain ⟨l, hl, e⟩ := squares_eq_of_coverPoint_eq hr h
  have hs := Real.sqrt_pos.2 hl
  have h1 : (WithLp.toLp 2 (rootPair j y) : Pairs) = Real.sqrt l • signPair
      (opposite (entry false (rootPair j y)) (entry false (rootPair i x)))
      (opposite (entry true (rootPair j y)) (entry true (rootPair i x)))
      (WithLp.toLp 2 (rootPair i x)) := by
    refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
    · exact eq_sqrt_smul_signLine hl ((congrArg Prod.fst e).trans (Complex.real_smul ..))
    · exact eq_sqrt_smul_signLine hl ((congrArg Prod.snd e).trans (Complex.real_smul ..))
  rw [unitPair, h1, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_of_pos hs,
    smul_smul, unitPair, map_smul]
  congr 1
  field_simp

/-- Along a change of charts the signs are locally constant. -/
theorem exists_signPair (hr : 0 < r) {U : Set E3} {ψ : E3 → E3}
    (h : (flatAtlas hr).IsLift i j U ψ) {q : E3} (hq : q ∈ U) :
    ∃ a b, (fun q' => unitPair j (ψ q')) =ᶠ[𝓝 q] fun q' => signPair a b (unitPair i q') := by
  obtain ⟨c, hc, hc'⟩ := exists_sign hr h false
  obtain ⟨e, he, he'⟩ := exists_sign hr h true
  have hfree : ∀ q' ∈ U, IsFree ({1, 2} : Finset (Fin 3)) q' →
      unitPair j (ψ q') = signPair (c q') (e q') (unitPair i q') := fun q' hq' hf => by
    rw [unitPair_eq hr (h.2.2.2.2 q' hq').symm, hc' q' hq' hf, he' q' hq' hf]
  refine ⟨c q, e q, ?_⟩
  have hev := ((hc q hq).and (he q hq)).and (h.1.mem_nhds hq)
  filter_upwards [hev.eventually_nhds] with q' hq'
  obtain ⟨ht, hf⟩ := tendsto_free q'
  have hψ : ContinuousAt ψ q' :=
    h.2.2.2.1.continuousOn.continuousAt (h.1.mem_nhds hq'.self_of_nhds.2)
  refine tendsto_nhds_unique
    (((contDiff_unitPair j).continuous.continuousAt.comp hψ).tendsto.comp ht) ?_
  refine (((signPair (c q) (e q)).continuous.comp
    (contDiff_unitPair i).continuous).continuousAt.tendsto.comp ht).congr' ?_
  filter_upwards [hf, ht.eventually hq'] with t htf htU
  simp only [Function.comp_apply]
  rw [hfree _ htU.2 htf, htU.1.1, htU.1.2]

/-- The derivative of the map to the sphere along a coordinate. -/
def edgeVector (i : Bool × Bool) (x : E3) (μ : Fin 3) : Pairs :=
  fderiv ℝ (unitPair i) x (EuclideanSpace.single μ 1)

theorem contDiff_edgeVector (i : Bool × Bool) (μ : Fin 3) :
    ContDiff ℝ ∞ fun x => edgeVector i x μ :=
  ((contDiff_unitPair i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem linearIndependent_edgeVector (i : Bool × Bool) (x : E3) :
    LinearIndependent ℝ (edgeVector i x) := by
  have h : LinearIndependent ℝ fun μ : Fin 3 => (EuclideanSpace.single μ (1 : ℝ) : E3) :=
    (funext (EuclideanSpace.basisFun_apply (Fin 3) ℝ)) ▸
      (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.linearIndependent
  exact h.map' (fderiv ℝ (unitPair i) x).toLinearMap
    (LinearMap.ker_eq_bot.2 (fderiv_unitPair_injective i x))

/-- The round metric. -/
def roundMetric (hr : 0 < r) : BifoldMetric (flatAtlas hr) where
  gram i x := Matrix.gram ℝ (edgeVector i x)
  contDiffOn_gram i μ ν :=
    ((contDiff_edgeVector i μ).inner ℝ (contDiff_edgeVector i ν)).contDiffOn
  posDef_gram i x _ := Matrix.posDef_gram_of_linearIndependent (linearIndependent_edgeVector i x)
  gram_lift i j U ψ h q hq := by
    obtain ⟨a, b, hL⟩ := exists_signPair hr h hq
    set L := signPair a b
    have hψ : DifferentiableAt ℝ ψ q :=
      (h.2.2.2.1.contDiffAt (h.1.mem_nhds hq)).differentiableAt (by simp)
    have h1 (v : E3) : fderiv ℝ (unitPair j) (ψ q) (fderiv ℝ ψ q v) =
        L (fderiv ℝ (unitPair i) q v) := by
      have h2 := (((contDiff_unitPair j).differentiable (by simp) (ψ q)).hasFDerivAt.comp q
        hψ.hasFDerivAt).congr_of_eventuallyEq hL.symm
      have h3 := L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp q
        ((contDiff_unitPair i).differentiable (by simp) q).hasFDerivAt
      exact congrArg (fun M : E3 →L[ℝ] Pairs => M v) (h2.unique h3)
    have h2 (μ : Fin 3) : L (edgeVector i q μ) =
        ∑ α, jacobian ψ q α μ • edgeVector j (ψ q) α := by
      show L (fderiv ℝ (unitPair i) q (EuclideanSpace.single μ 1)) = _
      rw [← h1]
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (fderiv ℝ ψ q _), map_sum]
      exact Finset.sum_congr rfl fun α _ => by
        rw [map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
        rfl
    refine Matrix.ext fun μ ν => ?_
    rw [Matrix.gram_apply, ← L.inner_map_map, h2, h2]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.gram_apply, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

end GaugeAnalysis.EmptyWebValue

end
