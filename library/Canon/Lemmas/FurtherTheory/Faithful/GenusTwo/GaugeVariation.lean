/-
Infinitesimal changes of gauge for a variation of the representation.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.HiggsForm
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Forms
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.SmoothFamily
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Kernel
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Singular

/-!
# Infinitesimal changes of gauge

A variation of a unitary representation of the surface group comes from infinitesimal changes of
gauge on the half-plane.  A family of twisted holomorphic forms over the parameters pairs with them
to a one-form on the parameter space.  Its exterior derivative is the integral of a density in which
the forms enter through their covariant derivatives, for any choice of the changes of gauge.

## Main definition

* `FurtherTheory.Faithful.IsGaugeVariation`: infinitesimal changes of gauge for a variation.

## Main result

* `FurtherTheory.Faithful.fderiv_higgsPairing_sub`: the exterior derivative of the pairing.
-/

open Complex LowDimensionalTopology.TwistedHodge MeasureTheory QuantumRep.SUn Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ} {n : ℕ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {F : P → Γ →* Matrix.specialUnitaryGroup (Fin n) ℂ} {q₀ u v : P}

/-- `p` is an infinitesimal change of gauge for the variation of the representations `F` in the
direction `v`. -/
structure IsGaugeVariation (ι : Γ →* SL(2, ℝ)) (F : P → Γ →* Matrix.specialUnitaryGroup (Fin n) ℂ)
    (q v : P) (p : ℂ → Matrix (Fin n) (Fin n) ℂ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ p upperHalfPlaneSet
  apply_moebius : ∀ γ, ∀ z ∈ upperHalfPlaneSet, p (moebius (ι γ) z) * (F q γ).1 =
    fderiv ℝ (fun q => (F q γ).1) q v + (F q γ).1 * p z

/-- The trace commutes with `∂̄`. -/
theorem dzbar_matrixTrace {f : ℂ → Matrix (Fin n) (Fin n) ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dzbar (fun y => (f y).trace) z = (dzbar f z).trace :=
  (dz_clm (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin n) ℂ ℂ)) hf).2

/-- **Stokes' theorem** for the trace of a form of weight two times an equivariant matrix. -/
theorem IsCutoff.integral_trace_dzbar_mul (h : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    {ρ : Γ →* Matrix.specialUnitaryGroup (Fin n) ℂ} {W C : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hW : ContDiffOn ℝ ∞ W upperHalfPlaneSet) (hC : ContDiffOn ℝ ∞ C upperHalfPlaneSet)
    (hWρ : ∀ γ, ∀ z ∈ upperHalfPlaneSet, W (moebius (ι γ) z) * (ρ γ).1 =
      automorphyFactor (ι γ) z ^ 2 • ((ρ γ).1 * W z))
    (hCρ : ∀ γ, ∀ z ∈ upperHalfPlaneSet, C (moebius (ι γ) z) * (ρ γ).1 = (ρ γ).1 * C z) :
    ∫ z, χ z • (dzbar W z * C z + W z * dzbar C z).trace = 0 := by
  have hd : ∀ {f : ℂ → Matrix (Fin n) (Fin n) ℂ}, ContDiffOn ℝ ∞ f upperHalfPlaneSet →
      ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℝ f z := fun hf z hz =>
    (hf.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hz)).differentiableAt (by simp)
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_))
    (hχ.integral_dzbar_eq_zero h (a := fun z => (W z * C z).trace) ?_ fun γ z hz => ?_)
  · by_cases hz : z ∈ upperHalfPlaneSet
    · have h1 := hd hW z hz
      have h2 := hd hC z hz
      rw [dzbar_matrixTrace (f := fun z => W z * C z) (h1.mul h2), (dz_mul h1 h2).2]
    · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)]
  · exact ((LinearMap.toContinuousLinearMap
      (Matrix.traceLinearMap (Fin n) ℂ ℂ)).restrictScalars ℝ).contDiff.comp_contDiffOn
        ((hW.mul hC).of_le (by norm_num))
  · have h1 := automorphyFactor_ne_zero (ι γ) hz
    have h2 : (ρ γ).1 * star (ρ γ).1 = 1 :=
      Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 (ρ γ).2).1
    have h2' : star (ρ γ).1 * (ρ γ).1 = 1 :=
      Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 (ρ γ).2).1
    have h3 : C (moebius (ι γ) z) = (ρ γ).1 * C z * star (ρ γ).1 := by
      rw [← hCρ γ z hz, mul_assoc, h2, mul_one]
    rw [h3, ← mul_assoc, ← mul_assoc, hWρ γ z hz, deriv_moebius_eq _ hz, Matrix.trace_mul_comm,
      smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, mul_assoc, ← mul_assoc (star _), h2',
      one_mul, smul_eq_mul, mul_comm (_ ^ 2), mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 h1),
      mul_one]

/-- The derivative of a family of forms `b` in the direction `v`, corrected by the infinitesimal
change of gauge `p`. -/
def gaugeDeriv (b : P → ℂ → Matrix (Fin n) (Fin n) ℂ) (q v : P) (p : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fderiv ℝ (fun q => b q z) q v - (p z * b q z - b q z * p z)

/-- The density of the exterior derivative of the pairing with infinitesimal changes of gauge. -/
def gaugeDensity (b : P → ℂ → Matrix (Fin n) (Fin n) ℂ) (q u v : P)
    (p p' : ℂ → Matrix (Fin n) (Fin n) ℂ) (z : ℂ) : ℂ :=
  (gaugeDeriv b q u p z * dzbar p' z - gaugeDeriv b q v p' z * dzbar p z).trace

section Family

variable {U : Set P} {b : P → ℂ → Matrix (Fin n) (Fin n) ℂ}
  {p p' r : ℂ → Matrix (Fin n) (Fin n) ℂ}
  (hF : ∀ γ, ContDiffAt ℝ ∞ (fun q => (F q γ).1) q₀) (hU : IsOpen U) (hq₀ : q₀ ∈ U)
  (hb : ContDiffOn ℝ ∞ (Function.uncurry b) (U ×ˢ upperHalfPlaneSet))
  (hbd : ∀ q ∈ U, DifferentiableOn ℂ (b q) upperHalfPlaneSet)
  (hbγ : ∀ q ∈ U, ∀ γ, ∀ z ∈ upperHalfPlaneSet, b q (moebius (ι γ) z) =
    automorphyFactor (ι γ) z ^ 2 • ((F q γ).1 * b q z * star (F q γ).1))

include hU hq₀ hb

/-- The corrected derivative is smooth. -/
theorem contDiffOn_gaugeDeriv (hp : ContDiffOn ℝ ∞ p upperHalfPlaneSet) :
    ContDiffOn ℝ ∞ (gaugeDeriv b q₀ v p) upperHalfPlaneSet := fun z hz => by
  have h1 := hb.contDiffAt ((hU.prod isOpen_upperHalfPlaneSet).mem_nhds (mk_mem_prod hq₀ hz))
  have h2 : ContDiffAt ℝ ∞ (b q₀) z := h1.comp (f := fun z : ℂ => (q₀, z)) z (by fun_prop)
  have h3 := hp.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  exact ((contDiffAt_fderiv_param h1 v).sub ((h3.mul h2).sub (h2.mul h3))).contDiffWithinAt

include hbd

/-- The `∂̄` of the corrected derivative. -/
theorem dzbar_gaugeDeriv (hp : ContDiffOn ℝ ∞ p upperHalfPlaneSet) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    dzbar (gaugeDeriv b q₀ v p) z = -(dzbar p z * b q₀ z - b q₀ z * dzbar p z) := by
  have h1 := hb.contDiffAt ((hU.prod isOpen_upperHalfPlaneSet).mem_nhds (mk_mem_prod hq₀ hz))
  have hH := isOpen_upperHalfPlaneSet.mem_nhds hz
  have h2 : DifferentiableAt ℂ (b q₀) z := (hbd q₀ hq₀).differentiableAt hH
  have h2' := h2.restrictScalars ℝ
  have h3 := (hp.contDiffAt hH).differentiableAt (by simp)
  have h4 : dzbar (fun x => fderiv ℝ (fun q => b q x) q₀ v) z = 0 := by
    refine ((fderiv_dz_comm h1 v).2.symm).trans ?_
    have h5 : (fun q => dzbar (b q) z) =ᶠ[𝓝 q₀] fun _ => 0 :=
      eventually_of_mem (hU.mem_nhds hq₀) fun q hq =>
        dzbar_eq_zero_of_differentiableAt ((hbd q hq).differentiableAt hH)
    rw [show (fun q => dzbar (fun x => Function.uncurry b (q, x)) z) = fun q => dzbar (b q) z from
      rfl, h5.fderiv_eq]
    simp
  have h5 : DifferentiableAt ℝ (fun x => fderiv ℝ (fun q => b q x) q₀ v) z :=
    (contDiffAt_fderiv_param h1 v).differentiableAt (by simp)
  have h6 : DifferentiableAt ℝ (fun x => p x * b q₀ x) z := h3.mul h2'
  have h7 : DifferentiableAt ℝ (fun x => b q₀ x * p x) z := h2'.mul h3
  refine (dzbar_sub h5 (h6.sub h7)).trans ?_
  rw [h4, show ((fun x => p x * b q₀ x) - fun x => b q₀ x * p x) =
    fun x => p x * b q₀ x - b q₀ x * p x from rfl, dzbar_sub h6 h7, (dz_mul h3 h2').2,
    (dz_mul h2' h3).2, dzbar_eq_zero_of_differentiableAt h2]
  simp

omit hbd

include hF hbγ

/-- The corrected derivative is a form of weight two. -/
theorem IsGaugeVariation.gaugeDeriv_moebius (hp : IsGaugeVariation ι F q₀ v p) (γ : Γ) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : gaugeDeriv b q₀ v p (moebius (ι γ) z) * (F q₀ γ).1 =
      automorphyFactor (ι γ) z ^ 2 • ((F q₀ γ).1 * gaugeDeriv b q₀ v p z) := by
  have hz' := moebius_mem (ι γ) hz
  have hd : ∀ {z}, z ∈ upperHalfPlaneSet → DifferentiableAt ℝ (fun q => b q z) q₀ := fun {z} hz =>
    ((hb.contDiffAt ((hU.prod isOpen_upperHalfPlaneSet).mem_nhds (mk_mem_prod hq₀ hz))).comp
      (f := fun q : P => (q, z)) q₀ (by fun_prop)).differentiableAt (by simp)
  have hG := (hF γ).differentiableAt (by simp)
  have hG' : DifferentiableAt ℝ (fun q => (F q γ).1 * b q z) q₀ := hG.mul (hd hz)
  have hlaw : ∀ q ∈ U, b q (moebius (ι γ) z) * (F q γ).1 =
      automorphyFactor (ι γ) z ^ 2 • ((F q γ).1 * b q z) := fun q hq => by
    rw [hbγ q hq γ z hz, smul_mul_assoc, mul_assoc, Matrix.mem_unitaryGroup_iff'.1
      (Matrix.mem_specialUnitaryGroup_iff.1 (F q γ).2).1, mul_one]
  have h0 : (fun q => b q (moebius (ι γ) z) * (F q γ).1) =ᶠ[𝓝 q₀]
      fun q => automorphyFactor (ι γ) z ^ 2 • ((F q γ).1 * b q z) :=
    eventually_of_mem (hU.mem_nhds hq₀) hlaw
  have h1 := congrArg (fun L : P →L[ℝ] Matrix (Fin n) (Fin n) ℂ => L v) h0.fderiv_eq
  rw [fderiv_fun_mul' (hd hz') hG, fderiv_fun_const_smul hG',
    fderiv_fun_mul' hG (hd hz)] at h1
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, op_smul_eq_mul] at h1
  have h2 := hp.apply_moebius γ z hz
  have h3 := eq_sub_of_add_eq' h1
  have h4 := hlaw q₀ hq₀
  rw [gaugeDeriv, sub_mul, sub_mul, mul_assoc (p _), mul_assoc (b q₀ _), h4, h2, h3, mul_add,
    ← mul_assoc (b q₀ _), h4, mul_smul_comm, ← mul_assoc (p _), h2]
  simp only [gaugeDeriv, smul_mul_assoc, mul_sub, smul_sub, smul_add, add_mul, mul_assoc]
  abel

include hbd

/-- Another infinitesimal change of gauge for the first direction gives the same integral. -/
theorem IsGaugeVariation.integral_gaugeDensity (h : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    (hp : IsGaugeVariation ι F q₀ u p) (hr : IsGaugeVariation ι F q₀ u r)
    (hp' : IsGaugeVariation ι F q₀ v p') :
    ∫ z, χ z • gaugeDensity b q₀ u v p p' z = ∫ z, χ z • gaugeDensity b q₀ u v r p' z := by
  have hW := contDiffOn_gaugeDeriv (v := v) hU hq₀ hb hp'.contDiffOn
  have hC : ContDiffOn ℝ ∞ (fun z => p z - r z) upperHalfPlaneSet :=
    hp.contDiffOn.sub hr.contDiffOn
  have key := hχ.integral_trace_dzbar_mul h hW hC
    (fun γ z hz => hp'.gaugeDeriv_moebius hF hU hq₀ hb hbγ γ hz) fun γ z hz => by
      rw [sub_mul, hp.apply_moebius γ z hz, hr.apply_moebius γ z hz, mul_sub]
      abel
  have hc : ∀ {p}, IsGaugeVariation ι F q₀ u p →
      ContinuousOn (gaugeDensity b q₀ u v p p') upperHalfPlaneSet := fun {p} hp =>
    (LinearMap.toContinuousLinearMap
      (Matrix.traceLinearMap (Fin n) ℂ ℂ)).continuous.comp_continuousOn
        (((contDiffOn_gaugeDeriv hU hq₀ hb hp.contDiffOn).continuousOn.mul
          (continuousOn_dz isOpen_upperHalfPlaneSet (hp'.contDiffOn.of_le (by norm_num))).2).sub
            (hW.continuousOn.mul
              (continuousOn_dz isOpen_upperHalfPlaneSet (hp.contDiffOn.of_le (by norm_num))).2))
  rw [← sub_eq_zero, ← integral_sub (integrable_cutoff hχ (hc hp)) (integrable_cutoff hχ (hc hr)),
    ← neg_eq_zero, ← integral_neg, ← key]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ upperHalfPlaneSet
  · have hd : ∀ {p}, IsGaugeVariation ι F q₀ u p → DifferentiableAt ℝ p z := fun hp =>
      (hp.contDiffOn.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hz)).differentiableAt (by simp)
    simp only
    rw [← smul_sub, ← smul_neg, dzbar_gaugeDeriv hU hq₀ hb hbd hp'.contDiffOn hz,
      dzbar_sub (hd hp) (hd hr)]
    congr 1
    simp only [gaugeDensity, gaugeDeriv, sub_mul, mul_sub, neg_mul, Matrix.trace_sub,
      Matrix.trace_add, Matrix.trace_neg]
    linear_combination -Matrix.trace_mul_cycle (b q₀ z) (dzbar p' z) (p z) -
      Matrix.trace_mul_cycle (b q₀ z) (p z) (dzbar p' z) +
      Matrix.trace_mul_cycle (b q₀ z) (dzbar p' z) (r z) +
      Matrix.trace_mul_cycle (b q₀ z) (r z) (dzbar p' z)
  · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)]

end Family

/-- The derivative of a pairing under the integral. -/
theorem fderiv_higgsPairing [FiniteDimensional ℝ P] (hχ : IsCutoff ι χ) {U : Set P} (hU : IsOpen U)
    (hq₀ : q₀ ∈ U) {b p : P → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hb : ContDiffOn ℝ ∞ (Function.uncurry b) (U ×ˢ upperHalfPlaneSet))
    (hp : ContDiffOn ℝ ∞ (Function.uncurry p) (U ×ˢ upperHalfPlaneSet)) (v : P) :
    fderiv ℝ (fun q => higgsPairing χ (b q) (p q)) q₀ v =
      (π : ℂ)⁻¹ * ∫ z, χ z • (b q₀ z * dzbar (fun z => fderiv ℝ (fun q => p q z) q₀ v) z +
        fderiv ℝ (fun q => b q z) q₀ v * dzbar (p q₀) z).trace := by
  have hUH := hU.prod isOpen_upperHalfPlaneSet
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
    (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin n) ℂ ℂ)).restrictScalars ℝ
  have hdp := (contDiffOn_dz_param hU hp).2
  have hf : ContDiffOn ℝ ∞ (fun y : P × ℂ => (b y.1 y.2 * dzbar (p y.1) y.2).trace)
      (U ×ˢ upperHalfPlaneSet) := L.contDiff.comp_contDiffOn (hb.mul hdp)
  have h1 := cderiv_integral hχ hU hf hq₀ (v, 0)
  have h2 : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (f : P → V),
      cderiv (v, 0) f q₀ = fderiv ℝ f q₀ v := fun f => by simp [cderiv]
  rw [h2] at h1
  have h3 : DifferentiableAt ℝ (fun q => ∫ z, χ z • (b q z * dzbar (p q) z).trace) q₀ :=
    ((contDiffOn_integral_cutoff hχ hU hf).contDiffAt (hU.mem_nhds hq₀)).differentiableAt (by simp)
  have h4 := congrArg (fun L : P →L[ℝ] ℂ => L v) (fderiv_const_mul h3 (π : ℂ)⁻¹)
  refine h4.trans ?_
  rw [_root_.smul_apply, smul_eq_mul, h1]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ upperHalfPlaneSet
  · have hm := hUH.mem_nhds (mk_mem_prod hq₀ hz)
    have e1 : DifferentiableAt ℝ (fun q => b q z) q₀ := ((hb.contDiffAt hm).comp
      (f := fun q : P => (q, z)) q₀ (by fun_prop)).differentiableAt (by simp)
    have e2 : DifferentiableAt ℝ (fun q => dzbar (p q) z) q₀ := ((hdp.contDiffAt hm).comp
      (f := fun q : P => (q, z)) q₀ (by fun_prop)).differentiableAt (by simp)
    simp only
    rw [cderiv_paramVector ((hf.contDiffAt hm).differentiableAt (by simp)), h2]
    have e3 := (L.hasFDerivAt.comp q₀ (e1.hasFDerivAt.mul' e2.hasFDerivAt)).fderiv
    refine congrArg (χ z • ·) ((congrArg (fun L : P →L[ℝ] ℂ => L v) e3).trans ?_)
    have e4 := (fderiv_dz_comm (hp.contDiffAt hm) v).2
    refine congrArg (Matrix.trace (n := Fin n) (R := ℂ)) ?_
    refine Eq.trans ?_ (congrArg (b q₀ z * · + fderiv ℝ (fun q => b q z) q₀ v * dzbar (p q₀) z) e4)
    simp [Function.uncurry]
  · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)]

/-- The derivative of the equation of a family of infinitesimal changes of gauge. -/
theorem fderiv_isGaugeVariation {γ : Γ} (hF : ContDiffAt ℝ ∞ (fun q => (F q γ).1) q₀) {U : Set P}
    (hU : IsOpen U) (hq₀ : q₀ ∈ U) {p : P → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hp : ContDiffOn ℝ ∞ (Function.uncurry p) (U ×ˢ upperHalfPlaneSet))
    (hpF : ∀ q ∈ U, IsGaugeVariation ι F q v (p q)) (u : P) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    p q₀ (moebius (ι γ) z) * fderiv ℝ (fun q => (F q γ).1) q₀ u +
        fderiv ℝ (fun q => p q (moebius (ι γ) z)) q₀ u * (F q₀ γ).1 =
      fderiv ℝ (fderiv ℝ fun q => (F q γ).1) q₀ u v +
        ((F q₀ γ).1 * fderiv ℝ (fun q => p q z) q₀ u +
          fderiv ℝ (fun q => (F q γ).1) q₀ u * p q₀ z) := by
  have hd : ∀ {z}, z ∈ upperHalfPlaneSet → DifferentiableAt ℝ (fun q => p q z) q₀ := fun {z} hz =>
    ((hp.contDiffAt ((hU.prod isOpen_upperHalfPlaneSet).mem_nhds (mk_mem_prod hq₀ hz))).comp
      (f := fun q : P => (q, z)) q₀ (by fun_prop)).differentiableAt (by simp)
  have hG := hF.differentiableAt (by simp)
  have hG2 : DifferentiableAt ℝ (fderiv ℝ fun q => (F q γ).1) q₀ :=
    (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h0 : (fun q => p q (moebius (ι γ) z) * (F q γ).1) =ᶠ[𝓝 q₀]
      fun q => fderiv ℝ (fun q => (F q γ).1) q v + (F q γ).1 * p q z :=
    eventually_of_mem (hU.mem_nhds hq₀) fun q hq => (hpF q hq).apply_moebius γ z hz
  have h1 := ((hd (moebius_mem (ι γ) hz)).hasFDerivAt.mul' hG.hasFDerivAt).congr_of_eventuallyEq
    h0.symm
  have h2 := (hG2.hasFDerivAt.clm_apply (hasFDerivAt_const v q₀)).add
    (hG.hasFDerivAt.mul' (hd hz).hasFDerivAt)
  simpa using congrArg (fun L : P →L[ℝ] Matrix (Fin n) (Fin n) ℂ => L u) (h1.unique h2)

/-- **The exterior derivative of the pairing** of a family of twisted holomorphic forms with the
variations of the representation. -/
theorem fderiv_higgsPairing_sub [FiniteDimensional ℝ P] (h : IsProperCocompact ι)
    (hχ : IsCutoff ι χ) (hF : ∀ γ, ContDiffAt ℝ ∞ (fun q => (F q γ).1) q₀) {U : Set P}
    (hU : IsOpen U) (hq₀ : q₀ ∈ U) {b p p' : P → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hb : ContDiffOn ℝ ∞ (Function.uncurry b) (U ×ˢ upperHalfPlaneSet))
    (hbd : ∀ q ∈ U, DifferentiableOn ℂ (b q) upperHalfPlaneSet)
    (hbγ : ∀ q ∈ U, ∀ γ, ∀ z ∈ upperHalfPlaneSet, b q (moebius (ι γ) z) =
      automorphyFactor (ι γ) z ^ 2 • ((F q γ).1 * b q z * star (F q γ).1))
    (hp : ContDiffOn ℝ ∞ (Function.uncurry p) (U ×ˢ upperHalfPlaneSet))
    (hpF : ∀ q ∈ U, IsGaugeVariation ι F q u (p q))
    (hp' : ContDiffOn ℝ ∞ (Function.uncurry p') (U ×ˢ upperHalfPlaneSet))
    (hpF' : ∀ q ∈ U, IsGaugeVariation ι F q v (p' q)) {r r' : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hr : IsGaugeVariation ι F q₀ u r) (hr' : IsGaugeVariation ι F q₀ v r') :
    fderiv ℝ (fun q => higgsPairing χ (b q) (p' q)) q₀ u -
        fderiv ℝ (fun q => higgsPairing χ (b q) (p q)) q₀ v =
      (π : ℂ)⁻¹ * ∫ z, χ z •
        ((fderiv ℝ (fun q => b q z) q₀ u - (r z * b q₀ z - b q₀ z * r z)) * dzbar r' z -
          (fderiv ℝ (fun q => b q z) q₀ v -
            (r' z * b q₀ z - b q₀ z * r' z)) * dzbar r z).trace := by
  have hUH := hU.prod isOpen_upperHalfPlaneSet
  have hslice : ∀ {f : P → ℂ → Matrix (Fin n) (Fin n) ℂ},
      ContDiffOn ℝ ∞ (Function.uncurry f) (U ×ˢ upperHalfPlaneSet) → ∀ v,
        ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fun q => f q z) q₀ v) upperHalfPlaneSet :=
    fun hf v z hz => (contDiffAt_fderiv_param (hf.contDiffAt
      (hUH.mem_nhds (mk_mem_prod hq₀ hz))) v).contDiffWithinAt
  have hb₀ : ContDiffOn ℝ ∞ (b q₀) upperHalfPlaneSet :=
    hb.comp (f := fun z : ℂ => (q₀, z)) (by fun_prop) fun z hz => mk_mem_prod hq₀ hz
  have hP := hpF q₀ hq₀
  have hP' := hpF' q₀ hq₀
  have hswap : ∀ p p' : ℂ → Matrix (Fin n) (Fin n) ℂ,
      ∫ z, χ z • gaugeDensity b q₀ u v p p' z = -∫ z, χ z • gaugeDensity b q₀ v u p' p z :=
    fun p p' => by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [gaugeDensity]
      rw [← smul_neg, ← Matrix.trace_neg, neg_sub]
  have h3 : ∫ z, χ z • gaugeDensity b q₀ u v (p q₀) (p' q₀) z =
      ∫ z, χ z • gaugeDensity b q₀ u v r r' z := by
    rw [hP.integral_gaugeDensity hF hU hq₀ hb hbd hbγ h hχ hr hP', hswap,
      hP'.integral_gaugeDensity hF hU hq₀ hb hbd hbγ h hχ hr' hr, ← hswap]
  -- the exact term
  let C : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z => fderiv ℝ (fun q => p' q z) q₀ u -
    fderiv ℝ (fun q => p q z) q₀ v - (p q₀ z * p' q₀ z - p' q₀ z * p q₀ z)
  have hC : ContDiffOn ℝ ∞ C upperHalfPlaneSet := ((hslice hp' u).sub (hslice hp v)).sub
    ((hP.contDiffOn.mul hP'.contDiffOn).sub (hP'.contDiffOn.mul hP.contDiffOn))
  have key := hχ.integral_trace_dzbar_mul h (ρ := F q₀) hb₀ hC (fun γ z hz => by
    rw [hbγ q₀ hq₀ γ z hz, smul_mul_assoc, mul_assoc, Matrix.mem_unitaryGroup_iff'.1
      (Matrix.mem_specialUnitaryGroup_iff.1 (F q₀ γ).2).1, mul_one]) fun γ z hz => by
    have e1 := eq_sub_of_add_eq' (fderiv_isGaugeVariation (hF γ) hU hq₀ hp' hpF' u hz)
    have e2 := eq_sub_of_add_eq' (fderiv_isGaugeVariation (hF γ) hU hq₀ hp hpF v hz)
    have e3 := (((hF γ).of_le (by norm_cast) : ContDiffAt ℝ 2 _ _).isSymmSndFDerivAt
      (by simp)).eq u v
    have e4 := hP.apply_moebius γ z hz
    have e5 := hP'.apply_moebius γ z hz
    simp only [C]
    rw [sub_mul, sub_mul, sub_mul, e1, e2, e3, mul_assoc (p q₀ _), mul_assoc (p' q₀ _), e4, e5,
      mul_add, mul_add, ← mul_assoc (p q₀ _), ← mul_assoc (p' q₀ _), e4, e5]
    simp only [mul_sub, add_mul, mul_assoc]
    abel
  have hdz : ∀ {f : ℂ → Matrix (Fin n) (Fin n) ℂ}, ContDiffOn ℝ ∞ f upperHalfPlaneSet →
      ContinuousOn (dzbar f) upperHalfPlaneSet := fun hf =>
    (continuousOn_dz isOpen_upperHalfPlaneSet (hf.of_le (by norm_num))).2
  have htr : ∀ {f : ℂ → Matrix (Fin n) (Fin n) ℂ}, ContinuousOn f upperHalfPlaneSet →
      Integrable fun z => χ z • (f z).trace := fun hf => integrable_cutoff hχ
    ((LinearMap.toContinuousLinearMap
      (Matrix.traceLinearMap (Fin n) ℂ ℂ)).continuous.comp_continuousOn hf)
  have i1 : ∀ {f : ℂ → Matrix (Fin n) (Fin n) ℂ} {p : P → ℂ → Matrix (Fin n) (Fin n) ℂ} (u : P),
      ContDiffOn ℝ ∞ (Function.uncurry p) (U ×ˢ upperHalfPlaneSet) →
      ContDiffOn ℝ ∞ f upperHalfPlaneSet →
        Integrable fun z => χ z • (b q₀ z * dzbar (fun z => fderiv ℝ (fun q => p q z) q₀ u) z +
          fderiv ℝ (fun q => b q z) q₀ u * dzbar f z).trace := fun u hp hf =>
    htr ((hb₀.continuousOn.mul (hdz (hslice hp u))).add ((hslice hb u).continuousOn.mul (hdz hf)))
  have i2 : Integrable fun z => χ z • gaugeDensity b q₀ u v (p q₀) (p' q₀) z :=
    htr (((contDiffOn_gaugeDeriv hU hq₀ hb hP.contDiffOn).continuousOn.mul
      (hdz hP'.contDiffOn)).sub ((contDiffOn_gaugeDeriv hU hq₀ hb
        hP'.contDiffOn).continuousOn.mul (hdz hP.contDiffOn)))
  rw [fderiv_higgsPairing hχ hU hq₀ hb hp' u, fderiv_higgsPairing hχ hU hq₀ hb hp v, ← mul_sub]
  refine congrArg ((π : ℂ)⁻¹ * ·) (Eq.trans ?_ h3)
  rw [← integral_sub' (i1 u hp' hP'.contDiffOn) (i1 v hp hP.contDiffOn), ← sub_eq_zero,
    ← integral_sub' ((i1 u hp' hP'.contDiffOn).sub (i1 v hp hP.contDiffOn)) i2, ← key]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ upperHalfPlaneSet
  · have hH := isOpen_upperHalfPlaneSet.mem_nhds hz
    have hd : ∀ {f : ℂ → Matrix (Fin n) (Fin n) ℂ}, ContDiffOn ℝ ∞ f upperHalfPlaneSet →
        DifferentiableAt ℝ f z := fun hf => (hf.contDiffAt hH).differentiableAt (by simp)
    have d1 := hd hP.contDiffOn
    have d2 := hd hP'.contDiffOn
    have d3 : DifferentiableAt ℝ (fun z => p q₀ z * p' q₀ z) z := d1.mul d2
    have d4 : DifferentiableAt ℝ (fun z => p' q₀ z * p q₀ z) z := d2.mul d1
    have d5 := hd (hslice hp' u)
    have d6 := hd (hslice hp v)
    have e1 : dzbar C z = dzbar (fun z => fderiv ℝ (fun q => p' q z) q₀ u) z -
        dzbar (fun z => fderiv ℝ (fun q => p q z) q₀ v) z -
          ((dzbar (p q₀) z * p' q₀ z + p q₀ z * dzbar (p' q₀) z) -
            (dzbar (p' q₀) z * p q₀ z + p' q₀ z * dzbar (p q₀) z)) := by
      rw [← (dz_mul d1 d2).2, ← (dz_mul d2 d1).2, ← dzbar_sub d3 d4, ← dzbar_sub d5 d6]
      exact dzbar_sub (d5.sub d6) (d3.sub d4)
    simp only [Pi.sub_apply]
    rw [← smul_sub, ← smul_sub, e1, dzbar_eq_zero_of_differentiableAt
      ((hbd q₀ hq₀).differentiableAt hH)]
    congr 1
    simp only [gaugeDensity, gaugeDeriv, sub_mul, mul_sub, mul_add, zero_mul, zero_add,
      Matrix.trace_sub, Matrix.trace_add, ← mul_assoc]
    linear_combination -Matrix.trace_mul_cycle (b q₀ z) (dzbar (p' q₀) z) (p q₀ z) +
      Matrix.trace_mul_cycle (b q₀ z) (dzbar (p q₀) z) (p' q₀ z)
  · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)]

end FurtherTheory.Faithful
