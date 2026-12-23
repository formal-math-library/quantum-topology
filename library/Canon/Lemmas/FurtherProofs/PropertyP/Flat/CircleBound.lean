/-
The deformation operator of a connection with a parallel unit, which is its holonomy along circles.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleHolonomy
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ParallelMap
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathMajorant

/-!
# A bound for connections with a parallel unit

Let the holonomy of a connection along the circles of a motion be a parallel function `n` with
values in the imaginary units.  The components of forms along `n` are forms for the connection zero.
Parallel transport along the circles changes the sign of the rest, so that it is bounded by its
derivative along the circles.  So a bound for the deformation operator of the connection zero gives
one for the connection, which does not depend on it.

## Main definitions

* `FurtherProofs.PropertyP.lineMap`, `FurtherProofs.PropertyP.offLine`: the two parts of a
  quaternion.
* `FurtherProofs.PropertyP.IsParallelUnit e q B O g n`: parallel units.
* `FurtherProofs.PropertyP.IsCircleMotion I e O p ℓ g Θ`: motions round circles.

## Main results

* `FurtherProofs.PropertyP.IsParallelUnit.integral_norm_sq_le`: the bound.
* `FurtherProofs.PropertyP.IsCircleMotion.integral_norm_sq_le`: the bound for flat connections.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- The component of a quaternion along `n`, as a multiple of `u`. -/
def lineMap (n u : ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (innerSL ℝ n).smulRight u

@[simp]
theorem lineMap_apply (n u v : ℍ[ℝ]) : lineMap n u v = ⟪n, v⟫ • u := rfl

/-- The part of an imaginary quaternion orthogonal to the imaginary unit `n`. -/
def offLine (n : ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ ℍ[ℝ] + ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] n n)

@[simp]
theorem offLine_apply (n v : ℍ[ℝ]) : offLine n v = (2⁻¹ : ℝ) • (v + n * v * n) := rfl

private theorem re_and_norm {n : ℍ[ℝ]} (hn : n * n = -1) : n.re = 0 ∧ ‖n‖ = 1 := by
  have h1 : ‖n‖ = 1 := by
    have h := congrArg norm hn
    rw [norm_mul, norm_neg, norm_one] at h
    nlinarith [norm_nonneg n]
  have h2 : star n = -n := by
    have h3 : star n * n = 1 := by
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h1]
      simp
    have h4 : n ≠ 0 := by
      rintro rfl
      simp at h1
    refine mul_right_cancel₀ h4 ?_
    rw [h3, neg_mul, hn, neg_neg]
  have h3 := congrArg QuaternionAlgebra.re h2
  simp at h3
  exact ⟨by linarith, h1⟩

theorem offLine_eq {n v : ℍ[ℝ]} (hn : n * n = -1) (hv : v.re = 0) :
    offLine n v = v - ⟪n, v⟫ • n := by
  have h0 := (re_and_norm hn).1
  have h1 : n * v = -(v * n) - (2 * ⟪n, v⟫) • 1 := by
    ext <;> simp [Quaternion.inner_def, h0, hv] <;> ring
  rw [offLine_apply, h1, sub_mul, neg_mul, mul_assoc, hn, mul_neg, mul_one, neg_neg, smul_mul_assoc,
    one_mul, mul_smul]
  module

/-- The two parts are orthogonal. -/
theorem norm_sq_eq_add {n u v : ℍ[ℝ]} (hn : n * n = -1) (hu : ‖u‖ = 1) (hv : v.re = 0) :
    ‖v‖ ^ 2 = ‖lineMap n u v‖ ^ 2 + ‖offLine n v‖ ^ 2 := by
  rw [offLine_eq hn hv, lineMap_apply, norm_smul, hu, mul_one, norm_sub_sq_real, norm_smul,
    (re_and_norm hn).2, mul_one, real_inner_smul_right, real_inner_comm n v,
    Real.norm_eq_abs, sq_abs]
  ring

/-- The two parts are not longer than the quaternion. -/
theorem add_le_norm_sq {n u : ℍ[ℝ]} (hn : n * n = -1) (hu : ‖u‖ = 1) (v : ℍ[ℝ]) :
    ‖lineMap n u v‖ ^ 2 + ‖offLine n v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have h0 := (re_and_norm hn).1
  have h1 : lineMap n u v = lineMap n u v.im := by
    have h2 : ⟪n, v⟫ = ⟪n, v.im⟫ := by
      simp [Quaternion.inner_def, h0]
      ring
    rw [lineMap_apply, lineMap_apply, h2]
  have h2 : offLine n v = offLine n v.im := by
    have h3 : ∀ c : ℝ, offLine n c = 0 := fun c => by
      rw [offLine_apply, ← Quaternion.coe_commutes, mul_assoc, hn]
      simp
    conv_lhs => rw [← v.re_add_im, map_add, h3, zero_add]
  rw [h1, h2, ← norm_sq_eq_add hn hu (by simp), sq, sq, ← Quaternion.normSq_eq_norm_mul_self,
    ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Quaternion.normSq_def']
  simp
  positivity

theorem contDiff_lineMap (u : ℍ[ℝ]) : ContDiff ℝ ∞ fun n => lineMap n u :=
  contDiff_clm_apply_iff.2 fun _ => (contDiff_id.inner ℝ contDiff_const).smul contDiff_const

theorem contDiff_offLine : ContDiff ℝ ∞ offLine :=
  contDiff_clm_apply_iff.2 fun v => by
    simp only [offLine_apply]
    fun_prop

section Motion

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [SFinite μ] {O : Set X} {Θ : ℝ → X → X} {F : X → ℝ}

/-- The mean along a motion which preserves the measure. -/
theorem lintegral_sq_mean_le (hO : IsOpen O)
    (hΘ : ContinuousOn (fun z : ℝ × X => Θ z.1 z.2) (univ ×ˢ O))
    (hΘμ : ∀ s, MeasurePreserving (Θ s) (μ.restrict O) (μ.restrict O)) (hF : Continuous F) :
    ∫⁻ x in O, ‖∫ s in (0 : ℝ)..1, F (Θ s x)‖ₑ ^ 2 ∂μ ≤ ∫⁻ x in O, ‖F x‖ₑ ^ 2 ∂μ := by
  classical
  have hOm := hO.measurableSet
  set ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hν : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  set U : ℝ × X → ℝ≥0∞ := (univ ×ˢ O).piecewise (fun z => ‖F (Θ z.1 z.2)‖ₑ) 0 with hU
  have hUm : Measurable U := ContinuousOn.measurable_piecewise
    ((hF.comp_continuousOn hΘ).enorm) continuousOn_const (MeasurableSet.univ.prod hOm)
  have hUO : ∀ s, ∀ x ∈ O, U (s, x) = ‖F (Θ s x)‖ₑ := fun s x hx =>
    piecewise_eq_of_mem _ _ _ ⟨mem_univ _, hx⟩
  have h1 := eLpNorm_lintegral_le (ν := ν) (μ := μ.restrict O) hUm (r := 2) (by norm_num)
  have h2 : ∀ {Y : Type _} [MeasurableSpace Y] (κ : Measure Y) (f : Y → ℝ≥0∞),
      eLpNorm f 2 κ ^ 2 = ∫⁻ y, f y ^ 2 ∂κ := fun κ f => by
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := κ) (f := f) (p := 2) two_ne_zero
    simpa using h
  have h3 := pow_le_pow_left₀ zero_le h1 2
  rw [h2, h2, lintegral_prod _ (hUm.pow_const 2).aemeasurable] at h3
  refine (setLIntegral_mono' hOm fun x hx => pow_le_pow_left₀ zero_le ?_ 2).trans (h3.trans_eq ?_)
  · rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact (enorm_integral_le_lintegral_enorm _).trans_eq
      (lintegral_congr fun s => (hUO s x hx).symm)
  · have h4 : ∀ s, ∫⁻ x in O, U (s, x) ^ 2 ∂μ = ∫⁻ x in O, ‖F x‖ₑ ^ 2 ∂μ := fun s => by
      rw [setLIntegral_congr_fun hOm fun x hx => by rw [hUO s x hx]]
      exact (hΘμ s).lintegral_comp (f := fun x => ‖F x‖ₑ ^ 2) (hF.enorm.measurable.pow_const 2)
    simp only [h4, lintegral_const, measure_univ, mul_one]

end Motion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {B : Fin 4 → M → ℍ[ℝ]} {w : M → FormSpace}
  {n : M → ℍ[ℝ]} {x : M} {O : Set M}

/-- The components along a parallel unit are parallel. -/
theorem frameDeriv_lineMap (hn : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) n x) {k : Fin 4}
    (h : covDeriv e B n k x = 0) (u v : ℍ[ℝ]) :
    frameDeriv e k (fun y => lineMap (n y) u v) x =
      lineMap (n x) u ⁅B k x, v⁆ - ⁅(0 : Fin 4 → M → ℍ[ℝ]) k x, lineMap (n x) u v⁆ := by
  have h1 := frameDeriv_clm_apply e k (((innerSL ℝ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ) v).smulRight u) hn
  have h2 : frameDeriv e k n x = -⁅B k x, n x⁆ := eq_neg_of_add_eq_zero_left h
  have h3 : (fun y => lineMap (n y) u v) = fun y =>
      ((innerSL ℝ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ) v).smulRight u (n y) := funext fun y => by
    rw [lineMap_apply, real_inner_comm]
    rfl
  have h4 : ∀ a : ℍ[ℝ], ⁅(0 : ℍ[ℝ]), a⁆ = 0 := fun a => by simp [Ring.lie_def]
  rw [h3, h1, h2, Pi.zero_apply, Pi.zero_apply, h4, sub_zero, lineMap_apply]
  refine congrArg (fun c : ℝ => c • u) ?_
  simp [Ring.lie_def, Quaternion.inner_def]
  ring

/-- The part orthogonal to a parallel unit is parallel. -/
theorem frameDeriv_offLine (hn : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) n x) {k : Fin 4}
    (h : covDeriv e B n k x = 0) (v : ℍ[ℝ]) :
    frameDeriv e k (fun y => offLine (n y) v) x =
      offLine (n x) ⁅B k x, v⁆ - ⁅B k x, offLine (n x) v⁆ := by
  have h2 : frameDeriv e k n x = -⁅B k x, n x⁆ := eq_neg_of_add_eq_zero_left h
  have h1 : frameDeriv e k (fun y => n y * v * n y) x =
      frameDeriv e k n x * v * n x + n x * v * frameDeriv e k n x := frameDeriv_fun_bilin e k
    (ContinuousLinearMap.mul ℝ ℍ[ℝ] ∘L (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip v) hn hn
  have h3 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => n y * v * n y) x :=
    (hn.mul mdifferentiableAt_const).mul hn
  have h4 : frameDeriv e k (fun y => offLine (n y) v) x =
      (2⁻¹ : ℝ) • (frameDeriv e k n x * v * n x + n x * v * frameDeriv e k n x) := by
    refine (frameDeriv_clm_apply e k ((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ])
      (mdifferentiableAt_const.add h3)).trans (congrArg _ ?_)
    refine (frameDeriv_fun_add e k mdifferentiableAt_const h3).trans ?_
    rw [frameDeriv_fun_const, zero_add]
    exact h1
  rw [h4, h2]
  simp only [offLine_apply, Ring.lie_def]
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub]
  congr 1
  noncomm_ring

/-- Linear maps of the coefficients which are smooth near the support of a form. -/
theorem contMDiff_mapForm {T : M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hO : IsOpen O)
    (hT : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ T O) (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w)
    (hwO : tsupport w ⊆ O) :
    ContMDiff I 𝓘(ℝ, FormSpace) ∞ (fun x => mapForm (T x) (w x)) ∧
      tsupport (fun x => mapForm (T x) (w x)) ⊆ tsupport w := by
  have h1 : tsupport (fun x => mapForm (T x) (w x)) ⊆ tsupport w :=
    closure_mono fun x hx h0 => hx (by simp [h0])
  refine ⟨contMDiff_of_tsupport fun x hx => ?_, h1⟩
  have h2 := (hT.contMDiffAt (hO.mem_nhds (hwO (h1 hx))))
  have h3 : ContMDiffAt I 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞ (fun x => mapForm (T x)) x :=
    ContDiff.comp_contMDiffAt (g := mapForm) isBoundedLinearMap_mapForm.contDiff h2
  exact h3.clm_apply (hw x)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {g : G} {p : Fin 4} {ℓ δ C : ℝ}
  {Θ : ℝ → M → M} {W : M → FormSpace →L[ℝ] FormSpace}

/-- On the set `O` the function `n` has values in the imaginary units, is parallel for the
connection `B`, and the group acts on it as on the quaternion `q g`. -/
structure IsParallelUnit (e : Fin 4 → (x : M) → TangentSpace I x) (q : G → ℍ[ℝ])
    (B : Fin 4 → M → ℍ[ℝ]) (O : Set M) (g : G) (n : M → ℍ[ℝ]) : Prop where
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ n O
  mul_self (x : M) (hx : x ∈ O) : n x * n x = -1
  covDeriv_eq_zero (x : M) (hx : x ∈ O) (i : Fin 4) : covDeriv e B n i x = 0
  smul (k : G) (ε : ℝ) (hk : q k * q g = ε • (q g * q k)) (x : M) (hx : x ∈ O) :
    n (k • x) = ε • (q k * n x * (q k)⁻¹)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The deformation operator is local. -/
theorem deformationAt_eq_zero (he : IsLocalFrameOn I E ∞ e univ) (hx : x ∉ tsupport w) :
    deformationAt he B w x = 0 := by
  simp [deformationAt, frameDeriv_eq_zero_of_notMem_tsupport _ _ hx,
    image_eq_zero_of_notMem_tsupport hx]

namespace IsParallelUnit

variable {he : IsLocalFrameOn I E ∞ e univ} (h : IsParallelUnit e q B O g n)
include h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The component of a twisted form along the unit. -/
theorem isCarried_lineMap (ht : IsTwist e q)
    (hg : (q g).re = 0) (hgG : ∀ k, ∃ ε : ℝ, q k * q g = ε • (q g * q k)) (hwO : tsupport w ⊆ O)
    (hw : IsCarried (twistForm q) imaginaryForms w) :
    IsCarried (twistForm q) imaginaryForms fun x => mapForm (lineMap (n x) (q g)) (w x) where
  mem x i := by simp [hg]
  smul k x := by
    by_cases hx : x ∈ O
    · obtain ⟨ε, hε⟩ := hgG k
      have hk : q k ≠ 0 := norm_ne_zero_iff.1 (by simp [ht.norm_eq_one])
      have h1 : ∀ a b : ℍ[ℝ], ⟪q k * a * (q k)⁻¹, q k * b * (q k)⁻¹⟫ = ⟪a, b⟫ := fun a b => by
        have h1 := inner_conj (u := (q k)⁻¹) (by simp [ht.norm_eq_one]) a b
        simpa using h1
      ext i : 1
      rw [hw.smul, h.smul k ε hε x hx, mapForm_apply, twistForm_apply, twistForm_apply,
        mapForm_apply, lineMap_apply, lineMap_apply, real_inner_smul_left, h1, mul_smul_comm, hε,
        smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_inv_cancel₀ hk, mul_one, mul_comm, mul_smul]
    · have h1 : w x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hwO h)
      rw [hw.smul, h1]
      simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The two parts of a form. -/
theorem norm_sq_eq (hg : ‖q g‖ = 1) (hwO : tsupport w ⊆ O) (hw : ∀ x, w x ∈ imaginaryForms)
    (x : M) : ‖w x‖ ^ 2 = ‖mapForm (lineMap (n x) (q g)) (w x)‖ ^ 2 +
      ‖mapForm (offLine (n x)) (w x)‖ ^ 2 := by
  by_cases hx : x ∈ O
  · rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => norm_sq_eq_add (h.mul_self x hx) hg (hw x i)
  · have h1 : w x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hwO h)
    simp [h1]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The operator on the two parts of a form. -/
theorem add_norm_sq_le (hg : ‖q g‖ = 1) (hO : IsOpen O) (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w)
    (hwO : tsupport w ⊆ O) (hW : ∀ x T a, W x (mapForm T a) = mapForm T (W x a)) (x : M) :
    ‖deformationAt he 0 (fun y => mapForm (lineMap (n y) (q g)) (w y)) x +
        W x (mapForm (lineMap (n x) (q g)) (w x))‖ ^ 2 +
      ‖deformationAt he B (fun y => mapForm (offLine (n y)) (w y)) x +
        W x (mapForm (offLine (n x)) (w x))‖ ^ 2 ≤ ‖deformationAt he B w x + W x (w x)‖ ^ 2 := by
  by_cases hx : x ∈ O
  · have hn : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) n x :=
      (h.contMDiffOn.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp)
    have hwd : MDifferentiableAt I 𝓘(ℝ, FormSpace) w x := hw.mdifferentiableAt (by simp)
    have h1 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (fun y => lineMap (n y) (q g)) x :=
      ((contDiff_lineMap (q g)).differentiable (by simp) (n x)).mdifferentiableAt.comp x hn
    have h2 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (fun y => offLine (n y)) x :=
      (contDiff_offLine.differentiable (by simp) (n x)).mdifferentiableAt.comp x hn
    rw [deformationAt_mapForm he h1 (fun k v => frameDeriv_lineMap hn (h.covDeriv_eq_zero x hx k)
        (q g) v) hwd, deformationAt_mapForm he h2 (fun k v => frameDeriv_offLine hn
        (h.covDeriv_eq_zero x hx k) v) hwd, hW, hW, ← map_add, ← map_add,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => add_le_norm_sq (h.mul_self x hx) hg _
  · have h0 : x ∉ tsupport w := fun h => hx (hwO h)
    have h1 : ∀ T : M → ℍ[ℝ] →L[ℝ] ℍ[ℝ], x ∉ tsupport fun y => mapForm (T y) (w y) := fun T h1 =>
      have h2 : Function.support (fun y => mapForm (T y) (w y)) ⊆ Function.support w :=
        fun y hy h2 => hy (by simp [h2])
      h0 (closure_mono h2 h1)
    rw [deformationAt_eq_zero he (h1 _), deformationAt_eq_zero he (h1 _),
      deformationAt_eq_zero he h0, image_eq_zero_of_notMem_tsupport h0]
    simp

/-- **The part orthogonal to the unit** is bounded by the operator. -/
theorem integral_norm_sq_offLine_le (hp : IsParallelField he p) (hO : IsOpen O)
    (hB : IsConnection I q B) (hF : ∀ x ∈ O, ∀ i, curvature he B p i x = 0)
    (hΘ : ContinuousOn (fun z : ℝ × M => Θ z.1 z.2) (univ ×ˢ O))
    (hΘμ : ∀ s, MeasurePreserving (Θ s) ((frameVolume e).restrict O) ((frameVolume e).restrict O))
    (hd : ∀ f : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f → (∀ x, f (g • x) = q g * f x * (q g)⁻¹) →
      ∀ x ∈ O, ‖f x - n x * f x * (n x)⁻¹‖ ≤ |ℓ| * ∫ s in (0 : ℝ)..1, ‖covDeriv e B f p (Θ s x)‖)
    (hW : Continuous W) (hδ : 0 ≤ δ) (hWδ : ∀ x ∈ O, ‖W x‖ ≤ δ) (hℓ : |ℓ| * δ ≤ 1)
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (hwc : HasCompactSupport w) (hwO : tsupport w ⊆ O)
    (hwG : ∀ x, w (g • x) = twistForm q g (w x)) (hwn : ∀ x, mapForm (offLine (n x)) (w x) = w x) :
    ∫ x, ‖w x‖ ^ 2 ∂frameVolume e ≤
      ℓ ^ 2 * ∫ x, ‖deformationAt he B w x + W x (w x)‖ ^ 2 ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hBs := fun i => (hB i).1
  have hw0 : ∀ x ∉ O, w x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hwO h)
  have hfs : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => w x i := fun i =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).contMDiff.comp hw
  have hcw : ∀ i, covDeriv e B (fun x => w x i) p = fun x => formCovDeriv e B w p x i := fun i =>
    funext fun x => (formCovDeriv_apply (hw.mdifferentiableAt (by simp)) p i).symm
  have hc : ∀ i, Continuous (covDeriv e B (fun x => w x i) p) := fun i => by
    rw [hcw]
    exact (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℍ[ℝ]) i).comp
      (contMDiff_formCovDeriv he hBs hw p).continuous
  have hci : ∀ i, HasCompactSupport (covDeriv e B (fun x => w x i) p) := fun i => by
    refine hwc.mono' fun x hx => by_contra fun hx' => hx ?_
    rw [hcw]
    simp [formCovDeriv, frameDeriv_eq_zero_of_notMem_tsupport _ _ hx',
      image_eq_zero_of_notMem_tsupport hx']
  have hF2 : ∀ i, Integrable (fun x => ‖covDeriv e B (fun x => w x i) p x‖ ^ 2) (frameVolume e) :=
    fun i => ((hc i).memLp_of_hasCompactSupport (hci i)).norm.integrable_sq
  have hf2 : ∀ i, Integrable (fun x => ‖w x i‖ ^ 2) (frameVolume e) := fun i =>
    ((hfs i).continuous.memLp_of_hasCompactSupport (hwc.mono fun x hx h0 => hx (by simp [h0]))
      ).norm.integrable_sq
  have key : ∀ i, 4 * ∫ x, ‖w x i‖ ^ 2 ∂frameVolume e ≤
      ℓ ^ 2 * ∫ x, ‖covDeriv e B (fun x => w x i) p x‖ ^ 2 ∂frameVolume e := fun i => by
    set F := fun x => ‖covDeriv e B (fun x => w x i) p x‖
    have h1 : ∀ x ∈ O, 2 * ‖w x i‖ ≤ |ℓ| * ∫ s in (0 : ℝ)..1, F (Θ s x) := fun x hx => by
      have h1 := hd _ (hfs i) (fun x => by rw [hwG]; rfl) x hx
      have h2 := congrArg (fun a : FormSpace => a i) (hwn x)
      have h3 : (n x)⁻¹ = -n x := inv_eq_of_mul_eq_one_right (by
        rw [mul_neg, h.mul_self x hx, neg_neg])
      have h4 : w x i - n x * w x i * (n x)⁻¹ = (2 : ℝ) • w x i := by
        rw [h3, mul_neg, sub_neg_eq_add]
        conv_rhs => rw [← h2]
        simp [smul_smul]
      rwa [h4, norm_smul, Real.norm_two] at h1
    have h2 := lintegral_sq_mean_le (μ := frameVolume e) hO hΘ hΘμ (hc i).norm
    have h3 : ∀ x ∉ O, ‖w x i‖ ^ 2 = 0 := fun x hx => by simp [hw0 x hx]
    have h4 : ∀ x ∉ O, F x ^ 2 = 0 := fun x hx => by
      have h4 : x ∉ tsupport w := fun h => hx (hwO h)
      have h5 : covDeriv e B (fun x => w x i) p x = 0 := by
        rw [hcw]
        simp [formCovDeriv, frameDeriv_eq_zero_of_notMem_tsupport _ _ h4,
          image_eq_zero_of_notMem_tsupport h4]
      simp [F, h5]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h3,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero h4, ← integral_const_mul,
      ← integral_const_mul, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal ((hf2 i).restrict.const_mul 4)
        (ae_of_all _ fun x => by positivity),
      ofReal_integral_eq_lintegral_ofReal ((hF2 i).restrict.const_mul _)
        (ae_of_all _ fun x => by positivity)]
    have h5 : ∀ y : ℝ, ENNReal.ofReal (ℓ ^ 2 * y ^ 2) = ENNReal.ofReal (ℓ ^ 2) * ‖y‖ₑ ^ 2 :=
        fun y => by
      rw [ENNReal.ofReal_mul (sq_nonneg ℓ), ← sq_abs y, ENNReal.ofReal_pow (abs_nonneg y),
        Real.enorm_eq_ofReal_abs]
    simp only [h5]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (mul_le_mul_right h2 _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hO.measurableSet fun x hx => ?_
    rw [← h5]
    refine ENNReal.ofReal_le_ofReal ?_
    have h6 := pow_le_pow_left₀ (by positivity) (h1 x hx) 2
    rw [mul_pow, mul_pow, sq_abs] at h6
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← integral_finsetSum _ fun i _ => hf2 i,
    ← integral_finsetSum _ fun i _ => hF2 i] at hsum
  simp only [← PiLp.norm_sq_eq_of_L2] at hsum
  have h1 := hp.integral_covDeriv_sq_le hBs (fun i => (hB i).2.1) hw hwc fun i x hx =>
    hF x (hwO hx) i
  have hD : Continuous (deformationAt he B w) :=
    (continuous_deformationAt (fun i => (hBs i).continuous) hw).1
  have hDc : HasCompactSupport (deformationAt he B w) :=
    hwc.mono' fun x hx => by_contra fun hx' => hx (deformationAt_eq_zero he hx')
  have hWw : Continuous fun x => W x (w x) := hW.clm_apply hw.continuous
  have hWc : HasCompactSupport fun x => W x (w x) := hwc.mono fun x hx h0 => hx (by simp [h0])
  have i1 : Integrable (fun x => ‖deformationAt he B w x‖ ^ 2) (frameVolume e) :=
    (hD.memLp_of_hasCompactSupport hDc).norm.integrable_sq
  have i2 : Integrable (fun x => ‖deformationAt he B w x + W x (w x)‖ ^ 2) (frameVolume e) :=
    ((hD.add hWw).memLp_of_hasCompactSupport (hDc.add hWc)).norm.integrable_sq
  have i3 : Integrable (fun x => ‖w x‖ ^ 2) (frameVolume e) :=
    (hw.continuous.memLp_of_hasCompactSupport hwc).norm.integrable_sq
  have h2 : ∫ x, ‖deformationAt he B w x‖ ^ 2 ∂frameVolume e ≤
      2 * ∫ x, ‖deformationAt he B w x + W x (w x)‖ ^ 2 ∂frameVolume e +
        2 * δ ^ 2 * ∫ x, ‖w x‖ ^ 2 ∂frameVolume e := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (i2.const_mul _) (i3.const_mul _)]
    refine integral_mono i1 ((i2.const_mul _).add (i3.const_mul _)) fun x => ?_
    have h3 : ‖W x (w x)‖ ≤ δ * ‖w x‖ := by
      by_cases hx : x ∈ O
      · exact ((W x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hWδ x hx) (norm_nonneg _))
      · simp [hw0 x hx]
    have h4 := norm_sub_le (deformationAt he B w x + W x (w x)) (W x (w x))
    rw [add_sub_cancel_right] at h4
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    show ‖deformationAt he B w x‖ ^ 2 ≤ 2 * ‖deformationAt he B w x + W x (w x)‖ ^ 2 +
      2 * δ ^ 2 * ‖w x‖ ^ 2
    nlinarith [sq_nonneg (‖deformationAt he B w x + W x (w x)‖ - ‖W x (w x)‖)]
  have h3 : ℓ ^ 2 * δ ^ 2 ≤ 1 := by
    have h3 := pow_le_pow_left₀ (by positivity) hℓ 2
    rwa [mul_pow, sq_abs, one_pow] at h3
  have h4 : 0 ≤ ∫ x, ‖w x‖ ^ 2 ∂frameVolume e := integral_nonneg fun x => sq_nonneg _
  have h5 := mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg ℓ)
  have h6 := mul_le_mul_of_nonneg_right h3 h4
  linarith

/-- **The bound for the operator of a connection with a parallel unit**: on the components along the
unit the operator is that of the connection zero, and the rest is bounded by the derivative along
the circles. -/
theorem integral_norm_sq_le (ht : IsTwist e q) (hp : IsParallelField he p) (hO : IsOpen O)
    (hg : (q g).re = 0) (hgG : ∀ k, ∃ ε : ℝ, q k * q g = ε • (q g * q k))
    (hB : IsConnection I q B) (hF : ∀ x ∈ O, ∀ i, curvature he B p i x = 0)
    (hΘ : ContinuousOn (fun z : ℝ × M => Θ z.1 z.2) (univ ×ˢ O))
    (hΘμ : ∀ s, MeasurePreserving (Θ s) ((frameVolume e).restrict O) ((frameVolume e).restrict O))
    (hd : ∀ f : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f → (∀ x, f (g • x) = q g * f x * (q g)⁻¹) →
      ∀ x ∈ O, ‖f x - n x * f x * (n x)⁻¹‖ ≤ |ℓ| * ∫ s in (0 : ℝ)..1, ‖covDeriv e B f p (Θ s x)‖)
    (hW : Continuous W) (hWT : ∀ x T a, W x (mapForm T a) = mapForm T (W x a)) (hδ : 0 ≤ δ)
    (hWδ : ∀ x ∈ O, ‖W x‖ ≤ δ) (hℓ : |ℓ| * δ ≤ 1)
    (hC : ∀ v, ContMDiff I 𝓘(ℝ, FormSpace) ∞ v → HasCompactSupport v → tsupport v ⊆ O →
      IsCarried (twistForm q) imaginaryForms v → ∫ x, ‖v x‖ ^ 2 ∂frameVolume e ≤
        C * ∫ x, ‖deformationAt he 0 v x + W x (v x)‖ ^ 2 ∂frameVolume e)
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (hwc : HasCompactSupport w) (hwO : tsupport w ⊆ O)
    (hwG : IsCarried (twistForm q) imaginaryForms w) :
    ∫ x, ‖w x‖ ^ 2 ∂frameVolume e ≤
      max C (ℓ ^ 2) * ∫ x, ‖deformationAt he B w x + W x (w x)‖ ^ 2 ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hw0 : ∀ x ∉ O, w x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hwO h)
  have hu := ht.norm_eq_one g
  -- the two parts
  obtain ⟨a1, a2⟩ := contMDiff_mapForm (T := fun x => lineMap (n x) (q g)) hO
    ((contDiff_lineMap (q g)).contMDiff.comp_contMDiffOn h.contMDiffOn) hw hwO
  obtain ⟨b1, b2⟩ := contMDiff_mapForm (T := fun x => offLine (n x)) hO
    (contDiff_offLine.contMDiff.comp_contMDiffOn h.contMDiffOn) hw hwO
  set w₁ := fun x => mapForm (lineMap (n x) (q g)) (w x)
  set w₂ := fun x => mapForm (offLine (n x)) (w x)
  have a3 : HasCompactSupport w₁ := hwc.of_isClosed_subset (isClosed_tsupport _) a2
  have b3 : HasCompactSupport w₂ := hwc.of_isClosed_subset (isClosed_tsupport _) b2
  have h1 := hC w₁ a1 a3 (a2.trans hwO) (h.isCarried_lineMap ht hg hgG hwO hwG)
  have h2 := h.integral_norm_sq_offLine_le hp hO hB hF hΘ hΘμ hd hW hδ hWδ hℓ b1 b3 (b2.trans hwO)
    (fun x => by
      by_cases hx : x ∈ O
      · have h1 := h.smul g 1 (one_smul ℝ _).symm x hx
        have h2 : (q g)⁻¹ * q g = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.1 (by simp [hu]))
        ext i : 1
        show offLine (n (g • x)) (w (g • x) i) = q g * offLine (n x) (w x i) * (q g)⁻¹
        rw [h1, hwG.smul, one_smul, offLine_apply, offLine_apply, twistForm_apply, mul_smul_comm,
          smul_mul_assoc, mul_add, add_mul]
        refine congrArg (fun a : ℍ[ℝ] => (2⁻¹ : ℝ) • (q g * w x i * (q g)⁻¹ + a)) ?_
        calc _ = q g * n x * ((q g)⁻¹ * q g) * w x i * ((q g)⁻¹ * q g) * n x * (q g)⁻¹ := by
              noncomm_ring
          _ = _ := by
              rw [h2]
              noncomm_ring
      · simp [w₂, hwG.smul, hw0 x hx]) fun x => by
      by_cases hx : x ∈ O
      · ext i : 1
        show offLine (n x) (offLine (n x) (w x i)) = offLine (n x) (w x i)
        have h1 : n x * (n x * w x i * n x) * n x = w x i := by
          calc _ = (n x * n x) * w x i * (n x * n x) := by noncomm_ring
            _ = _ := by simp [h.mul_self x hx]
        simp only [offLine_apply, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h1]
        module
      · simp [w₂, hw0 x hx]
  have int1 : ∀ {v : M → FormSpace}, ContMDiff I 𝓘(ℝ, FormSpace) ∞ v → HasCompactSupport v →
      Integrable (fun x => ‖v x‖ ^ 2) (frameVolume e) := fun hv hvc =>
    (hv.continuous.memLp_of_hasCompactSupport hvc).norm.integrable_sq
  have int2 : ∀ {A : Fin 4 → M → ℍ[ℝ]} {v : M → FormSpace}, (∀ i, Continuous (A i)) →
      ContMDiff I 𝓘(ℝ, FormSpace) ∞ v → HasCompactSupport v →
      Integrable (fun x => ‖deformationAt he A v x + W x (v x)‖ ^ 2) (frameVolume e) :=
    fun hA hv hvc => (((continuous_deformationAt hA hv).1.add
      (hW.clm_apply hv.continuous)).memLp_of_hasCompactSupport (HasCompactSupport.add
        (hvc.mono' fun x hx => by_contra fun hx' => hx (deformationAt_eq_zero he hx'))
        (hvc.mono fun x hx h0 => hx (by simp [h0])))).norm.integrable_sq
  have hBc := fun i => (hB i).1.continuous
  have h3 : ∫ x, ‖w x‖ ^ 2 ∂frameVolume e =
      ∫ x, ‖w₁ x‖ ^ 2 ∂frameVolume e + ∫ x, ‖w₂ x‖ ^ 2 ∂frameVolume e := by
    rw [← integral_add (int1 a1 a3) (int1 b1 b3)]
    exact integral_congr_ae (ae_of_all _ fun x => h.norm_sq_eq hu hwO hwG.mem x)
  have h4 : ∫ x, ‖deformationAt he 0 w₁ x + W x (w₁ x)‖ ^ 2 ∂frameVolume e +
      ∫ x, ‖deformationAt he B w₂ x + W x (w₂ x)‖ ^ 2 ∂frameVolume e ≤
        ∫ x, ‖deformationAt he B w x + W x (w x)‖ ^ 2 ∂frameVolume e := by
    have i0 := int2 (A := 0) (fun i => continuous_const) a1 a3
    rw [← integral_add i0 (int2 hBc b1 b3)]
    exact integral_mono (i0.add (int2 hBc b1 b3))
      (int2 hBc hw hwc) fun x => h.add_norm_sq_le hu hO hw hwO hWT x
  rw [h3]
  have h5 : 0 ≤ ∫ x, ‖deformationAt he 0 w₁ x + W x (w₁ x)‖ ^ 2 ∂frameVolume e :=
    integral_nonneg fun x => sq_nonneg _
  have h6 : 0 ≤ ∫ x, ‖deformationAt he B w₂ x + W x (w₂ x)‖ ^ 2 ∂frameVolume e :=
    integral_nonneg fun x => sq_nonneg _
  calc _ ≤ _ := add_le_add (h1.trans (mul_le_mul_of_nonneg_right (le_max_left C (ℓ ^ 2)) h5))
        (h2.trans (mul_le_mul_of_nonneg_right (le_max_right C (ℓ ^ 2)) h6))
    _ ≤ _ := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left h4 (le_max_of_le_right (sq_nonneg ℓ))

end IsParallelUnit

variable (I) in
/-- The motion `Θ` of the set `O` preserves the volume, commutes with the group and moves every
point along the field `p` with speed `ℓ`, and `Θ 1` is the action of `g`. -/
structure IsCircleMotion (e : Fin 4 → (x : M) → TangentSpace I x) (O : Set M) (p : Fin 4) (ℓ : ℝ)
    (g : G) (Θ : ℝ → M → M) : Prop where
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => Θ z.1 z.2) (univ ×ˢ O)
  mem (s : ℝ) (x : M) (hx : x ∈ O) : Θ s x ∈ O
  zero (x : M) (hx : x ∈ O) : Θ 0 x = x
  one (x : M) (hx : x ∈ O) : Θ 1 x = g • x
  smul (k : G) (s : ℝ) (x : M) (hx : x ∈ O) : Θ s (k • x) = k • Θ s x
  mfderiv_eq (s : ℝ) (x : M) (hx : x ∈ O) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s => Θ s x) s (1 : ℝ) = ℓ • e p (Θ s x)
  measurePreserving (s : ℝ) :
    MeasurePreserving (Θ s) ((frameVolume e).restrict O) ((frameVolume e).restrict O)

/-- **The bound for flat connections** on a set with circles which end in an odd element. -/
theorem IsCircleMotion.integral_norm_sq_le (h : IsCircleMotion I e O p ℓ g Θ)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (hp : IsParallelField he p)
    (hO : IsOpen O) (hOc : IsPreconnected O) (hOG : ∀ k : G, ∀ x ∈ O, k • x ∈ O) {g' : G}
    (hg : q g' * q g = -(q g * q g')) (hgG : ∀ k, ∃ ε : ℝ, q k * q g = ε • (q g * q k))
    (hB : IsConnection I q B) (hF : ∀ x ∈ O, ∀ i j, curvature he B i j x = 0)
    (hW : Continuous W) (hWT : ∀ x T a, W x (mapForm T a) = mapForm T (W x a)) (hδ : 0 ≤ δ)
    (hWδ : ∀ x ∈ O, ‖W x‖ ≤ δ) (hℓ : |ℓ| * δ ≤ 1)
    (hC : ∀ v, ContMDiff I 𝓘(ℝ, FormSpace) ∞ v → HasCompactSupport v → tsupport v ⊆ O →
      IsCarried (twistForm q) imaginaryForms v → ∫ x, ‖v x‖ ^ 2 ∂frameVolume e ≤
        C * ∫ x, ‖deformationAt he 0 v x + W x (v x)‖ ^ 2 ∂frameVolume e)
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (hwc : HasCompactSupport w) (hwO : tsupport w ⊆ O)
    (hwG : IsCarried (twistForm q) imaginaryForms w) :
    ∫ x, ‖w x‖ ^ 2 ∂frameVolume e ≤
      max C (ℓ ^ 2) * ∫ x, ‖deformationAt he B w x + W x (w x)‖ ^ 2 ∂frameVolume e := by
  obtain ⟨n, h1, h2, h3, h4, h5⟩ := exists_parallel_of_motion he ht hO hOc hOG h.contMDiffOn h.mem
    h.zero h.one h.smul h.mfderiv_eq hg hB hF
  have hn : IsParallelUnit e q B O g n := ⟨h1, h2, h3, h4⟩
  refine hn.integral_norm_sq_le ht hp hO ?_ hgG hB (fun x hx i => hF x hx p i)
    h.contMDiffOn.continuousOn h.measurePreserving h5 hW hWT hδ hWδ hℓ hC hw hwc hwO hwG
  have h6 : (q g).re = -(q g).re := by
    have h6 : q g' * q g * (q g')⁻¹ = -q g := by
      rw [hg, neg_mul, mul_assoc, mul_inv_cancel₀ (ht.ne_zero g'), mul_one]
    rw [← Quaternion.re_neg, ← h6, re_mul_comm, ← mul_assoc, inv_mul_cancel₀ (ht.ne_zero g'),
      one_mul]
  linarith

end FurtherProofs.PropertyP
