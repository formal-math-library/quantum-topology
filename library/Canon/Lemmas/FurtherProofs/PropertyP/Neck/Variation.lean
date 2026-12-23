/-
Infinitesimal changes of critical points on the product of a circle and a surface of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.ParallelPart
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.PeriodForm
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.NeckTerm

/-!
# Infinitesimal changes of critical points

Let a one-form solve the linearised equation at a critical point.  The factor of its part along a
parallel function is a real form whose exterior derivative is given by its periods on the loops, so
its periods vanish.

## Main definitions

* `FurtherProofs.PropertyP.factorAlong n a`: the factor.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.integral_along_eq_zero`: its periods vanish.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold MeasureTheory FurtherProofs.PropertyP.Local

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

/-- The real part of a product with an imaginary quaternion depends only on the imaginary part. -/
theorem re_im_mul {v : ℍ[ℝ]} (hv : v.re = 0) (X : ℍ[ℝ]) : (X.im * v).re = (X * v).re := by
  conv_rhs => rw [← X.re_add_im, add_mul, Quaternion.re_add, Quaternion.coe_mul_eq_smul,
    Quaternion.re_smul, hv, smul_zero, zero_add]

section Factor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {A a : ι → M → ℍ[ℝ]} {n : M → ℍ[ℝ]}

/-- Minus the factor of the part of the one-form `a` along the function `n`, as a form with real
values. -/
def factorAlong (n : M → ℍ[ℝ]) (a : ι → M → ℍ[ℝ]) (i : ι) (x : M) : ℍ[ℝ] :=
  (a i x * n x).re • 1

theorem IsParallelFunction.contMDiff_factorAlong (hn : IsParallelFunction e A n)
    (ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) (i : ι) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (factorAlong n a i) :=
  (realPart.contMDiff.comp (contDiff_mul.comp_contMDiff ((ha i).prodMk_space hn.contMDiff))).smul
    contMDiff_const

/-- The exterior derivative of the factor. -/
theorem IsParallelFunction.curvature_factorAlong [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [Fintype ι] (he : IsLocalFrameOn I E ∞ e univ) (hn : IsParallelFunction e A n)
    (ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) (i j : ι) (x : M) :
    curvature he (factorAlong n a) i j x = (covExtDeriv he A a i j x * n x).re • 1 := by
  have h1 : ∀ i j, frameDeriv e i (factorAlong n a j) x =
      ((frameDeriv e i (a j) x + ⁅A i x, a j x⁆) * n x).re • (1 : ℍ[ℝ]) := fun i j => by
    rw [← hn.frameDeriv_re_form ha]
    exact frameDeriv_clm_apply e i (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℍ[ℝ]))
      (f := fun y => (a j y * n y).re) ((realPart.contMDiff.comp (contDiff_mul.comp_contMDiff
        ((ha j).prodMk_space hn.contMDiff))).mdifferentiable (n := ∞) (by simp) x)
  have h2 : ∑ k, structureFunction he i j k x • factorAlong n a k x =
      ((∑ k, structureFunction he i j k x • a k x) * n x).re • (1 : ℍ[ℝ]) := by
    rw [Finset.sum_mul, ← realPart_apply, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [factorAlong, realPart_apply, smul_mul_assoc, Quaternion.re_smul, smul_smul, smul_eq_mul]
  have h3 : ⁅factorAlong n a i x, factorAlong n a j x⁆ = 0 := by
    rw [factorAlong, factorAlong, Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm,
      mul_comm (a i x * n x).re, sub_self]
  rw [curvature, extDeriv, h1, h1, h2, h3, add_zero, covExtDeriv, extDeriv]
  simp only [sub_mul, add_mul, Quaternion.re_sub, Quaternion.re_add]
  module

end Factor

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {G : Type*} [Group G] [MulAction G N] {d d' : Fin 3 → G} {up low : ℝ × ℂ → N}
  {e : Fin 3 → (x : N) → TangentSpace I x} {q : G → ℍ[ℝ]} {κ : Fin 2 → ℝ → ℝ → ℝ}
  {he : IsLocalFrameOn I E ∞ e univ} {A a : Fin 3 → N → ℍ[ℝ]} {n : N → ℍ[ℝ]} {ε : G → ℝ}
  {s : Fin 3 → ℤˣ} {g g' : ℝ × ℂ → ℍ[ℝ]} {x : ℝ × ℂ} {k : Fin 2}

/-- The holonomy round a loop on the ends of which a frame differs by a sign. -/
theorem IsGlobalFrame.loopTransport_eq {q h : Fin 3 → ℍ[ℝ]} {α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]}
    (hg : IsGlobalFrame q α h g) (hα : IsSheetConnection q α) {v : ℝ × ℂ}
    (hx : ∀ r : ℝ, x + r • v ∈ sheet) {p : ℍ[ℝ]} (hp : p = 1 ∨ p = -1) {σ : ℤˣ}
    (hv : g (x + v) = p * g x * ((σ : ℤ) • p⁻¹)) :
    loopTransport α v x = (((σ : ℤ) : ℝ) : ℍ[ℝ]) := by
  have h1 := loopTransport_mul hα.isConnectionOn isOpen_sheet hg.isFrameAlong hx
  have hx' : x ∈ sheet := by simpa using hx 0
  have h2 : g (x + v) = (((σ : ℤ) : ℝ) : ℍ[ℝ]) * g x := by
    rw [hv, Quaternion.coe_mul_eq_smul, Int.cast_smul_eq_zsmul]
    rcases hp with rfl | rfl <;>
      simp only [inv_neg, inv_one, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, neg_neg]
  exact mul_right_cancel₀ (norm_ne_zero_iff.1 (by simp [hg.isFrameAlong.norm_eq_one x hx']))
    (h1.trans h2)

/-- The sign of the holonomies round the loops of a family. -/
def loopSign (s : Fin 3 → ℤˣ) (k : Fin 2) : ℝ := ((s (![1, 0] k) : ℤ) : ℝ)

theorem abs_loopSign (s : Fin 3 → ℤˣ) (k : Fin 2) : |loopSign s k| = 1 := by
  rcases Int.units_eq_one_or (s (![1, 0] k)) with h | h <;> simp [loopSign, h]

theorem loopSign_ne_zero (s : Fin 3 → ℤˣ) (k : Fin 2) : loopSign s k ≠ 0 :=
  abs_pos.1 (by rw [abs_loopSign]; exact one_pos)

variable [T2Space N] [Finite G]
  (hN : IsFramedNeck I e q d d' up low) {hκ : IsLoopProfile κ}

namespace IsFramedNeck

/-- The periods of the factor of the part along a function. -/
theorem period_factorAlong (hx : x ∈ loopPart k) :
    loopPeriod (formPullback he up (factorAlong n a)) k x = (∫ r in (0 : ℝ)..1,
      ((hN.layer he hκ k).along a (up x) r * n ((hN.layer he hκ k).flow r (up x))).re) • 1 := by
  rw [loopPeriod, segmentIntegral, ← intervalIntegral.integral_smul_const]
  refine intervalIntegral.integral_congr fun r _ => (hN.along_up (hκ := hκ) hx r).symm.trans ?_
  simp only [LoopLayer.along, factorAlong, smul_mul_assoc, Quaternion.re_smul, smul_smul,
    smul_eq_mul]

/-- The integrals round the loops of a layer vanish if those near the centre do. -/
theorem integral_along_eq_zero_of_loopPeriod (hn : IsParallelLine e A q ε n)
    (ha : IsConnection I q a)
    (hP : ∀ x ∈ loopStrip k, loopPeriod (formPullback he up (factorAlong n a)) k x = 0) {y : N}
    (hy : y ∈ (hN.layer he hκ k).region) : ∫ r in (0 : ℝ)..1,
      ((hN.layer he hκ k).along a y r * n ((hN.layer he hκ k).flow r y)).re = 0 := by
  have : Nonempty N := ⟨y⟩
  set J : N → ℝ := fun y => ∫ r in (0 : ℝ)..1,
    ((hN.layer he hκ k).along a y r * n ((hN.layer he hκ k).flow r y)).re with hJ
  have hJg : ∀ (g : G) {y : N}, y ∈ (hN.layer he hκ k).region → J (g • y) = ε g * J y :=
    fun g y hy => by
      rw [hJ, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      rw [LoopLayer.along, LoopLayer.along, (hN.layer he hκ k).flow_smul g r hy, smul_mul_assoc,
        smul_mul_assoc, Quaternion.re_smul, Quaternion.re_smul, hn.re_mul_smul hN.isTwist ha,
        smul_eq_mul, smul_eq_mul, mul_left_comm]
  obtain ⟨g, x, hx, rfl⟩ := hy
  set x' := x + latticeVector 0 (-⌊x.2.re⌋) (-⌊x.2.im⌋) with hx'
  have hx1 : x' ∈ loopPart k := add_latticeVector_mem_loopPart hx _ _ _
  have hx2 : x = x' + latticeVector 0 ⌊x.2.re⌋ ⌊x.2.im⌋ := by
    rw [hx', add_assoc, ← latticeVector_add]
    simp [latticeVector_eq]
  have hx3 : x' ∈ loopStrip k := by
    have h2 := fract_mem_Ioo fun m => (by norm_num : (1 : ℝ) / 8 < 1 / 5).trans (hx m)
    have h3 : loopPosition k x'.2 = Int.fract (loopPosition k x.2) := by
      fin_cases k <;> simp [hx', loopPosition, latticeVector, Int.fract, sub_eq_add_neg]
    rwa [← h3] at h2
  have h2 := hP x' hx3
  rw [hN.period_factorAlong (hκ := hκ) hx1, smul_eq_zero_iff_left one_ne_zero] at h2
  show J (g • up x) = 0
  have hr : ∀ {x}, x ∈ loopPart k → up x ∈ (hN.layer he hκ k).region := fun {x} hx =>
    ⟨1, x, hx, one_smul _ _⟩
  rw [hJg g (hr hx), hx2, hN.isSheet_up.add_latticeVector (loopStrip_subset k hx3),
    hJg _ (hr hx1), show J (up x') = 0 from h2, mul_zero, mul_zero]

variable [BoundarylessManifold I N]

section Loops

variable (hA : IsConnection I q A) (h : IsNeckFrame he q d d' up low A s g g')
include hA h

/-- The holonomies round the loops of a critical point are signs. -/
theorem holonomy_eq_loopSign (hx : x ∈ loopPart k) :
    (hN.layer he hκ k).holonomy A (up x) = (loopSign s k : ℍ[ℝ]) := by
  have hs : ∀ r : ℝ, x + r • sheetBasis (loopDirection k) ∈ sheet := fun r =>
    widePlane_subset (loopPart_subset (add_mem_loopPart hx r))
  have hx' : x ∈ sheet := widePlane_subset (loopPart_subset hx)
  have hα := hN.isSheet_up.isSheetConnection (he := he) hN.isTwist hA
  rw [hN.holonomy_up hx]
  fin_cases k
  exacts [h.up.loopTransport_eq hα hs hN.up_I (h.up.add_I x hx'),
    h.up.loopTransport_eq hα hs hN.up_one (h.up.add_one x hx')]

theorem holonomy_eq_loopSign_of_mem {y : N} (hy : y ∈ (hN.layer he hκ k).region) :
    (hN.layer he hκ k).holonomy A y = (loopSign s k : ℍ[ℝ]) := by
  obtain ⟨g, x, hx, rfl⟩ := hy
  have hx' : up x ∈ (hN.layer he hκ k).region := ⟨1, x, hx, one_smul _ _⟩
  rw [LoopLayer.holonomy_smul_point hN.isTwist.ne_zero hA hx', hN.holonomy_eq_loopSign hA h hx,
    Quaternion.mul_coe_eq_smul, smul_mul_assoc, mul_inv_cancel₀ (hN.isTwist.ne_zero g),
    ← Quaternion.coe_mul_eq_smul, mul_one]

variable (hn : IsParallelLine e A q ε n)
include hN hn

/-- A parallel function does not change its sign round the loops. -/
theorem sign_loop_eq_one (hκ : IsLoopProfile κ) (k : Fin 2) : ε (d (loopDirection k)) = 1 := by
  obtain ⟨x, hx⟩ : ∃ x, x ∈ loopPart k := ⟨(0, ⟨1 / 2, 1 / 2⟩), fun m => by
    fin_cases k <;>
      exact lt_abs_sub_intCast_of_lt (by norm_num [loopPosition]) (by norm_num [loopPosition]) m⟩
  have hx' : up x ∈ (hN.layer he hκ k).region := ⟨1, x, hx, one_smul _ _⟩
  have h1 := (LoopLayer.isImaginaryPath_along hA hx').mul_transport
    (LoopLayer.hasDerivAt_parallel hn.isParallelFunction hx') 1
  have h2 : transport ((hN.layer he hκ k).along A (up x)) 1 = (loopSign s k : ℍ[ℝ]) :=
    hN.holonomy_eq_loopSign hA h hx
  have h3 : up (x + sheetBasis (loopDirection k)) = d (loopDirection k) • up x := by
    have hs := widePlane_subset (loopPart_subset hx)
    fin_cases k
    exacts [hN.isSheet_up.add_I x hs, hN.isSheet_up.add_one x hs]
  rw [h2, (hN.layer he hκ k).flow_zero hx', hN.flow_up hx, one_smul, h3, hn.smul_eq,
    Quaternion.mul_coe_eq_smul, Quaternion.coe_mul_eq_smul] at h1
  have h4 := smul_right_injective ℍ[ℝ] (loopSign_ne_zero s k) h1
  have h5 : ∀ {p v : ℍ[ℝ]}, p = 1 ∨ p = -1 → p * v * p⁻¹ = v := fun {p v} hp => by
    rcases hp with rfl | rfl <;> simp
  rw [h5 (hN.eq_one_or k)] at h4
  exact smul_left_injective ℝ (norm_ne_zero_iff.1 (by simp [hn.norm_eq_one (up x)]))
    (h4.trans (one_smul ℝ _).symm)

variable (ha : IsConnection I q a)
include ha

/-- The derivative of the gradient of a layer, in the direction of a parallel function. -/
theorem re_termDeriv_mul (hx : x ∈ sheet) (i : Fin 3) :
    ((hN.layer he hκ k).termDeriv A a i (up x) * n (up x)).re • (1 : ℍ[ℝ]) =
      if i = loopDirection k then -(profileWeight κ k x * loopSign s k) •
        loopPeriod (formPullback he up (factorAlong n a)) k x else 0 := by
  have h1 : (hN.layer he hκ k).termDeriv A a i (up x) = if i = loopDirection k then
      profileWeight κ k x • ((hN.layer he hκ k).holonomyDeriv A a (up x)).im else 0 :=
    ite_congr rfl (fun _ => by rw [hN.weight_up hx]) fun _ => rfl
  rw [h1]
  split_ifs with hi
  · by_cases hx' : x ∈ loopPart k
    · have hm : up x ∈ (hN.layer he hκ k).region := ⟨1, x, hx', one_smul _ _⟩
      rw [smul_mul_assoc, Quaternion.re_smul, re_im_mul (hn.re_eq_zero _),
        LoopLayer.re_holonomyDeriv_mul hA ha hm hn.isParallelFunction
          (hN.holonomy_eq_loopSign hA h hx'), hN.period_factorAlong (hκ := hκ) hx', smul_smul,
        smul_eq_mul]
      congr 1
      ring
    · rw [profileWeight_eq_zero hκ hx']
      simp
  · simp

end Loops

section Equation

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  (hA : IsConnection I q A) (h : IsNeckFrame he q d d' up low A s g g')
  (hn : IsParallelLine e A q ε n) (ha : IsConnection I q a)
  (h₁ : ∀ i x, covExtDeriv he A a (i + 1) (i + 2) x + (hN.term he hκ).deriv A a i x = 0)
include hA h hn ha h₁

/-- The exterior derivative of the factor of a solution of the linearised equation. -/
theorem formCurvature_factorAlong (hx : x ∈ sheet) (i : Fin 3) :
    formCurvature (formPullback he up (factorAlong n a)) x (sheetBasis (i + 1))
      (sheetBasis (i + 2)) = ∑ k, if i = loopDirection k then
        (profileWeight κ k x * loopSign s k) • loopPeriod (formPullback he up (factorAlong n a)) k x
          else 0 := by
  have ha' := fun i => (ha i).1
  have hf := hn.isParallelFunction.contMDiff_factorAlong ha'
  have h2 : ∀ i, curvature he (factorAlong n a) (i + 1) (i + 2) (up x) =
      ∑ k, if i = loopDirection k then (profileWeight κ k x * loopSign s k) •
        loopPeriod (formPullback he up (factorAlong n a)) k x else 0 := fun i => by
    have h3 : (hN.term he hκ).deriv A a i (up x) = (hN.layer he hκ 0).termDeriv A a i (up x) +
      (hN.layer he hκ 1).termDeriv A a i (up x) := rfl
    have h4 := h₁ i (up x)
    rw [hn.isParallelFunction.curvature_factorAlong he ha', eq_neg_of_add_eq_zero_left h4, h3,
      neg_mul, add_mul, Quaternion.re_neg, Quaternion.re_add, neg_smul, add_smul,
      hN.re_termDeriv_mul hA h hn ha hx, hN.re_termDeriv_mul hA h hn ha hx, Fin.sum_univ_two]
    split_ifs <;> module
  by_cases hx' : x.2 ∈ widePlane
  · rw [formCurvature_eq_curvature isOpen_sheet hN.isSheet_up.contMDiffOn hf hx
      (hN.mfderiv_eq _ x hx') (hN.mfderiv_eq _ x hx'), h2]
  · have h1 : ∀ k, profileWeight κ k x = 0 := fun k =>
      profileWeight_eq_zero hκ fun h => hx' (loopPart_subset h)
    simp only [h1, zero_mul, zero_smul, ite_self, Finset.sum_const_zero] at h2 ⊢
    rw [curvature_formPullback isOpen_sheet hN.isSheet_up.contMDiffOn hf hx]
    simp [curvature_eq_zero_of_cyclic h2]

/-- The sign of a parallel function in the direction of the time. -/
theorem isPeriodForm : IsPeriodForm (fun k t r => (![1, -1] k * loopSign s k) * κ k t r) (ε (d 0))
    (formPullback he up (factorAlong n a)) := by
  have ha' := fun i => (ha i).1
  have hf := hn.isParallelFunction.contMDiff_factorAlong ha'
  have hT : ∀ (g : G) (i : Fin 3) (y : N), factorAlong n a i (g • y) =
      (ε g • LinearMap.id : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) (factorAlong n a i y) := fun g i y => by
    rw [factorAlong, hn.re_mul_smul hN.isTwist ha, mul_smul]
    rfl
  have hr : ∀ x v, ∃ r : ℝ, formPullback he up (factorAlong n a) x v = r • 1 := fun x v => by
    simp only [formPullback_apply, factorAlong, smul_smul, ← Finset.sum_smul]
    exact ⟨_, rfl⟩
  have hc : ∀ x v w, fderiv ℝ (formPullback he up (factorAlong n a)) x v w -
      fderiv ℝ (formPullback he up (factorAlong n a)) x w v =
        formCurvature (formPullback he up (factorAlong n a)) x v w := fun x v w => by
    obtain ⟨r, h1⟩ := hr x v
    obtain ⟨r', h2⟩ := hr x w
    rw [formCurvature, h1, h2, Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm r,
      sub_self, add_zero]
  have hF := fun {x} hx i => hN.formCurvature_factorAlong hA h hn ha h₁ (x := x) hx i
  refine ⟨contDiffOn_formPullback isOpen_sheet hN.isSheet_up.contMDiffOn hf, fun x hx =>
    ContinuousLinearMap.ext fun v => hN.isSheet_up.formPullback_add hN.isTwist
      (fun _ => add_time_mem_sheet.2) hN.isSheet_up.add_time (hT (d 0)) hx v,
    fun k x hx => ContinuousLinearMap.ext fun v => ?_, fun x hx => ?_, fun k x hx => ?_⟩
  · have h1 := hN.sign_loop_eq_one hA h hn hκ k
    have h2 : (∀ x ∈ sheet, x + sheetBasis (loopDirection k) ∈ sheet) ∧
        ∀ x ∈ sheet, up (x + sheetBasis (loopDirection k)) = d (loopDirection k) • up x := by
      fin_cases k
      exacts [⟨fun _ => add_I_mem_sheet.2, hN.isSheet_up.add_I⟩,
        ⟨fun _ => add_one_mem_sheet.2, hN.isSheet_up.add_one⟩]
    refine (hN.isSheet_up.formPullback_add hN.isTwist h2.1 h2.2 (hT _) hx v).trans ?_
    rw [h1, one_smul]
    rfl
  · rw [← sub_eq_zero, hc]
    refine (hF hx 0).trans ?_
    simp [loopDirection]
  · rw [hc]
    fin_cases k
    · rw [formCurvature_swap]
      refine (congrArg Neg.neg (hF hx 1)).trans ?_
      simp [loopDirection, profileWeight, mul_comm]
    · refine (hF hx 2).trans ?_
      simp [loopDirection, profileWeight, mul_comm]

/-- **The integrals round the loops vanish.** -/
theorem integral_along_eq_zero (hκ' : IsSmallProfile κ) {y : N}
    (hy : y ∈ (hN.layer he hκ k).region) : ∫ r in (0 : ℝ)..1,
      ((hN.layer he hκ k).along a y r * n ((hN.layer he hκ k).flow r y)).re = 0 :=
  have : Nonempty N := ⟨y⟩
  hN.integral_along_eq_zero_of_loopPeriod hn ha (fun _ hx =>
    (hN.isPeriodForm hA h hn ha h₁).period_eq_zero (hκ.const_mul _) (hκ'.const_mul fun k => by
      rw [abs_mul, abs_loopSign]
      fin_cases k <;> simp) (mul_self_eq_one_iff.1 (hn.sq_eq_one hN.isTwist (d 0))) hx) hy

/-- The connections on the line in the direction of the part along a parallel function are critical
points. -/
theorem isCritical_add_partAlong (hκ' : IsSmallProfile κ) (hA' : (hN.term he hκ).IsCritical A)
    (r : ℝ) : (hN.term he hκ).IsCritical (A + r • partAlong n a) := by
  have hJ := fun k y hy => hN.integral_along_eq_zero hA h hn ha h₁ hκ' (k := k) (y := y) hy
  have : Nonempty N := ⟨up 0⟩
  refine ⟨(hA.line (hn.isConnection_partAlong hN.isTwist ha)).isConnection r, fun i y => ?_⟩
  have h2 : ∀ k, ((hN.layer he hκ k).termDeriv A a i y * n y).re = 0 := fun k => by
    rw [LoopLayer.termDeriv]
    split_ifs
    · by_cases hy : y ∈ (hN.layer he hκ k).region
      · rw [smul_mul_assoc, Quaternion.re_smul, re_im_mul (hn.re_eq_zero _),
          LoopLayer.re_holonomyDeriv_mul hA ha hy hn.isParallelFunction
            (hN.holonomy_eq_loopSign_of_mem hA h hy), hJ k y hy, mul_zero, neg_zero, smul_zero]
      · rw [LoopLayer.weight_eq_zero _ hy, zero_smul, zero_mul, Quaternion.re_zero]
    · rw [zero_mul, Quaternion.re_zero]
  have h3 : ∀ k, (hN.layer he hκ k).term (A + r • partAlong n a) i y =
      (hN.layer he hκ k).term A i y := fun k => by
    by_cases hy : y ∈ (hN.layer he hκ k).region
    · rw [LoopLayer.term, LoopLayer.holonomy_add_partAlong hA ha hy hn (hJ k y hy)]
      rfl
    · rw [LoopLayer.term, LoopLayer.term, LoopLayer.weight_eq_zero _ hy, zero_smul, zero_smul]
  have h4 : (hN.term he hκ).toFun (A + r • partAlong n a) i y = (hN.term he hκ).toFun A i y :=
    congrArg₂ (· + ·) (h3 0) (h3 1)
  have h5 : (covExtDeriv he A a (i + 1) (i + 2) y * n y).re = 0 := by
    have h6 : (hN.term he hκ).deriv A a i y = (hN.layer he hκ 0).termDeriv A a i y +
      (hN.layer he hκ 1).termDeriv A a i y := rfl
    rw [eq_neg_of_add_eq_zero_left (h₁ i y), h6, neg_mul, add_mul, Quaternion.re_neg,
      Quaternion.re_add, h2, h2, add_zero, neg_zero]
  rw [hn.curvature_eq he hA ha, h5, mul_zero, zero_smul, add_zero, h4, hA'.2 i y]

end Equation

end IsFramedNeck

end FurtherProofs.PropertyP
