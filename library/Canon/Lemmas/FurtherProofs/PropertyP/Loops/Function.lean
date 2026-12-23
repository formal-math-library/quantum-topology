/-
The functions whose gradients are the terms of layers of loops.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SliceFunction
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Iterate

/-!
# The function of a layer of loops

The term of a layer is the gradient of the mean of the real part of the holonomy, and the terms of
odd functions of the holonomy are the gradients of the means of other class functions.

## Main results

* `FurtherProofs.PropertyP.LoopLayer.speed_mul_function_sliceTerm`,
  `FurtherProofs.PropertyP.LoopLayer.speed_mul_function_oddTerm`: the functions.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {e : Fin 3 → (x : N) → TangentSpace I x} {G : Type*} [Group G] [MulAction G N]
  {he : IsLocalFrameOn I E ∞ e univ} {q : G → ℍ[ℝ]}

namespace LoopLayer

variable {L : LoopLayer he q} {A a : Fin 3 → N → ℍ[ℝ]} {x : N}

variable (L) in
/-- The holonomy of the trivial connection. -/
theorem holonomy_zero (x : N) : L.holonomy 0 x = 1 := by
  have h : L.along 0 x = 0 := funext fun s => by simp [along]
  rw [holonomy, h, transport_const_zero]

/-- The real part of the holonomy is constant along the loops. -/
theorem re_holonomy_flow (hq : ∀ g, q g ≠ 0) (hA : IsConnection I q A) (hx : x ∈ L.region) (s : ℝ) :
    (L.holonomy A (L.flow s x)).re = (L.holonomy A x).re := by
  have hb := isImaginaryPath_along hA hx
  rw [holonomy, along_flow hx, hb.transport_comp_add_one (periodic_along hq hA hx),
    re_mul_comm, ← mul_assoc, hb.star_mul_transport, one_mul]
  rfl

/-- The real part of the first variation of the holonomy is constant along the loops. -/
theorem re_holonomyDeriv_flow (hq : ∀ g, q g ≠ 0) (hA : IsConnection I q A)
    (ha : IsConnection I q a) (hx : x ∈ L.region) (s : ℝ) :
    (L.holonomyDeriv A a (L.flow s x)).re = (L.holonomyDeriv A a x).re := by
  have h : ∀ y ∈ L.region, HasDerivAt (fun r : ℝ => (L.holonomy (A + r • a) y).re)
      (L.holonomyDeriv A a y).re 0 := fun y hy => by
    have h1 := realPart.hasFDerivAt.comp_hasDerivAt 0 ((isImaginaryPath_along hA
      hy).hasDerivAt_transport_add_smul (isImaginaryPath_along ha hy))
    simp only [holonomy, along_add, along_smul]
    exact h1
  refine (h _ (L.flow_mem s hx)).unique ?_
  have h1 : ∀ r : ℝ, IsConnection I q (A + r • a) := (hA.line ha).isConnection
  simpa only [re_holonomy_flow hq (h1 _) hx] using h x hx

/-- **The first variation of the real part** is the mean of the inner product with the imaginary
part of the holonomy. -/
theorem integral_re_holonomyDeriv (hq : ∀ g, q g ≠ 0) (hA : IsConnection I q A)
    (ha : IsConnection I q a) (hx : x ∈ L.region) :
    ∫ s in (0 : ℝ)..1, ((L.holonomyDeriv A a (L.flow s x)).re -
      L.speed * ⟪(L.holonomy A (L.flow s x)).im, a L.direction (L.flow s x)⟫) = 0 := by
  have hb := isImaginaryPath_along hA hx
  have ha' := isImaginaryPath_along ha hx
  have hp := periodic_along hq hA hx
  have h1 : ∀ s, (L.holonomyDeriv A a (L.flow s x)).re -
      L.speed * ⟪(L.holonomy A (L.flow s x)).im, a L.direction (L.flow s x)⟫ =
      (L.holonomyDeriv A a x).re +
        realPart (L.holonomy A x * dressed (L.along A x) (L.along a x) s) := fun s => by
    have h2 : ∀ g v : ℍ[ℝ], v.re = 0 → ⟪g.im, v⟫ = -(g * v).re := fun g v hv => by
      simp [Quaternion.inner_def, hv]
      ring
    have h3 : L.holonomy A (L.flow s x) = transport (L.along A x) s * L.holonomy A x *
        star (transport (L.along A x) s) := by
      rw [holonomy, along_flow hx, hb.transport_comp_add_one hp]
      rfl
    have h4 : L.speed • a L.direction (L.flow s x) = L.along a x s := rfl
    rw [re_holonomyDeriv_flow hq hA ha hx, sub_eq_add_neg, ← real_inner_smul_right, h4,
      h2 _ _ (ha'.re s), neg_neg, h3, mul_assoc, mul_assoc, re_mul_comm, mul_assoc, realPart_apply]
    rfl
  have hd : Continuous fun s => L.holonomy A x * dressed (L.along A x) (L.along a x) s :=
    continuous_const.mul (hb.dress ha').continuous
  have hd' : IntervalIntegrable (fun s => realPart (L.holonomy A x *
      dressed (L.along A x) (L.along a x) s)) volume 0 1 :=
    (realPart.continuous.comp hd).intervalIntegrable _ _
  have h5 := (ContinuousLinearMap.mul ℝ ℍ[ℝ] (L.holonomy A x)).intervalIntegral_comp_comm
    ((hb.dress ha').continuous.intervalIntegrable (μ := volume) 0 1)
  simp only [h1]
  rw [intervalIntegral.integral_add intervalIntegrable_const hd', intervalIntegral.integral_const,
    realPart.intervalIntegral_comp_comm (hd.intervalIntegrable _ _)]
  refine (congrArg (_ + realPart ·) h5).trans ?_
  simp [realPart_apply, holonomyDeriv, transportDeriv, holonomy]

variable (L) in
/-- The density for the loops which are run through `k` times. -/
theorem weight_mul_holonomy_iterate (ht : IsTwist e q) (hA : IsConnection I q A) (k : ℕ) (x : N) :
    (L.iterate ht k).weight x * (((L.iterate ht k).holonomy A x).re - 1) =
      L.weight x * ((L.holonomy A x ^ k).re - 1) := by
  by_cases hx : x ∈ L.region
  · rw [L.holonomy_iterate ht k hA hx]
    rfl
  · rw [L.weight_eq_zero hx, zero_mul]
    exact mul_eq_zero_of_left (L.weight_eq_zero hx) _

variable [CompactSpace N] [BoundarylessManifold I N] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace N] [BorelSpace N]

variable (L) in
/-- The first variation of the mean of the real part of the holonomy. -/
theorem integral_weight_mul_re_holonomyDeriv (ht : IsTwist e q) (hA : IsConnection I q A)
    (ha : IsConnection I q a) :
    ∫ x, L.weight x * (L.holonomyDeriv A a x).re ∂frameVolume e =
      L.speed * ∫ x, ∑ i, ⟪(L.sliceTerm ht).toFun A i x, a i x⟫ ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have h1 : Integrable (fun x => L.weight x * (L.holonomyDeriv A a x).re) (frameVolume e) := by
    have h := (L.contMDiff_weight_smul (F := fun z => L.holonomyDeriv A a z.2) fun z hz =>
      contMDiffAt_holonomyDeriv hA.path ha.path hz).continuous.comp (Continuous.prodMk_right 0)
    exact (realPart.continuous.comp h).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun x => ∑ i, ⟪(L.sliceTerm ht).toFun A i x, a i x⟫) (frameVolume e) :=
    (continuous_finsetSum _ fun i _ => (SliceTerm.isConnection hA i).1.continuous.inner
      (ha i).1.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h3 : ∀ x, ∑ i, ⟪(L.sliceTerm ht).toFun A i x, a i x⟫ =
      L.weight x * ⟪(L.holonomy A x).im, a L.direction x⟫ := fun x => by
    have h : ∀ i, (L.sliceTerm ht).toFun A i x =
      if i = L.direction then L.weight x • (L.holonomy A x).im else 0 := fun i => rfl
    rw [Finset.sum_eq_single L.direction (fun i _ hi => by simp [h, hi]) (by simp), h, if_pos rfl,
      real_inner_smul_left]
  rw [← sub_eq_zero, ← integral_const_mul, ← integral_sub h1 (h2.const_mul _)]
  refine L.integral_eq_zero (h1.sub (h2.const_mul _)) (fun x hx => ?_) fun x hx => ?_
  · simp [h3, L.weight_eq_zero hx]
  · have h : ∀ s, L.weight (L.flow s x) * (L.holonomyDeriv A a (L.flow s x)).re -
        L.speed * ∑ i, ⟪(L.sliceTerm ht).toFun A i (L.flow s x), a i (L.flow s x)⟫ =
        L.weight x * ((L.holonomyDeriv A a (L.flow s x)).re -
          L.speed * ⟪(L.holonomy A (L.flow s x)).im, a L.direction (L.flow s x)⟫) := fun s => by
      rw [h3, L.weight_flow s hx]
      ring
    simp only [h]
    rw [intervalIntegral.integral_const_mul, integral_re_holonomyDeriv ht.ne_zero hA ha hx,
      mul_zero]

/-- **The function of a layer** is the mean of the real part of the holonomy. -/
theorem speed_mul_function_sliceTerm (ht : IsTwist e q) (hA : IsConnection I q A) :
    L.speed * (L.sliceTerm ht).function A =
      ∫ x, L.weight x * ((L.holonomy A x).re - 1) ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have hp := hA.segment
  set F : ℝ → N → ℝ := fun t x => L.weight x * ((L.holonomy (t • A) x).re - 1) with hF
  have hFs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun z : ℝ × N => F z.1 z.2 :=
    (realPart.contMDiff.comp (L.contMDiff_weight_smul (F := fun z => L.holonomy (z.1 • A) z.2 - 1)
      fun z hz => (contMDiffAt_holonomy hp hz).sub contMDiffAt_const)).congr fun z => by
        simp [hF, realPart_apply]
  have hv : ∀ t, (fun j y => deriv (fun s : ℝ => (s • A) j y) t) = A := fun t =>
    funext fun j => funext fun y => by
      simpa using ((hasDerivAt_id' t).smul_const (A j y)).deriv
  have hd : ∀ t x, HasDerivAt (fun s => F s x)
      (L.weight x * (L.holonomyDeriv (t • A) A x).re) t := fun t x => by
    by_cases hx : x ∈ L.region
    · have h := realPart.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_holonomy hp hx t)
      rw [hv] at h
      exact (h.sub_const 1).const_mul (L.weight x)
    · simpa [hF, L.weight_eq_zero hx] using hasDerivAt_const t (0 : ℝ)
  have h1 : ∀ t, HasDerivAt (fun t => ∫ x, F t x ∂frameVolume e)
      (L.speed * ∫ x, ∑ i, ⟪(L.sliceTerm ht).toFun (t • A) i x, A i x⟫ ∂frameVolume e) t :=
    fun t => by
      rw [← L.integral_weight_mul_re_holonomyDeriv ht (hp.isConnection t) hA]
      simpa only [(hd t _).deriv] using hasDerivAt_integral_of_contMDiff hFs t
  have h2 : ∀ t, HasDerivAt (fun t : ℝ => L.speed * (L.sliceTerm ht).function (t • A))
      (L.speed * ∫ x, ∑ i, ⟪(L.sliceTerm ht).toFun (t • A) i x, A i x⟫ ∂frameVolume e) t :=
    fun t => by
      simpa only [congrFun (congrFun (hv t) _)] using
        ((L.sliceTerm ht).hasDerivAt_function hp t).const_mul L.speed
  have h3 := is_const_of_deriv_eq_zero (f := fun t : ℝ => L.speed * (L.sliceTerm ht).function
    (t • A) - ∫ x, F t x ∂frameVolume e) (fun t => ((h2 t).sub (h1 t)).differentiableAt)
      (fun t => (((h2 t).sub (h1 t)).congr_deriv (sub_self _)).deriv) 1 0
  have h4 : ∀ x, F 0 x = 0 := fun x => by simp [hF, holonomy_zero]
  simp only [h4, integral_zero, zero_smul, SliceTerm.function_zero, mul_zero, sub_zero, one_smul,
    sub_eq_zero] at h3
  simpa [hF] using h3

variable (L) in
/-- The density of the function of a layer is integrable. -/
theorem integrable_weight_mul_re_holonomy (hA : IsConnection I q A) :
    Integrable (fun x => L.weight x * ((L.holonomy A x).re - 1)) (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have h := (L.contMDiff_weight_smul (F := fun z => L.holonomy A z.2 - 1) fun z hz =>
    (contMDiffAt_holonomy hA.path hz).sub contMDiffAt_const).continuous.comp
      (Continuous.prodMk_right 0)
  refine ((realPart.continuous.comp h).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).congr (.of_forall fun x => ?_)
  simp [realPart_apply]

/-- **The function of an odd term** is the mean of a sum of the real parts of the powers. -/
theorem speed_mul_function_oddTerm (ht : IsTwist e q) (c : ℕ →₀ ℝ) (hA : IsConnection I q A) :
    L.speed * (L.oddTerm ht c).function A =
      ∫ x, L.weight x * c.sum fun k a => a / k * ((L.holonomy A x ^ k).re - 1) ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hk : ∀ k : ℕ, L.speed * ((L.iterate ht k).sliceTerm ht).function A =
      (k : ℝ)⁻¹ * ∫ x, L.weight x * ((L.holonomy A x ^ k).re - 1) ∂frameVolume e := fun k => by
    rcases eq_or_ne k 0 with rfl | hk
    · have h : ∀ B i x, ((L.iterate ht 0).sliceTerm ht).toFun B i x = 0 := fun B i x => by
        have h1 : (L.iterate ht 0).along B x = 0 := funext fun s => by
          have h2 : (L.iterate ht 0).speed = (0 : ℕ) * L.speed := rfl
          simp [along, h2]
        have h2 : ((L.iterate ht 0).holonomy B x).im = 0 := by
          rw [holonomy, h1, transport_const_zero, Quaternion.im_one]
        refine (if_congr Iff.rfl ((congrArg _ h2).trans (smul_zero _)) rfl).trans ?_
        exact ite_self _
      simp [SliceTerm.function, h]
    · have h := speed_mul_function_sliceTerm (L := L.iterate ht k) ht hA
      simp only [L.weight_mul_holonomy_iterate ht hA] at h
      rw [← h]
      have h1 : (L.iterate ht k).speed = k * L.speed := rfl
      rw [h1]
      field_simp
  have hi : ∀ k : ℕ, Integrable (fun x => L.weight x * ((L.holonomy A x ^ k).re - 1))
      (frameVolume e) := fun k => by
    simpa only [L.weight_mul_holonomy_iterate ht hA] using
      (L.iterate ht k).integrable_weight_mul_re_holonomy hA
  rw [oddTerm, SliceTerm.sum_function _ _ hA, Finset.mul_sum]
  simp only [SliceTerm.smul_function, mul_left_comm L.speed, hk, ← integral_const_mul]
  rw [← integral_finsetSum _ fun k _ => ((hi k).const_mul _).const_mul _]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

end LoopLayer

end FurtherProofs.PropertyP
