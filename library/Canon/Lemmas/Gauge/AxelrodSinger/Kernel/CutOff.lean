/-
The parametrix of the Hodge system cut off in a chart.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Parametrix.HodgeTranspose

/-!
# The parametrix cut off in a chart

For a smooth `χ` with compact support in the target of a chart, equal to one on an open `V`, the
kernel `χ x • K y (x - y)` is defined on all of `V × ℝ³`.  The system of `d + δ` kills it up to a
remainder which is smooth there, across the diagonal too, as the derivative of `χ` vanishes near
the diagonal of `V`.  In the pairing by the volume it inverts the system up to that remainder.

## Main definitions

* `Gauge.AxelrodSinger.Parametrix.cutKernel`, `cutRemainder`.

## Main results

* `cutRemainder_eq_zero`, `IsHodgeParametrix.contDiffOn_cutRemainder`.
* `IsHodgeParametrix.integral_inner_system_cutKernel`: the delta identity.
-/

open Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Gauge.AxelrodSinger.Parametrix

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (o : Manifold.Orientation (𝓡 3) M) (c : M)

/-- A kernel of `(y, z)` read at the points `y`, `x` and cut off in the second one. -/
def cutKernel (χ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3)
    (y x : EuclideanSpace ℝ (Fin 3)) : FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3 :=
  χ x • K y (x - y)

/-- The remainder of the cut off kernel: the remainder cut off, plus the derivative of the cut-off
through the symbol. -/
def cutRemainder (χ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (K R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3)
    (y x : EuclideanSpace ℝ (Fin 3)) : FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3 :=
  χ x • R y (x - y) + ∑ i, fderiv ℝ χ x (EuclideanSpace.single i 1) •
    (Manifold.operatorSymbol g o c i x).comp (K y (x - y))

variable {g o c}
  {K R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
    FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3}
  {P : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) →
    FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3}
  {χ : EuclideanSpace ℝ (Fin 3) → ℝ} {V : Set (EuclideanSpace ℝ (Fin 3))}

omit [IsManifold (𝓡 3) ∞ M] in
/-- An open set where the cut-off is one lies in the target. -/
theorem subset_target_of_eq_one (hχT : tsupport χ ⊆ (extChartAt (𝓡 3) c).target)
    (hV1 : ∀ x ∈ V, χ x = 1) : V ⊆ (extChartAt (𝓡 3) c).target :=
  fun x hx => hχT (subset_tsupport χ (by simp [hV1 x hx]))

/-- The remainder of the cut off kernel vanishes off the support of the cut-off. -/
theorem cutRemainder_eq_zero {y x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ tsupport χ) :
    cutRemainder g o c χ K R y x = 0 := by
  ext v
  simp [cutRemainder, image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]

namespace IsHodgeParametrix

/-- **The remainder of the cut off kernel is smooth**, across the diagonal too. -/
theorem contDiffOn_cutRemainder (h : IsHodgeParametrix g o c K R P) (hχ : ContDiff ℝ ∞ χ)
    (hχT : tsupport χ ⊆ (extChartAt (𝓡 3) c).target) (hV : IsOpen V) (hV1 : ∀ x ∈ V, χ x = 1) :
    ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
        cutRemainder g o c χ K R p.1 p.2) (V ×ˢ univ) := by
  have hT := isOpen_extChartAt_target (I := 𝓡 3) c
  rintro ⟨y, x⟩ ⟨hy, -⟩
  have hyT := subset_target_of_eq_one hχT hV1 hy
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hx : x ∈ tsupport χ
  · have hxT := hχT hx
    refine ContDiffAt.add (((hχ.comp contDiff_snd).contDiffAt).smul ?_)
      (ContDiffAt.sum fun i _ => ?_)
    · refine (h.smooth_remainder.contDiffAt (IsOpen.mem_nhds (x := (y, x - y))
        ((hT.preimage continuous_fst).inter (hT.preimage (continuous_fst.add continuous_snd)))
        ⟨hyT, by simpa using hxT⟩)).comp (y, x)
          (contDiff_fst.prodMk (contDiff_snd.sub contDiff_fst)).contDiffAt
    · by_cases hxV : x ∈ V
      · refine (contDiffAt_const
          (c := (0 : FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3))).congr_of_eventuallyEq ?_
        filter_upwards [(hV.preimage continuous_snd).mem_nhds (x := (y, x)) hxV] with p hp
        rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (1 : ℝ))
          (Filter.eventuallyEq_of_mem (hV.mem_nhds hp) fun z hz => hV1 z hz)]
        ext v
        simp
      · have hne : x - y ≠ 0 := sub_ne_zero.2 fun e => hxV (e ▸ hy)
        have hdχ : ContDiff ℝ ∞ fun z => fderiv ℝ χ z (EuclideanSpace.single i 1) :=
          (hχ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
        have ha : ContDiffAt ℝ ∞ (Manifold.operatorSymbol g o c i) x :=
          (Manifold.contDiffOn_operatorSymbol c i).contDiffAt (hT.mem_nhds hxT)
        have hk : ContDiffAt ℝ ∞
            (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => K p.1 p.2)
            (y, x - y) :=
          h.smooth.contDiffAt ((hT.prod isOpen_compl_singleton).mem_nhds ⟨hyT, hne⟩)
        have hk' : ContDiffAt ℝ ∞
            (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => K p.1 (p.2 - p.1))
            (y, x) :=
          hk.comp (f := fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
            (p.1, p.2 - p.1)) (y, x) (contDiff_fst.prodMk (contDiff_snd.sub contDiff_fst)).contDiffAt
        have ha' : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
            Manifold.operatorSymbol g o c i p.2) (y, x) :=
          ha.comp (f := fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => p.2) (y, x)
            contDiff_snd.contDiffAt
        exact (hdχ.comp contDiff_snd).contDiffAt.smul (ha'.clm_comp hk')
  · refine (contDiffAt_const
      (c := (0 : FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3))).congr_of_eventuallyEq ?_
    filter_upwards [((isClosed_tsupport χ).isOpen_compl.preimage continuous_snd).mem_nhds
      (x := (y, x)) hx] with p hp
    exact cutRemainder_eq_zero hp

/-- **The cut off kernel inverts the system up to its remainder**, in the pairing by the volume. -/
theorem integral_inner_system_cutKernel (h : IsHodgeParametrix g o c K R P)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχT : tsupport χ ⊆ (extChartAt (𝓡 3) c).target) (hV : IsOpen V) (hV1 : ∀ x ∈ V, χ x = 1)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ V)
    {f : EuclideanSpace ℝ (Fin 3) → FormCoeff.Coeff 3}
    (hf : ContDiffOn ℝ ∞ f (extChartAt (𝓡 3) c).target) (v : FormCoeff.Coeff 3) :
    Integrable (fun x => hodgeDensity g o c x * ⟪(∑ i, Manifold.operatorSymbol g o c i x
        (fderiv ℝ f x (EuclideanSpace.single i 1))) + Manifold.operatorZero g o c x (f x),
          cutKernel χ K y x v⟫) ∧
      Integrable (fun x => hodgeDensity g o c x * ⟪f x, cutRemainder g o c χ K R y x v⟫) ∧
      ∫ x, hodgeDensity g o c x * ⟪(∑ i, Manifold.operatorSymbol g o c i x
          (fderiv ℝ f x (EuclideanSpace.single i 1))) + Manifold.operatorZero g o c x (f x),
            cutKernel χ K y x v⟫ =
        hodgeDensity g o c y * ⟪f y, v⟫ +
          ∫ x, hodgeDensity g o c x * ⟪f x, cutRemainder g o c χ K R y x v⟫ := by
  set U := (extChartAt (𝓡 3) c).target with hU'
  have hU : IsOpen U := isOpen_extChartAt_target c
  obtain ⟨hρ, -⟩ := contDiffOn_hodgeDensity (g := g) (o := o) (c := c)
  set ρ := hodgeDensity g o c
  set a := Manifold.operatorSymbol g o c
  set b := Manifold.operatorZero g o c
  have hyT := subset_target_of_eq_one hχT hV1 hy
  set w : EuclideanSpace ℝ (Fin 3) → FormCoeff.Coeff 3 := fun x => χ x • f x with hw'
  have hwU : tsupport w ⊆ U := (tsupport_smul_subset_left χ f).trans hχT
  have hw : ContDiff ℝ ∞ w := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h' => hx (hwU h'))
  obtain ⟨h1, h2, h3⟩ := h.integral_inner_system_comp hyT hw hχc.smul_right hwU
  have e3 := congrArg (fun L => L v) h3
  simp only [ContinuousLinearMap.integral_apply h1 v, add_apply,
    ContinuousLinearMap.integral_apply h2 v] at e3
  have i1 := (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp h1
  have i2 := (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp h2
  simp only [ContinuousLinearMap.apply_apply] at i1 i2
  set S : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => ρ x * ⟪f x,
    (∑ i, fderiv ℝ χ x (EuclideanSpace.single i 1) • (a i x).comp (K y (x - y))) v⟫ with hS'
  have hout : ∀ x ∉ tsupport χ, χ x = 0 ∧ fderiv ℝ χ x = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx⟩
  have hsupp : Function.support (fun x => ρ x * ⟪f x, cutRemainder g o c χ K R y x v⟫) ⊆
      tsupport χ := Function.support_subset_iff'.2 fun x hx => by
    simp [cutRemainder_eq_zero hx]
  have hrem : Integrable fun x => ρ x * ⟪f x, cutRemainder g o c χ K R y x v⟫ := by
    refine (ContinuousOn.continuous_of_tsupport_subset ?_ hU
      ((closure_minimal hsupp (isClosed_tsupport χ)).trans hχT)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hχc fun x hx => by simp [cutRemainder_eq_zero hx])
    exact hρ.continuousOn.mul (hf.continuousOn.inner
      ((((h.contDiffOn_cutRemainder hχ hχT hV hV1).comp
        (f := fun x => (y, x)) (contDiff_prodMk_right y).contDiffOn
          (fun x _ => ⟨hy, mem_univ x⟩)).continuousOn).clm_apply continuousOn_const))
  have hR : ∀ x, ((ρ x • innerSL ℝ (w x)).comp (R y (x - y))) v + S x =
      ρ x * ⟪f x, cutRemainder g o c χ K R y x v⟫ := fun x => by
    simp only [hS', hw', cutRemainder, ContinuousLinearMap.comp_apply, smul_apply, add_apply,
      innerSL_apply_apply, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      smul_eq_mul, mul_add]
    ring
  have hS : Integrable S := by
    refine (hrem.sub i2).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, ← hR x]
    simp [ρ]
  have hL : ∀ x, ((ρ x • innerSL ℝ ((∑ i, a i x (fderiv ℝ w x (EuclideanSpace.single i 1))) +
      b x (w x))).comp (K y (x - y))) v + S x = ρ x * ⟪(∑ i, a i x
        (fderiv ℝ f x (EuclideanSpace.single i 1))) + b x (f x), cutKernel χ K y x v⟫ := fun x => by
    by_cases hx : x ∈ tsupport χ
    · have hfx : DifferentiableAt ℝ f x :=
        (hf.contDiffAt (hU.mem_nhds (hχT hx))).differentiableAt (by simp)
      have hs : ∀ i, ⟪f x, a i x (K y (x - y) v)⟫ = -⟪a i x (f x), K y (x - y) v⟫ := fun i => by
        simp only [a]
        conv_rhs => rw [← adjoint_operatorSymbol, neg_apply, inner_neg_left,
          ContinuousLinearMap.adjoint_inner_left]
        simp
      simp only [hS', hw', fderiv_fun_smul (hχ.differentiable (by simp) x) hfx, cutKernel,
        ContinuousLinearMap.comp_apply, smul_apply, add_apply, sum_apply,
        ContinuousLinearMap.smulRight_apply, map_add, map_smul, innerSL_apply_apply,
        inner_add_left, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
        smul_eq_mul, hs, Finset.sum_add_distrib, Finset.mul_sum, mul_add, mul_neg,
        Finset.sum_neg_distrib]
      ring
    · have hxw : x ∉ tsupport w := fun h' => hx (tsupport_smul_subset_left χ f h')
      simp [hS', cutKernel, hout x hx, image_eq_zero_of_notMem_tsupport hxw,
        fderiv_of_notMem_tsupport ℝ hxw]
  have hwy : ((ρ y • innerSL ℝ (w y)) v) = ρ y * ⟪f y, v⟫ := by simp [hw', hV1 y hy]
  refine ⟨((i1.add hS).congr (Filter.Eventually.of_forall fun x => hL x)), hrem, ?_⟩
  rw [← integral_congr_ae (Filter.Eventually.of_forall hL), integral_add i1 hS, e3,
    ← integral_congr_ae (Filter.Eventually.of_forall hR), integral_add i2 hS, hwy]
  ring

end IsHodgeParametrix

end Gauge.AxelrodSinger.Parametrix

end
