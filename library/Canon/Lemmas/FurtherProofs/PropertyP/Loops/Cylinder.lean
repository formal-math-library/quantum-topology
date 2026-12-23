/-
Means of the holonomy round the loops of a layer as cylinder functions.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerGradient
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.GradientBound
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.CylinderFunctions
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.DiscMean
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Function

/-!
# Means of the holonomy as cylinder functions

The closed loops of a layer through the points of a disc across them give cylinder functions.  With
a partition of unity the mean of the real part of the holonomy over the whole layer is a finite
combination of such functions.

## Main definitions

* `FurtherProofs.PropertyP.loopDatum`: the cylinder function of the loops through a disc.

## Main results

* `FurtherProofs.PropertyP.LoopLayer.holonomy_flow_mul`: the holonomy round the loops.
* `FurtherProofs.PropertyP.LoopLayer.integral_weight_mul_re_holonomy`: the mean of the holonomy is
  the function of the term of the layer.
* `FurtherProofs.PropertyP.LoopLayer.mem_cylinderFunctions`: the mean is a combination of cylinder
  functions.
* `FurtherProofs.PropertyP.LoopLayer.isGradient_sliceTerm`: its gradient.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter InstantonFloer.Closed FarTopology.InstantonClosed.Casson

noncomputable section

namespace FurtherProofs.PropertyP

/-- The mean of the real part of the holonomy round the loops `c · y` as a cylinder function. -/
def loopDatum {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {c : ℝ → EuclideanSpace ℝ (Fin 2) → M}
    (hc : IsLocalDiffeomorph 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞
      fun t : ℝ × EuclideanSpace ℝ (Fin 2) => c t.1 t.2)
    (hper : ∀ y, Function.Periodic (c · y) (2 * Real.pi)) {μ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hμ : IsDiscDensity μ) : CylinderData M where
  l := 1
  q _ := c
  h w := (w 0).re
  μ := μ
  contMDiff_q _ := hc.contMDiff
  periodic_q _ := hper
  immersion_q _ τ y _ := ((hc (τ, y)).mfderivToContinuousLinearEquiv (by simp)).injective
  base_q := ⟨1, one_pos, fun _ _ _ _ _ _ => rfl⟩
  contDiff_h := contDiff_re_apply_zero
  invariant_h _ w hg := re_conj_of_norm_eq_one hg (w 0)
  contDiff_μ := hμ.contDiff
  nonneg_μ := hμ.nonneg
  support_μ := hμ.exists_eq_zero
  integral_μ := hμ.integral_eq_one

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {A : Form N}

namespace LoopLayer

variable {L : LoopLayer f.isFrame q} {x : N}

/-- **The holonomy** of a connection round the loops. -/
theorem holonomy_flow_mul (hA : IsConnection (𝓡 3) q A) (hx : x ∈ L.region) :
    InstantonFloer.Closed.holonomy f A (fun τ => L.flow ((2 * Real.pi)⁻¹ * τ) x) =
      L.holonomy A x := by
  have hb := isImaginaryPath_along hA hx
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 fun τ => L.flow ((2 * Real.pi)⁻¹ * τ) x := fun τ =>
    ((L.contMDiffAt_flow _ hx).comp τ (f := fun τ : ℝ => ((2 * Real.pi)⁻¹ * τ, x))
      ((contDiff_const.mul contDiff_id).contMDiff.contMDiffAt.prodMk
        contMDiffAt_const)).of_le (by simp)
  refine (holonomy_eq_of_isTransport f (fun a => (hA a).1.continuous) hc
    (u := fun τ => transport (L.along A x) ((2 * Real.pi)⁻¹ * τ)) ⟨?_, fun τ _ => ?_⟩).trans ?_
  · show transport _ (_ * 0) = 1
    rw [mul_zero, transport_zero hb.continuous]
  · have h1 : alongCurve f A (fun τ => L.flow ((2 * Real.pi)⁻¹ * τ) x) τ =
        (2 * Real.pi)⁻¹ • L.along A x ((2 * Real.pi)⁻¹ * τ) := by
      have h3 : ∀ a, f.isFrame.coeff a (L.flow ((2 * Real.pi)⁻¹ * τ) x) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
          (fun τ => L.flow ((2 * Real.pi)⁻¹ * τ) x) τ (1 : ℝ)) =
            if L.direction = a then (2 * Real.pi)⁻¹ * L.speed else 0 := fun a => by
        rw [L.mfderiv_flow_mul hx, map_smul, f.isFrame.coeff_self (mem_univ _)]
        simp
      rw [alongCurve]
      simp only [h3]
      simp [along, smul_smul]
    have h2 := (hasDerivAt_transport hb.continuous ((2 * Real.pi)⁻¹ * τ)).scomp τ
      ((hasDerivAt_id τ).const_mul (2 * Real.pi)⁻¹)
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    rw [h1, mul_one, smul_neg, neg_mul, smul_mul_assoc]
  · show transport _ (_ * (2 * Real.pi)) = _
    rw [inv_mul_cancel₀ Real.two_pi_pos.ne']
    rfl

/-! ### The loops through a disc -/

/-- The cylinder function of the loops through the points of a disc. -/
theorem exists_eval_eq (hL : ∀ x ∈ L.region, L.flow 1 x = x) {p : EuclideanSpace ℝ (Fin 2) → N}
    (hp : L.IsDisc p) {μ : EuclideanSpace ℝ (Fin 2) → ℝ} (hμ : IsDiscDensity μ) :
    ∃ D : CylinderData N, ∀ A, IsConnection (𝓡 3) q A →
      D.eval f A = ∫ y, (L.holonomy A (p y)).re * μ y := by
  refine ⟨loopDatum (c := fun τ y => L.flow ((2 * Real.pi)⁻¹ * τ) (p y)) hp.isLocalDiffeomorph
    (fun y τ => ?_) hμ, fun A hA => ?_⟩
  · beta_reduce
    rw [mul_add, inv_mul_cancel₀ Real.two_pi_pos.ne', L.flow_add _ _ (hp.mem_region y),
      hL _ (hp.mem_region y)]
  · exact integral_congr_ae (.of_forall fun y =>
      congrArg (fun w : ℍ[ℝ] => w.re * μ y) (holonomy_flow_mul hA (hp.mem_region y)))

/-! ### The mean over the layer -/

/-- The mean of the holonomy is the function of the term of the layer, up to a constant. -/
theorem integral_weight_mul_re_holonomy {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [CompactSpace N]
    [MeasurableSpace N] [BorelSpace N] {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
    {e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {L : LoopLayer he q}
    (ht : IsTwist e q) {A : Fin 3 → N → ℍ[ℝ]} (hA : IsConnection (𝓡 3) q A) :
    ∫ y, L.weight y * (L.holonomy A y).re ∂frameVolume e =
      L.speed * (L.sliceTerm ht).function A + ∫ y, L.weight y ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  rw [speed_mul_function_sliceTerm ht hA, ← integral_add
    (L.integrable_weight_mul_re_holonomy hA)
    (L.contMDiff_weight.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  simp only [mul_sub, mul_one, sub_add_cancel]

section Mean

variable [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
  (hL : ∀ x ∈ L.region, L.flow 1 x = x) (hs : L.speed ≠ 0) (h0 : ∀ g, q g ≠ 0)
  (hq : ∀ A : Form N, InstantonFloer.Closed.IsConnection A → IsConnection (𝓡 3) q A)
include hL hs h0 hq

/-- **The mean of the holonomy** with the weight is a combination of cylinder functions. -/
theorem mem_cylinderFunctions :
    (fun A => ∫ y, L.weight y * (L.holonomy A y).re ∂frameVolume f.toFun) ∈
      cylinderFunctions f :=
  integral_weight_mul_mem (X := {A : Form N // InstantonFloer.Closed.IsConnection A})
    (S := Submodule.span ℝ (range fun (D : CylinderData N) A => D.eval f A))
    (F := fun A y => (L.holonomy A y).re) (fun A => continuousOn_re_holonomy (hq A A.2))
    (fun _ _ hp hμ => by
      obtain ⟨D, hD⟩ := exists_eval_eq hL hp hμ
      exact Submodule.subset_span ⟨D, funext fun A => hD A (hq A A.2)⟩)
    (fun A s _ hx => re_holonomy_flow h0 (hq A A.2) hx s) hs

omit [T2Space N] hL h0 in
/-- **The gradient** of the mean of the holonomy is the term of the layer. -/
theorem isGradient_sliceTerm (ht : IsTwist f.toFun q)
    (hA : InstantonFloer.Closed.IsConnection A) :
    IsGradient f (fun A => L.speed⁻¹ * ∫ y, L.weight y * (L.holonomy A y).re ∂frameVolume f.toFun) A
      ((L.sliceTerm ht).toFun A) := by
  have h1 (B : Form N) (hB : InstantonFloer.Closed.IsConnection B) :
      L.speed⁻¹ * ∫ y, L.weight y * (L.holonomy B y).re ∂frameVolume f.toFun =
        (L.sliceTerm ht).function B + L.speed⁻¹ * ∫ y, L.weight y ∂frameVolume f.toFun := by
    rw [integral_weight_mul_re_holonomy ht (hq B hB), mul_add, inv_mul_cancel_left₀ hs]
  refine ⟨fun a => ?_, fun b hb _ => ?_⟩
  · have h2 := SliceTerm.isConnection (P := L.sliceTerm ht) (hq A hA) a
    exact ⟨h2.1, h2.2.1⟩
  · have h2 := ((L.sliceTerm ht).hasDerivAt_function_line (hq A hA) (hq b hb) 0).add_const
      (L.speed⁻¹ * ∫ y, L.weight y ∂frameVolume f.toFun)
    rw [zero_smul, add_zero] at h2
    simp only [h1 _ (hA.add (hb.smul _))]
    exact h2

end Mean

end LoopLayer

end FurtherProofs.PropertyP
