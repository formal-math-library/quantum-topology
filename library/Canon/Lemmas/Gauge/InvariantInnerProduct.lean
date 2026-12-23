/-
Invariant inner products on the Lie algebra of a compact group, and invariance under the bracket.
-/
import Canon.Gauge.AdjointForm
import Canon.Lemmas.ChernSimons.Universal.InvariantForms
import Canon.Lemmas.Gauge.AdjointDeriv
import Canon.Lemmas.Manifold.MFDerivZero
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Invariant inner products on a Lie algebra

The Lie algebra of a compact Lie group has an inner product that is invariant under the adjoint
action, a mean of the translates of any one.  For a connected group a bilinear form on the Lie
algebra is invariant under the adjoint action exactly when it is invariant under the bracket.

## Main results

* `Gauge.exists_isInvariantUnderAdjointAction`
* `Gauge.isInvariantUnderAdjointAction_iff_lie`
-/

open MeasureTheory Set TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- **The Lie algebra of a compact Lie group has an invariant inner product.** -/
theorem exists_isInvariantUnderAdjointAction [CompactSpace G] :
    ∃ B : LinearMap.BilinForm ℝ E, B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧
      IsInvariantUnderAdjointAction I G B := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  borelize G
  let K : PositiveCompacts G := ⊤
  let μ : Measure G := Measure.haarMeasure K
  have hμ : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := K)⟩
  let b := Module.finBasis ℝ E
  let a (g : G) (x : E) : E := @id E (LieGroup.adjoint I G g⁻¹ x)
  have hac (x : E) : Continuous fun g => a g x :=
    ((LieGroup.contMDiff_adjoint_apply I).comp
      ((contMDiff_id.inv).prodMk contMDiff_const)).continuous
  let f (x y : E) (g : G) : ℝ := ∑ i, b.coord i (a g x) * b.coord i (a g y)
  have hfc (x y : E) : Continuous (f x y) :=
    continuous_finsetSum _ fun i _ =>
      ((b.coord i).continuous_of_finiteDimensional.comp (hac x)).mul
        ((b.coord i).continuous_of_finiteDimensional.comp (hac y))
  have hfi (x y : E) : Integrable (f x y) μ :=
    (hfc x y).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hadd (g : G) (x y : E) : a g (x + y) = a g x + a g y :=
    map_add (LieGroup.adjoint I G g⁻¹) x y
  have hsmul (g : G) (c : ℝ) (x : E) : a g (c • x) = c • a g x :=
    map_smul (LieGroup.adjoint I G g⁻¹) c x
  let B : LinearMap.BilinForm ℝ E := LinearMap.mk₂ ℝ (fun x y => ∫ g, f x y g ∂μ)
    (fun x x' y => by
      rw [← integral_add (hfi _ _) (hfi _ _)]
      refine integral_congr_ae (.of_forall fun g => ?_)
      simp only [f, hadd, map_add, add_mul, Finset.sum_add_distrib])
    (fun c x y => by
      rw [smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun g => ?_)
      simp only [f, hsmul, map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun x y y' => by
      rw [← integral_add (hfi _ _) (hfi _ _)]
      refine integral_congr_ae (.of_forall fun g => ?_)
      simp only [f, hadd, map_add, mul_add, Finset.sum_add_distrib])
    (fun c x y => by
      rw [smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun g => ?_)
      simp only [f, hsmul, map_smul, smul_eq_mul, Finset.mul_sum, mul_left_comm])
  refine ⟨B, ⟨fun x y => integral_congr_ae (.of_forall fun g => ?_)⟩, fun x hx => ?_,
    fun h x y => ?_⟩
  · simp only [f, mul_comm]
  · refine (integral_pos_iff_support_of_nonneg (fun g => Finset.sum_nonneg fun i _ =>
      mul_self_nonneg _) (hfi x x)).2 ?_
    have hs : Function.support (f x x) = univ := eq_univ_of_forall fun g h0 => hx ?_
    · rw [hs, measure_univ]
      exact one_pos
    · have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h0
      have h2 : a g x = 0 := b.ext_elem fun i => by
        simpa using mul_self_eq_zero.1 (h1 i (Finset.mem_univ i))
      have h3 := ChernSimons.Universal.adjoint_inv_adjoint_apply (I := I) g⁻¹ x
      rw [inv_inv] at h3
      exact h3.symm.trans ((congrArg (LieGroup.adjoint I G g) h2).trans (map_zero _))
  · have ha (g : G) (z : E) : a g (LieGroup.adjoint I G h z) = a (h⁻¹ * g) z := by
      have h4 := LieGroup.adjoint_mul_apply I g⁻¹ h z
      rw [show g⁻¹ * h = (h⁻¹ * g)⁻¹ by group] at h4
      exact h4.symm
    refine Eq.trans (integral_congr_ae (.of_forall fun g => ?_))
      (integral_mul_left_eq_self (μ := μ) (f x y) h⁻¹)
    show f _ _ g = f x y (h⁻¹ * g)
    simp only [f]
    exact Finset.sum_congr rfl fun i _ => congrArg₂ (fun u v => b.coord i u * b.coord i v)
      (ha g x) (ha g y)

/-- **Invariance under the group is invariance under the bracket** for a connected group. -/
theorem isInvariantUnderAdjointAction_iff_lie [ConnectedSpace G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) :
    IsInvariantUnderAdjointAction I G B ↔
      ∀ z x y : GroupLieAlgebra I G, B ⁅z, x⁆ y + B x ⁅z, y⁆ = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let B₀ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := B
  let B' : E →L[ℝ] E →L[ℝ] ℝ := B₀.toContinuousBilinearMap
  let a (x : GroupLieAlgebra I G) (g : G) : E := @id E (LieGroup.adjoint I G g⁻¹ x)
  have had (x : GroupLieAlgebra I G) : ContMDiff I 𝓘(ℝ, E) ∞ (a x) :=
    (LieGroup.contMDiff_adjoint_apply I).comp ((contMDiff_id.inv).prodMk contMDiff_const)
  have ha1 (x : GroupLieAlgebra I G) : a x 1 = x := by
    have h := ChernSimons.Universal.adjoint_inv_adjoint_apply (I := I) (1 : G) x
    rw [← LieGroup.adjoint_mul_apply, inv_mul_cancel] at h
    exact (congrArg (fun g : G => @id E (LieGroup.adjoint I G g x)) inv_one).trans h
  let F (x y : GroupLieAlgebra I G) (g : G) : ℝ := B' (a x g) (a y g)
  have hF (x y : GroupLieAlgebra I G) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (F x y) :=
    ((contMDiff_const (c := B')).clm_apply (had x)).clm_apply (had y)
  have hd (x y z : GroupLieAlgebra I G) : mfderiv I 𝓘(ℝ, ℝ) (F x y) 1 z =
      -(B ⁅z, x⁆ y + B x ⁅z, y⁆) := by
    have hm (w : GroupLieAlgebra I G) :=
      (((had w).mdifferentiableAt (x := (1 : G)) (by simp)).hasMFDerivAt).2
    let W (w : GroupLieAlgebra I G) := writtenInExtChartAt I 𝓘(ℝ, E) (1 : G) (a w)
    have h1 := (B'.isBoundedBilinearMap.hasFDerivAt (W x (extChartAt I (1 : G) 1),
      W y (extChartAt I (1 : G) 1))).comp_hasFDerivWithinAt (extChartAt I (1 : G) 1)
        ((hm x).prodMk (hm y))
    have h2 : HasMFDerivAt I 𝓘(ℝ, ℝ) (F x y) 1 _ := ⟨(hF x y).continuous.continuousAt, h1⟩
    have h3 := congrArg (fun L : E →L[ℝ] ℝ => L z) h2.mfderiv
    have hW (w : GroupLieAlgebra I G) : W w (extChartAt I (1 : G) 1) = w :=
      (congrArg (a w) (extChartAt_to_inv (I := I) (1 : G))).trans (ha1 w)
    have hm' (w : GroupLieAlgebra I G) : (mfderiv I 𝓘(ℝ, E) (a w) 1 z : E) = @id E (-⁅z, w⁆) :=
      LieGroup.mfderiv_adjoint_inv_apply I z w
    have h4 : B' (W x (extChartAt I (1 : G) 1)) (mfderiv I 𝓘(ℝ, E) (a y) 1 z) +
        B' (mfderiv I 𝓘(ℝ, E) (a x) 1 z) (W y (extChartAt I (1 : G) 1)) =
          -(B ⁅z, x⁆ y + B x ⁅z, y⁆) := by
      rw [hW, hW, hm', hm']
      have h5 : B x (-⁅z, y⁆) + B (-⁅z, x⁆) y = -(B ⁅z, x⁆ y + B x ⁅z, y⁆) := by
        rw [map_neg, map_neg, LinearMap.neg_apply]
        ring
      exact h5
    exact h3.trans h4
  refine ⟨fun h z x y => ?_, fun h g x y => ?_⟩
  · have hc : F x y = fun _ => B x y := funext fun g => h g⁻¹ x y
    rw [← neg_eq_zero, ← hd, hc, mfderiv_const]
    rfl
  · have hz (g₀ : G) : mfderiv I 𝓘(ℝ, ℝ) (F x y) g₀ = 0 := by
      have hc : F x y = F (LieGroup.adjoint I G g₀⁻¹ x) (LieGroup.adjoint I G g₀⁻¹ y) ∘
          fun g => g₀⁻¹ * g := funext fun g => by
        have ha (w : GroupLieAlgebra I G) :
            a w g = a (LieGroup.adjoint I G g₀⁻¹ w) (g₀⁻¹ * g) := by
          have h6 := LieGroup.adjoint_mul_apply I (g₀⁻¹ * g)⁻¹ g₀⁻¹ w
          rw [show (g₀⁻¹ * g)⁻¹ * g₀⁻¹ = g⁻¹ by group] at h6
          exact h6
        exact congrArg₂ (fun u v => B' u v) (ha x) (ha y)
      have h7 (x y : GroupLieAlgebra I G) (p : G) (hp : p = 1) :
          HasMFDerivAt I 𝓘(ℝ, ℝ) (F x y) p 0 := by
        subst hp
        exact (ContinuousLinearMap.ext fun z => (hd x y z).trans (neg_eq_zero.2 (h z x y)) :
          mfderiv I 𝓘(ℝ, ℝ) (F x y) 1 = 0) ▸
            ((hF x y).mdifferentiableAt (by simp)).hasMFDerivAt
      have hm : ContMDiff I I ∞ fun g : G => g₀⁻¹ * g := contMDiff_const.mul contMDiff_id
      rw [hc, ((h7 _ _ _ (inv_mul_cancel g₀)).comp g₀
        (hm.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
      exact ContinuousLinearMap.zero_comp _
    have h8 := Manifold.eq_of_mfderiv_eq_zero_of_isPreconnected (I := I) isOpen_univ
      isPreconnected_univ (s := F x y) (fun g _ => (hF x y).mdifferentiableAt (by simp))
      (fun g _ => hz g) (mem_univ g⁻¹) (mem_univ 1)
    have h9 : F x y g⁻¹ = B (LieGroup.adjoint I G g x) (LieGroup.adjoint I G g y) := by
      simp only [F, a, inv_inv]
      rfl
    have h10 : F x y 1 = B x y := by
      simp only [F, ha1]
      rfl
    exact h9.symm.trans (h8.trans h10)

end Gauge
