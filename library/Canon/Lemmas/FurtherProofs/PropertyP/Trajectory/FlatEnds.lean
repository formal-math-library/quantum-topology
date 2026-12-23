/-
The charge of a connection on the product of the line with a three-manifold which is flat far out.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.LineTime
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTransform
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SteepLevels

/-!
# The charge between flat connections

The charge of a connection on the product of the line with a closed three-manifold which is flat far
out is the difference of the values of the Chern-Simons function at both ends, up to a multiple of
the order of the group.

## Main result

* `FurtherProofs.PropertyP.IsProductPart.exists_charge_eq_of_isConstantAt`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open InstantonFloer (isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (Form chernSimons)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {f : InstantonFloer.Closed.OrientedFrame o}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {G : Type*} [Group G] [Finite G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M} {A : Fin 4 → M → ℍ[ℝ]}

/-- **The charge between flat connections** is the difference of the values of the Chern-Simons
function, up to a multiple of the order of the group. -/
theorem IsProductPart.exists_charge_eq_of_isConstantAt (h : IsProductPart G f.toFun e univ τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f.toFun q)
    (hA : IsConnection I q A) {a b : ℝ} (hab : a ≤ b)
    (hflat : ∀ x, τ x ∉ Ioc a b → ∀ i k, curvature he A i k x = 0) {x y : Form N}
    (hx : IsConstantAt R j A x a) (hy : IsConstantAt R j A y b) :
    ∃ n : ℤ, charge he A = chernSimons f y - chernSimons f x + Nat.card G * n := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hB := h.isConnectionOver he ht ht' hA
  have hBt : ∀ t, IsConnection (𝓡 3) q (timeSlice (productForm R j A) t) :=
    (hB.isConnectionPath contDiff_id fun _ => mem_univ _).isConnection
  obtain ⟨u, C, hu, hC, hCu, hCv⟩ := hB.exists_temporalGauge ht'
  obtain ⟨m, hm⟩ := exists_chernSimons_gaugeTransform_eq ht' (hBt a) (hu a)
  obtain ⟨n, hn⟩ := exists_chernSimons_gaugeTransform_eq ht' (hBt b) (hu b)
  have hxa : timeSlice (productForm R j A) a = x := funext fun i => funext fun z => (hx z).2 i
  have hyb : timeSlice (productForm R j A) b = y := funext fun i => funext fun z => (hy z).2 i
  rw [← hCu, hxa] at hm
  rw [← hCu, hyb] at hn
  have h1 := hB.integral_chargeDensity_eq_chernSimons hu hC hCu hCv hab
  have hτ := h.contMDiff_time.continuous
  have h2 : IntegrableOn (chargeDensity he A) (τ ⁻¹' Ioc a b) (frameVolume e) := by
    refine (hA.continuous_chargeDensity.continuousOn.integrableOn_compact'
      (h.isExhaustion.isCompact_le √(1 + max |a| |b| ^ 2)) (isClosed_le
        h.isExhaustion.contMDiff.continuous continuous_const).measurableSet).mono_set fun z hz => ?_
    exact Real.sqrt_le_sqrt (add_le_add_right
      (sq_le_sq.2 ((abs_le_max_abs_abs hz.1.le hz.2).trans (le_abs_self _))) 1)
  have h3 := (h.setIntegral_eq f.isFrame he measurableSet_Ioc (subset_univ _) hτ.measurable h2).2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
    simp [chargeDensity, hflat z hz]] at h3
  refine ⟨n - m, ?_⟩
  have h4 : ∫ t in a..b, ∫ z, chargeDensity (isLocalFrameOn_cylinderFrame f.isFrame)
      (productForm R j A) (t, z) ∂frameVolume f.toFun =
        ∫ t in Ioc a b, ∫ z, chargeDensity he A (j (t, z)) ∂frameVolume f.toFun := by
    rw [intervalIntegral.integral_of_le hab]
    refine integral_congr_ae (.of_forall fun t => integral_congr_ae (.of_forall fun z => ?_))
    exact h.chargeDensity_productForm (p := (t, z)) f.isFrame he (mem_univ _)
      fun k => (hA k).1.mdifferentiable (by simp) _
  rw [charge, h3, ← h4, h1, inv_mul_cancel_left₀ (by positivity), hm, hn]
  push_cast
  ring

end FurtherProofs.PropertyP
