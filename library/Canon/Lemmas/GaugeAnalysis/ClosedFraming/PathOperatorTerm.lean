/-
The terms of order zero of the deformed operators along a path of connections.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ComplexEnd
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.EndFraming
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.OrderZero
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SectionTransfer

/-!
# Paths of order zero

Paths of order zero add, are multiplied by functions of the time that are bounded smooth, and are
composed with constant operators of order zero.  So, where the Hessians along a path of
connections differ from the one at a fixed connection by a path of order zero, each deformed
operator along the path is `d/dt - T + K(t)` with `T` the extended Hessian at that connection and
`K` a path of order zero.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_isZeroOrderPath_deformed`: the deformed operators.
* `FarTopology.InstantonClosed.Cylinder.exists_isZeroOrderPath_linearized`: the linearised ones.
* `FarTopology.InstantonClosed.Cylinder.IsZeroOrderPath.exists_add`, `exists_smul`,
  `exists_comp_left`, `exists_comp_right`: closure.
-/

open Set Module UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {A : Form M} {hA : IsConnection A}
  {K L : ℝ → End ℝ (PairFields e)}
  {B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}

/-- A constant operator of order zero is a path of order zero. -/
theorem IsJetBounded.exists_isZeroOrderPath {J : End ℝ (PairFields e)} (hJ : IsJetBounded J)
    (hA : IsConnection A) : ∃ B, IsZeroOrderPath hA (fun _ => J) B := by
  obtain ⟨Bs, h1, h2, -⟩ := exists_lifts_sum (A := A) hA (K := fun _ : Unit => J) (fun _ => hJ)
    (c := fun _ _ => 1) fun _ j => isBddSmooth_of_eventually_const (p := 1) (q := 1)
      contDiff_const (fun _ _ => rfl) (fun _ _ => rfl) j
  exact ⟨BoundedContinuousFunction.const ℝ hJ.extension, fun t u => hJ.extension_coe u, Bs, h1,
    fun n hn t x => by simpa using h2 n hn t x⟩

/-- Paths of order zero add. -/
theorem IsZeroOrderPath.exists_add (hK : IsZeroOrderPath hA K B) (hL : IsZeroOrderPath hA L B') :
    ∃ B'', IsZeroOrderPath hA (fun t => K t + L t) B'' := by
  obtain ⟨Bs, h1, h2⟩ := hK.exists_lifts
  obtain ⟨Bs', h1', h2'⟩ := hL.exists_lifts
  refine ⟨B + B', fun t u => ?_, fun n t => Bs n t + Bs' n t,
    fun n hn j => (h1 n hn j).add (h1' n hn j), fun n hn t x => ?_⟩
  · simp [hK.apply_coe, hL.apply_coe, Completion.coe_add]
  · show ((solvableOperator_extendedHessianEnd hA).inclusion ^ n) (Bs n t x + Bs' n t x) =
      B t _ + B' t _
    rw [map_add, h2 n hn t x, h2' n hn t x]

/-- Paths of order zero are multiplied by bounded smooth functions of the time. -/
theorem IsZeroOrderPath.exists_smul (hK : IsZeroOrderPath hA K B) {s : ℝ → ℝ}
    (hs : ∀ j, IsBddSmooth j s) : ∃ B'', IsZeroOrderPath hA (fun t => s t • K t) B'' := by
  obtain ⟨Bs, h1, h2⟩ := hK.exists_lifts
  obtain ⟨C, hC⟩ := (hs 0).exists_bound
  refine ⟨scalePath s (hs 0).continuous (C := C) hC B, fun t u => ?_, fun n t => s t • Bs n t,
    fun n hn j => (hs j).bilinear (h1 n hn j) (ContinuousLinearMap.lsmul ℝ ℝ), fun n hn t x => ?_⟩
  · simp [hK.apply_coe, Completion.coe_smul]
  · show ((solvableOperator_extendedHessianEnd hA).inclusion ^ n) (s t • Bs n t x) = s t • B t _
    rw [map_smul, h2 n hn t x]

/-- Paths of order zero compose with a constant operator of order zero on the left. -/
theorem IsZeroOrderPath.exists_comp_left (hK : IsZeroOrderPath hA K B)
    {J : End ℝ (PairFields e)} (hJ : IsJetBounded J) :
    ∃ B'', IsZeroOrderPath hA (fun t => J * K t) B'' := by
  obtain ⟨B₀, hB₀⟩ := hJ.exists_isZeroOrderPath hA
  obtain ⟨Bs, h1, h2⟩ := hK.exists_lifts
  obtain ⟨Js, g1, g2⟩ := hB₀.exists_lifts
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun t => (B₀ t).comp (B t))
      (B₀.continuous.clm_comp B.continuous) (‖B₀‖ * ‖B‖) fun t =>
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (B₀.norm_coe_le_norm t)
          (B.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _)), fun t u => ?_,
    fun n t => (Js n t).comp (Bs n t), fun n hn j => (g1 n hn j).bilinear (h1 n hn j)
      (ContinuousLinearMap.compL ℝ (Completion (PairFields e)) (Completion (PairFields e))
        (Completion (PairFields e))), fun n hn t x => ?_⟩
  · show B₀ t (B t u) = _
    rw [hK.apply_coe, hB₀.apply_coe]
    rfl
  · show ((solvableOperator_extendedHessianEnd hA).inclusion ^ n) (Js n t (Bs n t x)) =
      B₀ t (B t _)
    rw [g2 n hn, h2 n hn]

/-- Paths of order zero compose with a constant operator of order zero on the right. -/
theorem IsZeroOrderPath.exists_comp_right (hK : IsZeroOrderPath hA K B)
    {J : End ℝ (PairFields e)} (hJ : IsJetBounded J) :
    ∃ B'', IsZeroOrderPath hA (fun t => K t * J) B'' := by
  obtain ⟨B₀, hB₀⟩ := hJ.exists_isZeroOrderPath hA
  obtain ⟨Bs, h1, h2⟩ := hK.exists_lifts
  obtain ⟨Js, g1, g2⟩ := hB₀.exists_lifts
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun t => (B t).comp (B₀ t))
      (B.continuous.clm_comp B₀.continuous) (‖B‖ * ‖B₀‖) fun t =>
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (B.norm_coe_le_norm t)
          (B₀.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _)), fun t u => ?_,
    fun n t => (Bs n t).comp (Js n t), fun n hn j => (h1 n hn j).bilinear (g1 n hn j)
      (ContinuousLinearMap.compL ℝ (Completion (PairFields e)) (Completion (PairFields e))
        (Completion (PairFields e))), fun n hn t x => ?_⟩
  · show B t (B₀ t u) = _
    rw [hB₀.apply_coe, hK.apply_coe]
    rfl
  · show ((solvableOperator_extendedHessianEnd hA).inclusion ^ n) (Bs n t (Js n t x)) =
      B t (B₀ t _)
    rw [h2 n hn, g2 n hn]

variable (P : PerturbationFamily e) (π : P.Element)

omit [T2Space M] in
/-- The deformed terms are as near as the Hessians are, for parameters between zero and one. -/
theorem norm_deformedTerm_sub_le {A₁ A₂ : Form M} (h₁ : IsConnection A₁) (h₂ : IsConnection A₂)
    {σ R : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ u : PairFields e, ‖hessianEnd P π h₁ u - hessianEnd P π h₂ u‖ ≤ R * ‖u‖)
    (u : PairFields e) :
    ‖deformedTerm P π hA h₁ σ u - deformedTerm P π hA h₂ σ u‖ ≤ R * ‖u‖ := by
  set J := pairIEnd e
  calc ‖_‖ = ‖(σ / 2) • J (hessianEnd P π h₁ (J u) - hessianEnd P π h₂ (J u)) -
        (1 - σ / 2) • (hessianEnd P π h₁ u - hessianEnd P π h₂ u)‖ := by
          congr 1
          simp only [deformedTerm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
            complexPart_apply, map_sub, J]
          module
    _ ≤ σ / 2 * (R * ‖u‖) + (1 - σ / 2) * (R * ‖u‖) := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, norm_pairIEnd, Real.norm_eq_abs, abs_of_nonneg (by linarith [hσ.1])]
            refine mul_le_mul_of_nonneg_left ?_ (by linarith [hσ.1])
            simpa [J, norm_pairIEnd] using h (J u)
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hσ.2])]
            exact mul_le_mul_of_nonneg_left (h u) (by linarith [hσ.2])
    _ = R * ‖u‖ := by ring

variable {As : ℝ → Form M} (hAs : ∀ t, IsConnection (As t))
  (hdiff : ∃ B, IsZeroOrderPath hA (fun t => hessianEnd P π (hAs t) - hessianEnd P π hA) B)

include hdiff

/-- **The deformed operators along a path of connections.**  With a bounded smooth parameter
their terms form a path of order zero. -/
theorem exists_isZeroOrderPath_deformed {s : ℝ → ℝ} (hs : ∀ j, IsBddSmooth j s) :
    ∃ B, IsZeroOrderPath hA (fun t => deformedTerm P π hA (hAs t) (s t)) B := by
  obtain ⟨BD, hBD⟩ := hdiff
  have hJ := isJetBounded_pairIEnd (e := e)
  obtain ⟨_, hG⟩ := (isJetBounded_gradientDerivEnd P π hA).neg.exists_isZeroOrderPath hA
  obtain ⟨_, hE⟩ := (isJetBounded_hessianEnd_sub_complexPart P π hA).exists_isZeroOrderPath hA
  obtain ⟨_, hI⟩ := hJ.exists_isZeroOrderPath hA
  obtain ⟨_, hJD⟩ := hBD.exists_comp_left hJ
  obtain ⟨_, hJDJ⟩ := hJD.exists_comp_right hJ
  obtain ⟨_, hhalf⟩ := hBD.exists_add hJDJ
  have hc : ∀ (c : ℝ) j, IsBddSmooth j fun _ : ℝ => c := fun c =>
    isBddSmooth_of_eventually_const contDiff_const (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨_, hhalf'⟩ := hhalf.exists_smul (hc (1 / 2))
  obtain ⟨_, hEt⟩ := hE.exists_add hhalf'
  obtain ⟨_, hEI⟩ := hEt.exists_add hI
  obtain ⟨_, hsEI⟩ := hEI.exists_smul hs
  obtain ⟨_, hnD⟩ := hBD.exists_smul (hc (-1))
  obtain ⟨_, hGD⟩ := hG.exists_add hnD
  obtain ⟨B, hB⟩ := hGD.exists_add hsEI
  refine ⟨B, ?_⟩
  convert hB using 1
  funext t
  refine LinearMap.ext fun v => ?_
  simp only [deformedTerm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, Module.End.mul_apply, complexPart_apply, hessianEnd, map_add, map_sub]
  module

/-- **The linearised operator along a path of connections.** -/
theorem exists_isZeroOrderPath_linearized :
    ∃ B, IsZeroOrderPath hA (fun t => extendedHessianEnd hA - hessianEnd P π (hAs t)) B ∧
      ∀ (u : smoothPaths M) t, linearizedOperator P π As u t = timeDeriv (u : PairPath M) t +
        toPair ((extendedHessianEnd hA - hessianEnd P π (hAs t) : End ℝ (PairFields e))
          (smoothField e u t) -
          extendedHessianEnd hA (smoothField e u t)) := by
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_deformed P π hAs hdiff (s := fun _ => 0)
    (isBddSmooth_of_eventually_const contDiff_const (fun _ _ => rfl) fun _ _ => rfl)
  have heq := pathOperator_eq_deformedTerm P π hA hAs (fun _ => 0)
  simp only [deformedTerm, zero_smul, add_zero] at hB heq
  refine ⟨B, hB, fun u t => ?_⟩
  rw [← heq]
  show _ - _ = _ + deformedOperator _ _ _
  simp [deformedOperator, sub_eq_add_neg]

end FarTopology.InstantonClosed.Cylinder
