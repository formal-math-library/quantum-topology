/-
Comparison and complex structures of the operators of linear equations on punctured surfaces.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.TermFredholm
import Canon.Lemmas.FloerApplications.Taubes.Systems.Signs
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ComplexSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedOperators

/-!
# The operators of linear equations on surfaces

The operators of two linear equations on a punctured surface with the same limits and the same terms
of order one differ by a compact operator. Complex linear terms give complex linear operators.

## Main results

* `FarFloer.Taubes.termOperator_sub_mem_approximable_of_hasEndLoops`,
  `FarFloer.Taubes.SurfaceSystem.IsRegular.corner_sub_mem`: equations with the same limits.
* `FarFloer.Taubes.termOperator_comp_jetsI`: complex linear equations.
-/

universe u

open Complex EmbeddedContact Filter Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot
open FurtherProofs.PropertyP (approximable mem_approximable_of_isCompactOperator)
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {Y : v.Domain → ℂ} (hY : IsSurfaceField v σ l Y)
  {B B' : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} (hB : IsBoundedTerm v B) (hB' : IsBoundedTerm v B')

/-- Terms with the same limits, whose parts of order one agree, have comparable operators. -/
theorem termOperator_sub_mem_approximable_of_hasEndLoops [CompactSpace v.Domain]
    {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
    (h : HasEndLoops σ l A B) (h' : HasEndLoops σ l A B')
    (h0 : ∀ z ∈ v.interior, ∀ P, B z (0, P) = B' z (0, P)) :
    termOperator hY hB - termOperator hY hB' ∈ approximable (SobolevField hY) (SquareField hY) := by
  obtain ⟨hP, h1⟩ := SeibergWitten.VortexSurface.exists_termOperator_sub_eq hY hB hB'
    (P := fun z => (B' z - B z).comp (.inl ℝ ℂ (ℂ × ℂ))) fun z hz => by
      refine ContinuousLinearMap.ext fun q => ?_
      have h1 : (B' z - B z) (0, q.2) = 0 := sub_eq_zero.2 (h0 z hz q.2).symm
      have h2 : (B' z - B z) q = (B' z - B z) (q.1, 0) + (B' z - B z) (0, q.2) := by
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      rw [h2, h1, add_zero]
      rfl
  rw [h1]
  obtain ⟨N, hN⟩ := exists_isHeight v σ fun p => (σ p : ℤ)
  have hτ := hN.isExhaustion hY
  refine mem_approximable_of_isCompactOperator ((MetricBundle.trivial (surfaceMetric hY)
    ℂ).isCompactOperator_comp_jetValue hτ.contMDiff hτ.isCompact_le fun ε hε => ?_)
  obtain ⟨R, hR⟩ := hN.exists_forall_lt (P := fun z => ∀ w : ℂ, ‖(B' z - B z) (w, 0)‖ ≤ ε * ‖w‖)
    fun p hp => by
      filter_upwards [h p hp (ε / 2) (half_pos hε), h' p hp (ε / 2) (half_pos hε)] with z h2 h3 w
      have h4 : endTurn v p (σ p) (l p) z * (B' z - B z) (w, 0) =
          (endTurn v p (σ p) (l p) z * B' z (w, 0) + A p (endCoordinate v p (σ p) z).im w) -
            (endTurn v p (σ p) (l p) z * B z (w, 0) + A p (endCoordinate v p (σ p) z).im w) := by
        rw [_root_.sub_apply]
        ring
      rw [← one_mul ‖(B' z - B z) (w, 0)‖, ← norm_endTurn (l p) z, ← norm_mul, h4]
      have h5 := h2 (w, 0)
      have h6 := h3 (w, 0)
      simp only [Prod.norm_mk, norm_zero, norm_nonneg, sup_of_le_left] at h5 h6
      refine (norm_sub_le _ _).trans ((add_le_add h6 h5).trans_eq (by ring))
  refine ⟨R, fun f hf => norm_fieldMulL_apply_le hP f ?_⟩
  filter_upwards [hf] with z hz hfz
  refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun w => ?_
  exact hR z z.2 (not_le.1 fun h => hfz (hz h)) w

/-- Regular systems with the same limits, whose parts of order one agree, are comparable. -/
theorem SurfaceSystem.IsRegular.corner_sub_mem [CompactSpace v.Domain] {S S' : SurfaceSystem v}
    {κ κ' : ℝ} (h : S.IsRegular hY κ) (h' : S'.IsRegular hY κ') (hA : S.limit = S'.limit)
    (h0 : ∀ z ∈ v.interior, ∀ P, S.term z (0, P) = S'.term z (0, P)) :
    corner (S'.operator hY h'.isBoundedTerm) - corner (S.operator hY h.isBoundedTerm) ∈
      approximable (SobolevField hY) (SquareField hY) := by
  rw [operator, operator, corner_borderedBy, corner_borderedBy]
  exact termOperator_sub_mem_approximable_of_hasEndLoops hY _ _ h'.hasEndLoops
    (hA ▸ h.hasEndLoops) fun z hz P => (h0 z hz P).symm

/-- The multiplication by `i` on functions of class `L²_1` is a complex structure. -/
theorem jetsI_comp_jetsI_surface [CompactSpace v.Domain] :
    jetsI (surfaceMetric hY) ∘L jetsI (surfaceMetric hY) = -.id ℝ (SobolevField hY) :=
  comp_self_of_jetValue (ContinuousLinearMap.ext fun z => by simp [mulI, ← mul_assoc]) fun K =>
    Lp.ext ((MetricBundle.coeFn_jetValue_mapJets (isParallel_mulI (surfaceMetric hY)) K).trans
      (mulI.coeFn_compLpL _).symm)

/-- Complex linear terms have complex linear operators. -/
theorem termOperator_comp_jetsI (h : ∀ z ∈ v.interior, ∀ q : ℂ × ℂ × ℂ, B z (I • q) = I * B z q) :
    termOperator hY hB ∘L jetsI (surfaceMetric hY) =
      squareI (surfaceMetric hY) ∘L termOperator hY hB := by
  refine ContinuousLinearMap.ext fun K =>
    (termOperator_eq_iff hB (K := jetsI (surfaceMetric hY) K)).2 ?_
  have h1 : ∀ᵐ z ∂(surfaceMetric hY).volume,
      weakJet hY (jetsI (surfaceMetric hY) K) z = I • weakJet hY K z := by
    filter_upwards [MetricBundle.coeFn_jetValue_mapJets (isParallel_mulI (surfaceMetric hY)) K,
      MetricBundle.coeFn_jetGradient_mapJets (isParallel_mulI (surfaceMetric hY)) K] with z h1 h2
    exact Prod.ext h1 (Prod.ext (congrArg (· 0) h2) (congrArg (· 1) h2))
  have h2 : ∀ᵐ z ∂(surfaceMetric hY).volume,
      (weakJet hY K z).2.1 + I * (weakJet hY K z).2.2 =
        B z (weakJet hY K z) + termOperator hY hB K z := (termOperator_eq_iff hB).1 rfl
  filter_upwards [h1, mulI.coeFn_compLpL (termOperator hY hB K), h2] with z h1 h3 h2
  have h4 : (squareI (surfaceMetric hY) ∘L termOperator hY hB) K z =
      I * termOperator hY hB K z := h3
  rw [h1, h4, h z z.2, ← mul_add, ← h2, Prod.smul_snd, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    smul_eq_mul]
  ring

end FarFloer.Taubes
