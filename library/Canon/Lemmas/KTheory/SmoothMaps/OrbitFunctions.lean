/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.CompactFamily
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Functions on orbits

A smooth function on a manifold with an action of a compact Lie group gives an equivariant smooth
map of the manifold to the square integrable functions on the group.

## Main results

* `KTheory.SmoothMaps.exists_squareIntegrable`: the map to a unitary representation.
-/

open Filter Function Topology Metric Manifold Set MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

namespace KTheory.SmoothMaps

variable {m : ℕ} {G M V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [MulAction G M]
  [ContinuousSMul G M] [NormedAddCommGroup V]

/-- Near each point a manifold has smooth coordinates whose inverse is defined on the whole
Euclidean space. -/
theorem exists_contMDiff_symm [IsManifold (𝓡 m) ∞ M] (z : M) :
    ∃ ψ : EuclideanSpace ℝ (Fin m) → M,
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (𝓡 m) ∞ ψ ∧
        ∀ᶠ y in 𝓝 z, ψ (extChartAt (𝓡 m) z y) = y := by
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 (extChartAt_target_mem_nhds (I := 𝓡 m) z)
  let χ : ContDiffBump (extChartAt (𝓡 m) z z) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let s (p : EuclideanSpace ℝ (Fin m)) := extChartAt (𝓡 m) z z + χ p • (p - extChartAt (𝓡 m) z z)
  have hs : ContDiff ℝ ∞ s := contDiff_const.add (χ.contDiff.smul (contDiff_id.sub contDiff_const))
  have hst (p) : s p ∈ (extChartAt (𝓡 m) z).target := hrt <| by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg χ.nonneg]
    by_cases hp : p ∈ ball (extChartAt (𝓡 m) z z) r
    · exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans_lt (mem_ball_iff_norm.1 hp)
    · rw [χ.zero_of_le_dist (not_lt.1 hp), zero_mul]
      exact hr
  refine ⟨(extChartAt (𝓡 m) z).symm ∘ s,
    (contMDiffOn_extChartAt_symm z).comp_contMDiff hs.contMDiff hst, ?_⟩
  filter_upwards [(continuousAt_extChartAt (I := 𝓡 m) z).eventually χ.eventuallyEq_one,
    extChartAt_source_mem_nhds (I := 𝓡 m) z] with y hy hys
  have : s (extChartAt (𝓡 m) z y) = extChartAt (𝓡 m) z y := by
    simp only [s]
    rw [hy, Pi.one_apply, one_smul, add_sub_cancel]
  rw [comp_apply, this, (extChartAt (𝓡 m) z).left_inv hys]

variable (G) in
/-- The function `g ↦ e (g⁻¹ y)` on the group. -/
def orbitFunction {e : M → V} (he : Continuous e) (y : M) : C(G, V) :=
  ⟨fun g => e (g⁻¹ • y), he.comp (continuous_inv.smul continuous_const)⟩

/-- It depends smoothly on the point. -/
theorem contMDiff_orbitFunction [NormedSpace ℝ V] [IsManifold (𝓡 m) ∞ M] [CompactSpace G] (k : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) G] [LieGroup (𝓡 k) ∞ G]
    [ContMDiffSMul (𝓡 k) (𝓡 m) ∞ G M] {e : M → V} (he : ContMDiff (𝓡 m) 𝓘(ℝ, V) ∞ e) :
    ContMDiff (𝓡 m) 𝓘(ℝ, C(G, V)) ∞ (orbitFunction G he.continuous) := fun z => by
  obtain ⟨ψ, hψ, hz⟩ := exists_contMDiff_symm (m := m) z
  have h1 : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin m)).prod (𝓡 k)) 𝓘(ℝ, V) ∞
      fun q : EuclideanSpace ℝ (Fin m) × G => e (q.2⁻¹ • ψ q.1) :=
    he.comp (ContMDiff.smul (I := 𝓡 k) (I' := 𝓡 m) contMDiff_snd.inv (hψ.comp contMDiff_fst))
  have h2 : ContDiff ℝ ∞ fun p => orbitFunction G he.continuous (ψ p) :=
    Manifold.contDiff_of_contMDiff (f := fun p g => e (g⁻¹ • ψ p)) h1 continuous_id fun _ _ => rfl
  refine (h2.contMDiff.contMDiffAt.comp z
    (contMDiffAt_extChartAt (x := z))).congr_of_eventuallyEq ?_
  filter_upwards [hz] with y hy
  rw [comp_apply, hy]

/-- The translations of the square integrable maps on a group. -/
private def leftTranslation [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulLeftInvariant] [NormedSpace ℂ V] :
    G →* (Lp V 2 μ →L[ℂ] Lp V 2 μ) where
  toFun g := LinearMap.mkContinuous
    { toFun := fun f => DomMulAct.mk g⁻¹ • f
      map_add' := fun f f' => smul_add _ f f'
      map_smul' := fun c f => smul_comm _ c f } 1 fun f => by simp
  map_one' := by
    ext1 f
    simp
  map_mul' g h := by
    ext1 f
    simp [mul_smul]

/-- **Square integrable functions on orbits.**  A smooth map of the manifold to an inner product
space gives an equivariant smooth map to a unitary representation, which is injective or an
immersion where the given map is. -/
theorem exists_squareIntegrable [InnerProductSpace ℂ V] [CompleteSpace V]
    [SecondCountableTopology V] [IsManifold (𝓡 m) ∞ M] [CompactSpace G] (k : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) G] [LieGroup (𝓡 k) ∞ G]
    [ContMDiffSMul (𝓡 k) (𝓡 m) ∞ G M] {e : M → V} (he : ContMDiff (𝓡 m) 𝓘(ℝ, V) ∞ e) :
    ∃ (𝓗 : Type) (_ : NormedAddCommGroup 𝓗) (_ : InnerProductSpace ℂ 𝓗) (_ : CompleteSpace 𝓗)
      (W : G →* (𝓗 →L[ℂ] 𝓗)) (F : M → 𝓗),
      (∀ v, Continuous fun g => W g v) ∧ (∀ g v, ‖W g v‖ = ‖v‖) ∧ ContMDiff (𝓡 m) 𝓘(ℝ, 𝓗) ∞ F ∧
        (∀ g y, F (g • y) = W g (F y)) ∧ (∀ x y, F x = F y → e x = e y) ∧
          ∀ y, Injective (mvfderiv (𝓡 m) e y) → Injective (mvfderiv (𝓡 m) F y) := by
  borelize G
  let μ : Measure G := Measure.haarMeasure ⊤
  have hprob : IsProbabilityMeasure μ :=
    ⟨by simpa [μ] using Measure.haarMeasure_self (G := G) (K₀ := ⊤)⟩
  have hfact : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have hreg : μ.IsOpenPosMeasure := inferInstance
  let T : C(G, V) →L[ℂ] Lp V 2 μ := ContinuousMap.toLp 2 μ ℂ
  have hT : Injective T := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ
  have h1 (y : M) : orbitFunction G he.continuous y 1 = e y := by
    change e (1⁻¹ • y) = e y
    rw [inv_one, one_smul]
  have ho := contMDiff_orbitFunction (G := G) k he
  refine ⟨Lp V 2 μ, inferInstance, inferInstance, inferInstance, leftTranslation μ,
    fun y => T (orbitFunction G he.continuous y),
    fun f => (DomMulAct.continuous_mk.comp continuous_inv).smul continuous_const,
    fun g f => DomMulAct.norm_smul_Lp _ _, (T.restrictScalars ℝ).contDiff.contMDiff.comp ho,
    fun g y => ?_, fun x y h => ?_, fun y hy => ?_⟩
  · have hb : leftTranslation μ g (T (orbitFunction G he.continuous y)) =ᵐ[μ]
        fun h => T (orbitFunction G he.continuous y) (g⁻¹ * h) := DomMulAct.smul_Lp_ae_eq _ _
    refine Lp.ext ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ
      (orbitFunction G he.continuous (g • y)), hb,
      (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (orbitFunction G he.continuous y))]
      with h a b c
    refine a.trans (Eq.trans ?_ (b.trans c).symm)
    change e (h⁻¹ • g • y) = e ((g⁻¹ * h)⁻¹ • y)
    rw [mul_inv_rev, inv_inv, mul_smul]
  · exact (h1 x).symm.trans ((DFunLike.congr_fun (hT h) 1).trans (h1 y))
  · have hd := (ho.mdifferentiableAt (x := y) (by simp)).hasMFDerivAt
    have hF := (((T.restrictScalars ℝ).hasMFDerivAt (x := orbitFunction G he.continuous y)).comp y
      hd).mfderiv
    have hE := (((ContinuousMap.evalCLM ℝ (1 : G)).hasMFDerivAt
      (x := orbitFunction G he.continuous y)).comp y hd).mfderiv
    have hc : ContinuousMap.evalCLM ℝ (1 : G) ∘ orbitFunction G he.continuous = e := funext h1
    rw [hc] at hE
    refine (injective_iff_map_eq_zero _).2 fun ξ hξ => (injective_iff_map_eq_zero _).1 hy ξ ?_
    have h2 : T (mvfderiv (𝓡 m) (orbitFunction G he.continuous) y ξ) = 0 :=
      (DFunLike.congr_fun hF ξ).symm.trans hξ
    have h3 : mvfderiv (𝓡 m) (orbitFunction G he.continuous) y ξ = 0 :=
      hT (h2.trans (map_zero T).symm)
    exact (DFunLike.congr_fun hE ξ).trans (DFunLike.congr_fun h3 1)

end KTheory.SmoothMaps
