/-
Gauge transformations leave the spectral flow of the shifted Hessians alone.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SmallShift
import Canon.Lemmas.InstantonFloer.Closed.GradientCovariance
import Canon.Lemmas.SpectralFlow.Conjugation

/-!
# Gauge conjugation of the spectral flow

A gauge transformation conjugates the Hessians, so it carries the eigenspaces along. Hence the
flow from a connection to its transform is the flow from the trivial connection to its transform.

## Main results

* `FarTopology.InstantonClosed.isSpectralFlow_gaugeTransform`: the flow of a transformed path.
* `FarTopology.InstantonClosed.isSpectralFlow_loop`: the flow of a loop is free of its base.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {g : M → ℍ[ℝ]}

/-- Conjugation of pairs by the inverse of a gauge transformation. -/
def conjPairEquiv (hg : g ∈ gaugeGroup M) : Pair M ≃ₗ[ℝ] Pair M where
  toFun u := (fun x => star (g x) * u.1 x * g x, fun a x => star (g x) * u.2 a x * g x)
  map_add' u v := by ext <;> simp [mul_add, add_mul]
  map_smul' c u := by ext <;> simp
  invFun u := (fun x => g x * u.1 x * star (g x), fun a x => g x * u.2 a x * star (g x))
  left_inv u := by
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      simp [← mul_assoc, mul_star_of_mem_gaugeGroup hg, mul_assoc _ (g x) (star (g x))]
  right_inv u := by
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      simp [← mul_assoc, star_mul_of_mem_gaugeGroup hg, mul_assoc _ (star (g x)) (g x)]

/-- A transformed path is a path. -/
theorem isPath_gaugeTransform (hg : g ∈ gaugeGroup M) {A A' : Form M} {B : ℝ → Form M}
    (hB : IsPath A A' B) :
    IsPath (gaugeTransform e g A) (gaugeTransform e g A') fun t => gaugeTransform e g (B t) := by
  refine ⟨by simp only [hB.1], by simp only [hB.2.1],
    fun t => isConnection_gaugeTransform e hg (hB.2.2.1 t), fun a => ?_⟩
  have hmul := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).isBoundedBilinearMap.contDiff (n := ∞)
  have hgs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => star (g p.2) :=
    (star_mem_gaugeGroup hg).1.comp contMDiff_snd
  simp only [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg]
  exact (hmul.comp_contMDiff ((hmul.comp_contMDiff (hgs.prodMk_space (hB.2.2.2 a))).prodMk_space
    (hg.1.comp contMDiff_snd))).add
    (hmul.comp_contMDiff (hgs.prodMk_space ((e.contMDiff_deriv a hg.1).comp contMDiff_snd)))

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M] (P : PerturbationFamily e)
  (π : P.Element) (δ : ℝ)

/-- The eigenvectors of the shifted Hessian are the smooth pairs that it scales. -/
theorem mem_eigenspace_shiftedHessian_iff {A : Form M} (hA : IsConnection A) {μ : ℝ} {u : Pair M} :
    u ∈ SpectralFlow.eigenspace (shiftedHessian P π δ A) μ ↔
      IsSmoothPair u ∧ hessian P π A u - δ • u = μ • u := by
  rw [eigenspace_shiftedHessian P π δ hA, Submodule.mem_map]
  refine ⟨?_, fun ⟨hu, h⟩ => ⟨ofPair e u hu, ?_, toPair_ofPair u hu⟩⟩
  · rintro ⟨v, hv, rfl⟩
    rw [SpectralFlow.mem_eigenspace_toPMap_iff] at hv
    exact ⟨isSmoothPair_toPair v, by rw [← toPair_shiftedEnd P π δ hA, hv, map_smul]⟩
  · rw [SpectralFlow.mem_eigenspace_toPMap_iff]
    exact toPair_injective (by rw [toPair_shiftedEnd, map_smul, toPair_ofPair, h])

/-- A gauge transformation carries the eigenspaces along. -/
theorem eigenspace_shiftedHessian_gaugeTransform (hg : g ∈ gaugeGroup M) {A : Form M}
    (hA : IsConnection A) (μ : ℝ) :
    SpectralFlow.eigenspace (shiftedHessian P π δ (gaugeTransform e g A)) μ =
      (SpectralFlow.eigenspace (shiftedHessian P π δ A) μ).map
        (conjPairEquiv hg : Pair M →ₗ[ℝ] Pair M) := by
  have hcov : ∀ u, IsSmoothPair u →
      hessian P π (gaugeTransform e g A) (conjPairEquiv hg u) =
        conjPairEquiv hg (hessian P π A u) :=
    fun u hu => hessian_gaugeTransform P π hg hA hu
  have hiff : ∀ u, IsSmoothPair u →
      (hessian P π (gaugeTransform e g A) (conjPairEquiv hg u) - δ • conjPairEquiv hg u =
          μ • conjPairEquiv hg u ↔ hessian P π A u - δ • u = μ • u) := fun u hu => by
    rw [hcov u hu, ← map_smul, ← map_sub, ← map_smul, (conjPairEquiv hg).injective.eq_iff]
  ext v
  obtain ⟨u, rfl⟩ := (conjPairEquiv hg).surjective v
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
    mem_eigenspace_shiftedHessian_iff P π δ hA,
    mem_eigenspace_shiftedHessian_iff P π δ (isConnection_gaugeTransform e hg hA)]
  refine ⟨fun h => ?_, fun h => ⟨h.1.gaugeConj hg, (hiff u h.1).2 h.2⟩⟩
  have hu : IsSmoothPair u := by
    have := h.1.gaugeConj (star_mem_gaugeGroup hg)
    convert this using 1
    exact ((conjPairEquiv hg).symm_apply_apply u).symm.trans (by simp [conjPairEquiv])
  exact ⟨hu, (hiff u hu).1 h.2⟩

/-- **The flow of a transformed path** is that of the path. -/
theorem isSpectralFlow_gaugeTransform (hg : g ∈ gaugeGroup M) {B : ℝ → Form M}
    (hB : ∀ t, IsConnection (B t)) {α β : ℝ} {n : ℤ}
    (h : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) α β n) :
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (gaugeTransform e g (B t))) α β n :=
  h.of_eigenspace_eq_map (conjPairEquiv hg)
    fun t μ => eigenspace_shiftedHessian_gaugeTransform P π δ hg (hB t) μ

variable [T2Space M]

/-- **The flow of a loop does not depend on its base.** -/
theorem isSpectralFlow_loop (hg : g ∈ gaugeGroup M) {A : Form M} {B L : ℝ → Form M}
    (hB : IsPath A (gaugeTransform e g A) B) (hL : IsPath 0 (gaugeTransform e g 0) L) {n : ℤ}
    (h : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (L t)) 0 1 n) :
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n := by
  have hA : IsConnection A := hB.1 ▸ hB.2.2.1 0
  have hS := isPath_segment isConnection_trivial hA
  have hT := isPath_gaugeTransform (e := e) hg hS
  have hall := isPath_segment isConnection_trivial (isConnection_gaugeTransform e hg hA)
  obtain ⟨s, hs⟩ := exists_isSpectralFlow_shiftedHessian P π δ hS
  obtain ⟨m, hm⟩ := exists_isSpectralFlow_shiftedHessian P π δ hB
  have h1 := isSpectralFlow_shiftedHessian_add P π δ hS hB hall hs hm
  have h2 := isSpectralFlow_shiftedHessian_add P π δ hL hT hall h
    (isSpectralFlow_gaugeTransform P π δ hg hS.2.2.1 hs)
  obtain rfl : m = n := by have := h1.unique h2; omega
  exact hm

end FarTopology.InstantonClosed

end
