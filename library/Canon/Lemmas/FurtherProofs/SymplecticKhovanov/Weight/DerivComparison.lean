/-
The derivatives of a smooth map and of an immersion.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Bounds.TamedSolution

/-!
# Comparison of derivatives

On a compact set the derivative of a smooth map into a normed space is bounded by that of an
immersion of a neighbourhood.

## Main results

* `SeidelSmith.derivAt_eq_chart`: the derivative in a chart.
* `SeidelSmith.exists_norm_derivAt_le`, `SeidelSmith.exists_norm_fderiv_comp_le`: the comparison.
-/

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {e : X → W} {g : X → V} {U K : Set X} (hU : IsOpen U)
  (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e U)

include hU he

section Chart

variable {φ : OpenPartialHomeomorph X E} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) {x : X}
  (hx : x ∈ φ.source) (hxU : x ∈ U)

include hφ hx hxU

/-- The derivative of a map in a chart. -/
theorem derivAt_eq_chart (a : TangentSpace 𝓘(ℝ, E) x) :
    derivAt e x a = fderiv ℝ (e ∘ φ.symm) (φ x) (derivAt φ x a) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ x :=
    (contMDiffAt_of_mem_maximalAtlas hφ hx).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ x) :=
    (contMDiffAt_symm_of_mem_maximalAtlas hφ (φ.map_source hx)).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, W) (e ∘ φ.symm) (φ x) := MDifferentiableAt.comp _ (by
    rw [φ.left_inv hx]
    exact ((he x hxU).contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)) h2
  have h4 : e =ᶠ[𝓝 x] (e ∘ φ.symm) ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds hx] with y hy
    simp [φ.left_inv hy]
  have h5 := h4.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, W))
  rw [mfderiv_comp x h3 h1, mfderiv_eq_fderiv] at h5
  exact congrArg (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] W => L a) h5

/-- In a chart the derivative of a smooth map is continuous. -/
theorem continuousAt_fderiv_chart : ContinuousAt (fderiv ℝ (e ∘ φ.symm) ∘ φ) x :=
  ((contMDiffOn_iff_contDiffOn.1 (he.comp ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono
    inter_subset_left) fun _ hy => hy.2)).continuousOn_fderiv_of_isOpen
      (φ.isOpen_inter_preimage_symm hU) (by simp)).continuousAt
    ((φ.isOpen_inter_preimage_symm hU).mem_nhds
      ⟨φ.map_source hx, by rwa [mem_preimage, φ.left_inv hx]⟩) |>.comp (φ.continuousAt hx)

end Chart

/-- **Comparison of derivatives.** On a compact part of an open set the derivative of a smooth map
is bounded by that of an immersion. -/
theorem exists_norm_derivAt_le [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X]
    (hg : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ g U)
    (hinj : ∀ x ∈ U, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) g x)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ a : TangentSpace 𝓘(ℝ, E) x,
      ‖derivAt e x a‖ ≤ C * ‖derivAt g x a‖ := by
  have hloc : ∀ x₀ ∈ K, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 x₀, ∀ a : TangentSpace 𝓘(ℝ, E) x,
      ‖derivAt e x a‖ ≤ C * ‖derivAt g x a‖ := fun x₀ hx₀ => by
    set φ := chartAt E x₀
    have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X := IsManifold.chart_mem_maximalAtlas x₀
    have hx₀' : x₀ ∈ φ.source := mem_chart_source E x₀
    have hx₀U := hKU hx₀
    set A := fderiv ℝ (e ∘ φ.symm)
    set B := fderiv ℝ (g ∘ φ.symm)
    have hB0 : Injective (B (φ x₀)) := by
      have h1 : Injective (B (φ x₀) ∘ derivAt (E := E) φ x₀) := fun a b hab => hinj x₀ hx₀U
        ((derivAt_eq_chart hU hg hφ hx₀' hx₀U a).trans
          (hab.trans (derivAt_eq_chart hU hg hφ hx₀' hx₀U b).symm))
      exact h1.of_comp_right (LinearMap.injective_iff_surjective
        (f := (show E →L[ℝ] E from derivAt φ x₀).toLinearMap) |>.1 h1.of_comp)
    obtain ⟨c, hc, hcB⟩ := (B (φ x₀) : E →ₗ[ℝ] V).exists_antilipschitzWith
      (LinearMap.ker_eq_bot.2 hB0)
    have hc' : (0 : ℝ) < c := hc
    refine ⟨2 * c * (‖A (φ x₀)‖ + 1), by positivity, ?_⟩
    filter_upwards [(continuousAt_fderiv_chart hU he hφ hx₀' hx₀U).eventually
        (ball_mem_nhds _ one_pos), (continuousAt_fderiv_chart hU hg hφ hx₀' hx₀U).eventually
        (ball_mem_nhds _ (by positivity : 0 < (2 * (c : ℝ))⁻¹)), hU.mem_nhds hx₀U,
      φ.open_source.mem_nhds hx₀'] with x hxA hxB hxU hx a
    rw [derivAt_eq_chart hU he hφ hx hxU, derivAt_eq_chart hU hg hφ hx hxU]
    set b : E := derivAt φ x a
    have h1 : ‖A (φ x) b‖ ≤ (‖A (φ x₀)‖ + 1) * ‖b‖ := ((A (φ x)).le_opNorm b).trans
      (mul_le_mul_of_nonneg_right (by
        linarith [norm_le_norm_add_norm_sub (A (φ x₀)) (A (φ x)),
          dist_eq_norm' (A (φ x)) (A (φ x₀)), show dist (A (φ x)) (A (φ x₀)) < 1 from hxA])
        (norm_nonneg b))
    have h2 : ‖b‖ ≤ c * ‖B (φ x₀) b‖ := by simpa using hcB.le_mul_norm_sub b 0
    have h3 : ‖B (φ x₀) b‖ ≤ ‖B (φ x) b‖ + (2 * (c : ℝ))⁻¹ * ‖b‖ := by
      have h4 : ‖(B (φ x) - B (φ x₀)) b‖ ≤ (2 * (c : ℝ))⁻¹ * ‖b‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (by
          rw [← dist_eq_norm]
          exact hxB.le) (norm_nonneg b))
      rw [sub_apply] at h4
      linarith [norm_le_norm_add_norm_sub (B (φ x) b) (B (φ x₀) b)]
    have h5 : ‖b‖ ≤ 2 * c * ‖B (φ x) b‖ := by
      have h6 : c * ((2 * (c : ℝ))⁻¹ * ‖b‖) = ‖b‖ / 2 := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left h3 hc'.le]
    calc ‖A (φ x) b‖ ≤ (‖A (φ x₀)‖ + 1) * ‖b‖ := h1
      _ ≤ (‖A (φ x₀)‖ + 1) * (2 * c * ‖B (φ x) b‖) := by gcongr
      _ = _ := by ring
  choose! C hC0 hC using hloc
  obtain ⟨s, hs, hcov⟩ := hK.elim_nhds_subcover _ hC
  refine ⟨∑ i ∈ s, C i, Finset.sum_nonneg fun i hi => hC0 i (hs i hi), fun x hx v => ?_⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcov hx)
  exact (hxi v).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j hj => hC0 j (hs j hj)) hi) (norm_nonneg _))

/-- The same comparison along maps of a normed space. -/
theorem exists_norm_fderiv_comp_le [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X]
    (hg : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ g U)
    (hinj : ∀ x ∈ U, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) g x)) (hK : IsCompact K) (hKU : K ⊆ U)
    (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] : ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : B → X) (z : B),
      v z ∈ K → MDifferentiableAt 𝓘(ℝ, B) 𝓘(ℝ, E) v z →
        ‖fderiv ℝ (e ∘ v) z‖ ≤ C * ‖fderiv ℝ (g ∘ v) z‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_derivAt_le hU he hg hinj hK hKU
  refine ⟨C, hC, fun v z hz hv => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_⟩
  have hx := hU.mem_nhds (hKU hz)
  have h1 : fderiv ℝ (e ∘ v) z b = derivAt e (v z) (mfderiv 𝓘(ℝ, B) 𝓘(ℝ, E) v z b) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp z (((he _ (hKU hz)).contMDiffAt hx).mdifferentiableAt
      (by simp)) hv]
    rfl
  have h2 : fderiv ℝ (g ∘ v) z b = derivAt g (v z) (mfderiv 𝓘(ℝ, B) 𝓘(ℝ, E) v z b) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp z (((hg _ (hKU hz)).contMDiffAt hx).mdifferentiableAt
      (by simp)) hv]
    rfl
  rw [h1]
  refine (h _ hz _).trans ?_
  rw [← h2, mul_assoc]
  gcongr
  exact ContinuousLinearMap.le_opNorm _ b

end SeidelSmith
