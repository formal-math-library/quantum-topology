/-
Smooth functions with regular zeros that cross near a compact set.
-/
import Canon.Lemmas.FloerAnalysis.SS.MorseSard
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Wall functions

A continuous function on a compact three-manifold is close to a smooth one whose zeros are regular
and cross the boundary of a neighbourhood of a given closed set transversally: by Sard's theorem it
is enough to subtract small constants.

## Main results

* `FurtherProofs.NearSpheres.addHaar_image_not_surjective_mfderiv_eq_zero`: Sard's theorem.
* `FurtherProofs.NearSpheres.exists_wall_functions`: the functions.
-/

open Set Metric Function Topology MeasureTheory
open scoped Manifold ContDiff

namespace FurtherProofs.NearSpheres

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [CompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- **Sard's theorem** for maps of a compact three-manifold. -/
theorem addHaar_image_not_surjective_mfderiv_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (μ : Measure F)
    [μ.IsAddHaarMeasure] {f : N → F} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ f) :
    μ (f '' {x | ¬ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, F) f x)}) = 0 := by
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover (fun x : N => (chartAt _ x).source)
    fun x => chart_source_mem_nhds (EuclideanSpace ℝ (Fin 3)) x
  refine measure_mono_null (t := ⋃ x₀ ∈ s, (f ∘ (extChartAt (𝓡 3) x₀).symm) ''
    {z | z ∈ (extChartAt (𝓡 3) x₀).target ∧
      ¬ Surjective (fderiv ℝ (f ∘ (extChartAt (𝓡 3) x₀).symm) z)}) ?_
    ((measure_biUnion_null_iff s.countable_toSet).2 fun x₀ _ => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have hxs : x ∈ ⋃ x₀ ∈ s, (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).source := hs ▸ mem_univ x
    obtain ⟨x₀, hx₀, hxs⟩ := mem_iUnion₂.1 hxs
    have hx' : x ∈ (extChartAt (𝓡 3) x₀).source := by rwa [extChartAt_source]
    have hz := (extChartAt (𝓡 3) x₀).map_source hx'
    have hleft := (extChartAt (𝓡 3) x₀).left_inv hx'
    refine mem_iUnion₂.2 ⟨x₀, hx₀, extChartAt (𝓡 3) x₀ x, ⟨hz, fun h => hx ?_⟩,
      congrArg f hleft⟩
    rw [← mfderiv_eq_fderiv, mfderiv_comp (extChartAt (𝓡 3) x₀ x)
      (hf.mdifferentiableAt (by simp)) (((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hz)).mdifferentiableAt (by simp)), hleft] at h
    exact Surjective.of_comp h
  · have h : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, F) ∞
        (f ∘ (extChartAt (𝓡 3) x₀).symm) (extChartAt (𝓡 3) x₀).target :=
      hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)
    exact FloerAnalysis.MorseSard.addHaar_image_not_surjective_fderiv_eq_zero μ (r := 4)
      (by norm_num) (by rw [finrank_euclideanSpace_fin]; omega) (isOpen_extChartAt_target x₀)
      (contDiffOn_infty.1 (contMDiffOn_iff_contDiffOn.1 h) 4)

omit [CompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Subtracting a constant does not change the derivative. -/
theorem mfderiv_sub_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : N → F} {x : N}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, F) f x) (c : F) :
    mfderiv (𝓡 3) 𝓘(ℝ, F) (fun y => f y - c) x = mfderiv (𝓡 3) 𝓘(ℝ, F) f x :=
  (hf.hasMFDerivAt.sub (hasMFDerivAt_const c x)).mfderiv.trans (sub_zero _)

variable [T2Space N]

/-- **Wall functions.**  Near every continuous function there is a smooth one with regular zeros,
which cross the regular zeros of a second function that separates `A` from the outside of `V`. -/
theorem exists_wall_functions {A V : Set N} (hA : IsClosed A) (hV : IsOpen V) (hAV : A ⊆ V)
    {u : N → ℝ} (hu : Continuous u) {ε : ℝ} (hε : 0 < ε) :
    ∃ h σ : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ ∧
      (∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) ∧
      (∀ x, h x = 0 → σ x = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, σ y)) x)) ∧
      (∀ x ∈ A, 0 < σ x) ∧ (∀ x, 0 ≤ σ x → x ∈ V) ∧ ∀ x, |h x - u x| < ε := by
  obtain ⟨f, hf, -⟩ := hu.exists_contMDiff_approx (𝓡 3) ⊤ (ε := fun _ => ε / 2) continuous_const
    fun _ => half_pos hε
  obtain ⟨τ, hτ, -, hτ0, hτ1⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed (𝓡 3) (n := ⊤)
    hV.isClosed_compl hA (disjoint_compl_left_iff_subset.2 hAV)
  have hfτ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun x => (f x, τ x) := f.contMDiff.prodMk_space hτ
  have h1 := measure_eq_zero_iff_ae_notMem.1
    (addHaar_image_not_surjective_mfderiv_eq_zero (volume.prod volume) hfτ)
  have h2 : ∀ᵐ p : ℝ × ℝ, p.1 ∉ f '' {x | ¬ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x)} :=
    Measure.quasiMeasurePreserving_fst.ae (measure_eq_zero_iff_ae_notMem.1
      (addHaar_image_not_surjective_mfderiv_eq_zero volume f.contMDiff))
  obtain ⟨⟨c, s⟩, ⟨hp, hp'⟩, hc, hs⟩ := (Measure.dense_of_ae (h1.and h2)).exists_mem_open
    ((isOpen_Ioo (a := -(ε / 2)) (b := ε / 2)).prod (isOpen_Ioo (a := (0 : ℝ)) (b := 1)))
    ⟨(0, 1 / 2), ⟨by linarith, by linarith⟩, by norm_num⟩
  have hcrit : ∀ x, f x - c = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x) := fun x hx =>
    by_contra fun h => hp' ⟨x, h, sub_eq_zero.1 hx⟩
  refine ⟨fun x => f x - c, fun x => τ x - s, f.contMDiff.sub contMDiff_const,
    hτ.sub contMDiff_const, fun x hx h0 => ?_, fun x hx hx' => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x => ?_⟩
  · rw [mfderiv_sub_const (f.contMDiff.mdifferentiableAt (by simp))] at h0
    obtain ⟨v, hv⟩ := hcrit x hx (1 : ℝ)
    rw [h0] at hv
    exact zero_ne_one (show (0 : ℝ) = 1 from hv)
  · have h3 : (fun y => (f y - c, τ y - s)) = fun y => (f y, τ y) - (c, s) := rfl
    rw [h3, mfderiv_sub_const (hfτ.mdifferentiableAt (by simp))]
    exact by_contra fun h => hp ⟨x, h, Prod.ext (sub_eq_zero.1 hx) (sub_eq_zero.1 hx')⟩
  · simpa only [(hτ1 x).1 hx, sub_pos] using hs.2
  · by_contra h
    simp only [(hτ0 x).1 h, sub_nonneg] at hx
    exact hs.1.not_ge hx
  · have h3 := abs_lt.1 (hf x)
    exact abs_lt.2 ⟨by linarith [hc.1, hc.2], by linarith [hc.1, hc.2]⟩

end FurtherProofs.NearSpheres
