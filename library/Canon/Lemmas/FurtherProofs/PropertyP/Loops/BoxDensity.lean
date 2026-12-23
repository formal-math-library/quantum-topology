/-
Integrals over a box of a framed three-manifold in coordinates.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerVolume
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Integrals over a box

Let `φ` be a local diffeomorphism from time and plane to a framed three-manifold.  An integral with
a density which is supported near the point `φ 0` is an integral over time and plane with another
density.

## Main results

* `FurtherProofs.PropertyP.layerJacobian_ne_zero`: the Jacobian does not vanish.
* `FurtherProofs.PropertyP.exists_box_density`: the density.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set MeasureTheory InstantonFloer.Closed FarTopology.InstantonClosed.Casson

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {φ : ℝ × EuclideanSpace ℝ (Fin 2) → N}

/-- The Jacobian of a local diffeomorphism does not vanish. -/
theorem layerJacobian_ne_zero {t : ℝ × EuclideanSpace ℝ (Fin 2)}
    (hφ : Function.Injective (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) φ t)) :
    layerJacobian f φ t ≠ 0 := fun h => by
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine hv ?_
  set w := ∑ i, v i • layerVec i
  have h1 : ∀ a, layerCoeff f φ t w a = 0 := fun a => by
    let C : ℝ × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      (show EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ from f.isFrame.coeff a (φ t)).comp
        (show ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) φ t).toLinearMap
    have h1 : ∑ i, layerCoeff f φ t (layerVec i) a * v i = 0 := congrFun h0 a
    refine (map_sum C _ _).trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1)
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  have h2 : mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) φ t w = 0 := by
    refine (f.isFrame.toBasisAt (mem_univ (φ t))).ext_elem fun a => ?_
    rw [map_zero]
    exact (f.isFrame.coeff_apply_of_mem (mem_univ _) (fun _ => _) a).symm.trans (h1 a)
  have h3 : w = 0 := hφ (h2.trans (map_zero _).symm)
  have h4 := congrArg Prod.fst h3
  have h5 := congrArg Prod.snd h3
  simp only [w, Fin.sum_univ_three, layerVec] at h4 h5
  ext i
  fin_cases i
  · simpa using h4
  · simpa using congrFun (congrArg WithLp.ofLp h5) 0
  · simpa using congrFun (congrArg WithLp.ofLp h5) 1

variable [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]

/-- **Integrals near a point** in coordinates. -/
theorem exists_box_density
    (hφ : IsLocalDiffeomorph 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ) :
    ∃ U : Set N, IsOpen U ∧ φ 0 ∈ U ∧ ∀ χ : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ → tsupport χ ⊆ U →
      ∃ ρ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
        (∀ t, 1 / 2 ≤ ‖t.2‖ → ρ t = 0) ∧ ∀ F : N → ℝ, ContinuousOn F (range φ) →
          ∫ x, χ x * F x ∂Manifold.frameVolume f.toFun = ∫ t, ρ t * F (φ t) := by
  obtain ⟨T, hTv, hT⟩ := exists_coordEquiv
  have hs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ := hφ.contMDiff
  have hJ : ∀ t, layerJacobian f φ t ≠ 0 := fun t =>
    layerJacobian_ne_zero ((hφ t).mfderivToContinuousLinearEquiv (by simp)).injective
  obtain ⟨Φ, h0, hΦ⟩ := hφ 0
  set W := Φ.source ∩ (univ ×ˢ Metric.ball 0 (1 / 2)) ∩
    φ ⁻¹' (chartAt (EuclideanSpace ℝ (Fin 3)) (φ 0)).source
  have hW : IsOpen W := (Φ.open_source.inter (isOpen_univ.prod Metric.isOpen_ball)).inter
    ((chartAt _ _).open_source.preimage hs.continuous)
  have hU : IsOpen (φ '' W) := isOpen_image_of_jacobian_ne_zero T hT hs hW fun t _ => hJ t
  have hinj : InjOn φ W := fun s hs t ht h => Φ.toPartialEquiv.injOn hs.1.1 ht.1.1
    ((hΦ hs.1.1).symm.trans (h.trans (hΦ ht.1.1)))
  refine ⟨φ '' W, hU, ⟨0, ⟨⟨h0, by simp⟩, mem_chart_source _ _⟩, rfl⟩, fun χ hχ hχU => ?_⟩
  -- the compact set over the support
  set K := Φ.symm '' tsupport χ
  have hΦK : tsupport χ ⊆ Φ.target := fun x hx => by
    obtain ⟨t, ht, rfl⟩ := hχU hx
    rw [hΦ ht.1.1]
    exact Φ.map_source' ht.1.1
  have hK : IsCompact K := (isClosed_tsupport χ).isCompact.image_of_continuousOn
    (Φ.symm.contMDiffOn.continuousOn.mono hΦK)
  have hmem : ∀ t ∈ W, φ t ∈ tsupport χ → t ∈ K := fun t ht h => ⟨φ t, h, by
    rw [hΦ ht.1.1]
    exact Φ.left_inv' ht.1.1⟩
  set ρ := W.indicator fun t => |layerJacobian f φ t| * χ (φ t) with hρ
  have hρ0 : ∀ t ∉ K, ρ t = 0 := fun t ht => by
    by_cases htW : t ∈ W
    · rw [hρ, indicator_of_mem htW, image_eq_zero_of_notMem_tsupport fun h => ht (hmem t htW h),
        mul_zero]
    · exact indicator_of_notMem htW _
  have hKW : K ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hχU hx
    rw [hΦ ht.1.1, show Φ.symm (Φ t) = t from Φ.left_inv' ht.1.1]
    exact ht
  have hJs : ContDiff ℝ ∞ (layerJacobian f φ) := by
    have h := fun a i => contDiff_layerCoeff (e := f) hs (layerVec i) a
    unfold layerJacobian
    simp only [Matrix.det_fin_three, Matrix.of_apply]
    fun_prop
  refine ⟨ρ, contDiff_iff_contDiffAt.2 fun t => ?_, .intro hK hρ0, fun t ht => ?_, fun F hF => ?_⟩
  · by_cases htW : t ∈ W
    · refine ContDiffAt.congr_of_eventuallyEq (((contDiffAt_abs (hJ t)).comp t
        hJs.contDiffAt).mul (contMDiff_iff_contDiff.1 (hχ.comp hs)).contDiffAt) ?_
      filter_upwards [hW.mem_nhds htW] with u hu using indicator_of_mem hu _
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => htW (hKW h)] with u hu
        using hρ0 u hu
  · exact indicator_of_notMem (fun h => (mem_ball_zero_iff.1 h.1.2.2).not_ge ht) _
  · have hg : ContinuousOn (fun x => χ x * F x) (φ '' W) :=
      hχ.continuous.continuousOn.mul (hF.mono (image_subset_range φ W))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := φ '' W) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hχU h), zero_mul],
      setIntegral_image_eq T hT hs hTv hW.measurableSet hinj (by
        rintro _ ⟨t, ht, rfl⟩
        exact ht.2) (hg.aestronglyMeasurable hU.measurableSet),
      ← integral_indicator hW.measurableSet]
    refine integral_congr_ae (.of_forall fun t => ?_)
    by_cases ht : t ∈ W
    · simp only [hρ, indicator_of_mem ht, mul_assoc]
    · simp only [hρ, indicator_of_notMem ht, zero_mul]

end FurtherProofs.PropertyP
