/-
A plane piece of a level surface is the middle of a chart.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.RegularLevelTube.Tube
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LevelPlane
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Thickened plane pieces of a surface

The flow along which a function grows with speed one makes a plane piece of its zero surface the
middle of a chart.

## Main results

* `exists_thickened_plane`
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {k : M → ℝ} {U : Set ℂ} {c : ℂ → M}

/-- **A plane piece of a regular level surface is the middle of a chart** whose third coordinate has
the sign of the function. -/
theorem exists_thickened_plane (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hreg : ∀ p, k p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k p ≠ 0) (hc : IsLevelPlane k U c) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℝ) M, ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target ∧
      (∀ z ∈ U, (z, 0) ∈ e.source ∧ e (z, 0) = c z) ∧
      ∀ q ∈ e.source, q.1 ∈ U ∧ SignType.sign (k (e q)) = SignType.sign q.2 := by
  have hK : IsCompact {x : M | Fin 1 → |k x| ≤ 1} := by
    simp only [forall_const]
    exact (isClosed_le hk.continuous.abs continuous_const).isCompact
  obtain ⟨δ, Θ, hδ, -, hΘ, hΘ0, hΘadd, hΘk⟩ := exists_flows_dual (I := 𝓡 3) (j := 1)
    (f := fun _ => k) (fun _ => hk) one_pos hK (fun _ _ => BoundarylessManifold.isInteriorPoint)
    fun x hx w => by
      let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x
      obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := by
        by_contra! h
        exact hreg x (hx 0) (ContinuousLinearMap.ext h)
      refine ⟨(w 0 / D v) • v, fun l => (map_smul D _ _).trans ?_⟩
      rw [Subsingleton.elim l 0, smul_eq_mul, div_mul_cancel₀ _ hv]
  let F : ℂ × ℝ → M := fun q => Θ 0 q.2 (c q.1)
  let W : Set (ℂ × ℝ) := U ×ˢ Ioo (-δ) δ
  have hW : IsOpen W := hc.isOpen.prod isOpen_Ioo
  have hF : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ F W :=
    (hΘ 0).comp_contMDiffOn (contDiff_snd.contMDiff.contMDiffOn.prodMk
      (hc.contMDiffOn.comp contDiff_fst.contMDiff.contMDiffOn fun q hq => hq.1))
  have hkF : ∀ q ∈ W, k (F q) = q.2 := fun q hq => by
    have h := hΘk 0 q.2 (c q.1) (fun _ => by rw [hc.apply_eq_zero _ hq.1, abs_zero]; exact hδ)
      (by rw [hc.apply_eq_zero _ hq.1, zero_add]; exact abs_lt.2 hq.2) 0
    rwa [hc.apply_eq_zero _ hq.1, zero_add, Pi.single_eq_same] at h
  have hback : ∀ q ∈ W, Θ 0 (-k (F q)) (F q) = c q.1 := fun q hq => by
    rw [hkF q hq, ← hΘadd, neg_add_cancel, hΘ0]
  have hinj : InjOn F W := fun q hq q' hq' h => Prod.ext
    (hc.injOn hq.1 hq'.1 (by rw [← hback q hq, ← hback q' hq', h]))
    (by rw [← hkF q hq, ← hkF q' hq', h])
  have hloc : ∀ q ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ F q := fun q hq => by
    have hWq := hW.mem_nhds hq
    have hFq := (hF.contMDiffAt hWq).mdifferentiableAt (by simp)
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [hWq] with r hr using hF.contMDiffAt (hW.mem_nhds hr)
    let D : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) F q
    have hD : Injective D := by
      refine (injective_iff_map_eq_zero D).2 fun v hv => Prod.ext ?_ ?_
      · have hb : MDifferentiableAt (𝓡 3) (𝓡 3) (fun x => Θ 0 (-k x) x) (F q) :=
          ((hΘ 0).comp (hk.neg.prodMk contMDiff_id)).mdifferentiableAt (by simp)
        have h1 : c ∘ Prod.fst =ᶠ[𝓝 q] (fun x => Θ 0 (-k x) x) ∘ F := by
          filter_upwards [hWq] with r hr using (hback r hr).symm
        have hcq : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) c q.1 :=
          (hc.contMDiffOn.contMDiffAt (hc.isOpen.mem_nhds hq.1)).mdifferentiableAt (by simp)
        have h2 := hasMFDerivAt_unique (hcq.hasMFDerivAt.comp q hasFDerivAt_fst.hasMFDerivAt)
          ((hb.hasMFDerivAt.comp q hFq.hasMFDerivAt).congr_of_eventuallyEq h1)
        let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
          mfderiv (𝓡 3) (𝓡 3) (fun x => Θ 0 (-k x) x) (F q)
        have h3 : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) c q.1 v.1 = A (D v) := DFunLike.congr_fun h2 v
        rw [hv, map_zero] at h3
        exact hc.injective_mfderiv q.1 hq.1 (h3.trans (map_zero _).symm)
      · have h1 : Prod.snd =ᶠ[𝓝 q] k ∘ F := by
          filter_upwards [hWq] with r hr using (hkF r hr).symm
        have h2 := hasMFDerivAt_unique hasFDerivAt_snd.hasMFDerivAt
          (((hk.mdifferentiableAt (by simp)).hasMFDerivAt.comp q
            hFq.hasMFDerivAt).congr_of_eventuallyEq h1)
        let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k (F q)
        have h3 : v.2 = A (D v) := DFunLike.congr_fun h2 v
        rwa [hv, map_zero] at h3
    exact ⟨hD, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
      (by simp [Complex.finrank_real_complex])).1 hD⟩
  obtain ⟨e, hes, -, heF, he, he'⟩ := exists_openPartialHomeomorph_of_injOn hW hinj hloc
  refine ⟨e, he, he', fun z hz => ⟨?_, ?_⟩, fun q hq => ⟨?_, ?_⟩⟩
  · rw [hes]
    exact ⟨hz, by simpa using hδ⟩
  · rw [heF]
    exact hΘ0 0 (c z)
  · exact (hes ▸ hq).1
  · rw [heF, hkF q (hes ▸ hq)]

end FurtherProofs.KuperbergFramed
