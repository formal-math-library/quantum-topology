import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth maps near a compact set

Facts on smooth maps of a finite-dimensional space, by the inverse function theorem, cut-off
functions and partitions of unity.

## Main results

* `FurtherNotions.CouponTurn.exists_contDiff_eventuallyEq`: a map smooth near a compact set agrees near
  it with a map smooth everywhere.
* `FurtherNotions.CouponTurn.exists_leftInverse_near`: an immersion has a smooth left inverse near every
  point.
* `FurtherNotions.CouponTurn.exists_leftInverse`: an embedding of a compact set has a smooth left
  inverse.
-/

open Set Function Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherNotions.CouponTurn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K U : Set E} {f : E → F}

/-- A map smooth near a compact set agrees near the set with a map smooth everywhere. -/
theorem exists_contDiff_eventuallyEq (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) : ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨χ, hχ, h1, h0⟩ := RibbonGraphB.exists_contDiff_cutoff hK hU.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hKU)
  refine ⟨fun x => χ x • f x, contDiff_iff_contDiffAt.2 fun x => ?_,
    fun x hx => (h1 x hx).mono fun y hy => by simp only [hy, one_smul]⟩
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
  · exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      ((h0 x hx).mono fun y hy => by simp only [hy, zero_smul])

/-- **An immersion has a smooth left inverse near every point.** -/
theorem exists_leftInverse_near [FiniteDimensional ℝ F] {H N : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
    {f : E → N} (hf : ContMDiff 𝓘(ℝ, E) J ∞ f) {p : E} (hd : Injective (mfderiv 𝓘(ℝ, E) J f p)) :
    ∃ (g : N → E), ∃ V ∈ 𝓝 (f p), ContMDiffOn J 𝓘(ℝ, E) ∞ g V ∧ ∀ᶠ q in 𝓝 p, g (f q) = q := by
  have hφ : (chartAt H (f p)).source ∈ 𝓝 (f p) := chart_source_mem_nhds H (f p)
  have hφf : MDifferentiableAt J 𝓘(ℝ, F) (extChartAt J (f p)) (f p) :=
    mdifferentiableAt_extChartAt (mem_chart_source H (f p))
  let D : E →L[ℝ] F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (extChartAt J (f p) ∘ f) p
  have hfp : MDifferentiableAt 𝓘(ℝ, E) J f p := hf.mdifferentiableAt (by simp)
  have hD : Injective D := by
    show Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (extChartAt J (f p) ∘ f) p)
    rw [mfderiv_comp p hφf hfp]
    exact (isInvertible_mfderiv_extChartAt (mem_extChartAt_source (f p))).injective.comp hd
  obtain ⟨A, hA⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hD)
  let A' : F →L[ℝ] E := A.toContinuousLinearMap
  have hk : ContMDiffOn J 𝓘(ℝ, E) ∞ (fun y => A' (extChartAt J (f p) y)) (chartAt H (f p)).source :=
    A'.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt
  obtain ⟨Φ, hΦ, hΦf⟩ : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (fun q => A' (extChartAt J (f p) (f q))) p := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds hφ] with q hq
      exact (hk.contMDiffAt ((chartAt H (f p)).open_source.mem_nhds hq)).comp q hf.contMDiffAt
    · have e := mfderiv_comp (g := A') p A'.mdifferentiableAt (hφf.comp p hfp)
      rw [A'.mfderiv_eq] at e
      have h1 : ∀ v : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (A' ∘ extChartAt J (f p) ∘ f) p v = v := fun v =>
        (DFunLike.congr_fun e v).trans (DFunLike.congr_fun hA v)
      exact ⟨fun v w h => (h1 v).symm.trans (h.trans (h1 w)), fun v => ⟨v, h1 v⟩⟩
  refine ⟨fun y => Φ.symm (A' (extChartAt J (f p) y)), _, ?_, (Φ.contMDiffOn_invFun.comp' hk), ?_⟩
  · exact inter_mem hφ ((hk.continuousOn.continuousAt hφ).preimage_mem_nhds
      (Φ.open_target.mem_nhds (mem_of_eq_of_mem (hΦf hΦ) (Φ.map_source hΦ))))
  · filter_upwards [Φ.open_source.mem_nhds hΦ] with q hq
    exact (congrArg Φ.symm (hΦf hq)).trans (Φ.left_inv hq)

/-- **An embedding of a compact set has a smooth left inverse.** -/
theorem exists_leftInverse [FiniteDimensional ℝ F] (hf : ContDiff ℝ ∞ f) (hK : IsCompact K)
    (hi : InjOn f K) (hd : ∀ p ∈ K, Injective (fderiv ℝ f p)) :
    ∃ g : F → E, ContDiff ℝ ∞ g ∧ ∀ p ∈ K, g (f p) = p := by
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞))
    𝓘(ℝ, F) (M := F) (F := E) (t := fun y => {v | ∀ p ∈ K, f p = y → v = p})
    (fun y v hv w hw a b _ _ hab p hp hpy => by
      rw [hv p hp hpy, hw p hp hpy, ← add_smul, hab, one_smul]) fun y => by
    by_cases hy : y ∈ f '' K
    · obtain ⟨p, hp, rfl⟩ := hy
      obtain ⟨g, V, hV, hg, hgf⟩ := exists_leftInverse_near hf.contMDiff
        (p := p) (by rw [mfderiv_eq_fderiv]; exact hd p hp)
      obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1 hgf
      refine ⟨V ∩ (f '' (K \ O))ᶜ, inter_mem hV
        (((hK.diff hOo).image hf.continuous).isClosed.isOpen_compl.mem_nhds ?_),
        g, hg.mono inter_subset_left, fun z hz q hq hqz => ?_⟩
      · rintro ⟨q, hq, hqp⟩
        exact hq.2 (hi hq.1 hp hqp ▸ hpO)
      · exact hqz ▸ hO q (by_contra fun h => hz.2 ⟨q, ⟨hq, h⟩, hqz⟩)
    · exact ⟨(f '' K)ᶜ, (hK.image hf.continuous).isClosed.isOpen_compl.mem_nhds hy, fun _ => 0,
        contMDiffOn_const, fun z hz p hp hpz => absurd ⟨p, hp, hpz⟩ hz⟩
  exact ⟨g, g.contMDiff.contDiff, fun p hp => hg (f p) p hp rfl⟩

end FurtherNotions.CouponTurn

end
