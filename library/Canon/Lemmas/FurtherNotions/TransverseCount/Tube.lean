/-
A surface in a manifold of dimension four has a positive tube near a point.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.FurtherNotions.TransverseCount.FibreSign

/-!
# Tubes

Let `g` be a surface in an oriented manifold of dimension four, with injective differential at a
point `b`.  In a chart the translates of `g` in two transverse directions are coordinates near
`g b`.

## Main result

* `TransverseCount.exists_tube`
-/

open Function Filter Module
open FloerTheory.NegativeDefinite.TraceSquare (Plane)
open scoped Manifold ContDiff Topology

noncomputable section

namespace TransverseCount

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {G : Type*} [TopologicalSpace G] [ChartedSpace Plane G] [IsManifold (𝓡 2) ∞ G]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) in
/-- The translates of the surface `g` in the chart at `p`, in the directions of `A`. -/
def translates (p : M) (g : G → M) (A : Plane →L[ℝ] E4) (q : G × Plane) : M :=
  (extChartAt I p).symm (extChartAt I p (g q.1) + A q.2)

variable {g : G → M} {b : G} {A : Plane →L[ℝ] E4}

omit [IsManifold (𝓡 2) ∞ G] in
theorem eventually_contMDiffAt_translates (hg : ContMDiff (𝓡 2) I ∞ g)
    (hp : I.IsInteriorPoint (g b)) :
    ∀ᶠ q in 𝓝 (b, (0 : Plane)), ContMDiffAt ((𝓡 2).prod (𝓡 2)) I ∞ (translates I (g b) g A) q := by
  set ψ := extChartAt I (g b)
  have hs : ∀ᶠ q : G × Plane in 𝓝 (b, 0), g q.1 ∈ (chartAt H (g b)).source :=
    (hg.continuous.comp continuous_fst).continuousAt.eventually
      ((chartAt H (g b)).open_source.mem_nhds (mem_chart_source H (g b)))
  have hQ : ∀ q : G × Plane, g q.1 ∈ (chartAt H (g b)).source →
      ContMDiffAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, E4) ∞ (fun q : G × Plane => ψ (g q.1) + A q.2) q :=
    fun q hq => ((contMDiffAt_extChartAt' hq).comp q (hg.comp contMDiff_fst q)).add
      (A.contDiff.contMDiff.comp contMDiff_snd q)
  have h0 : ψ (g b) + A 0 ∈ interior ψ.target := by
    rw [map_zero, add_zero]
    exact ModelWithCorners.isInteriorPoint_iff.1 hp
  have ht : ∀ᶠ q : G × Plane in 𝓝 (b, 0), ψ (g q.1) + A q.2 ∈ interior ψ.target :=
    (hQ (b, 0) (mem_chart_source H (g b))).continuousAt.eventually (isOpen_interior.mem_nhds h0)
  filter_upwards [hs, ht] with q hq hq'
  exact ((contMDiffOn_extChartAt_symm (g b)).contMDiffAt
    (mem_interior_iff_mem_nhds.1 hq')).comp q (hQ q hq)

omit [IsManifold (𝓡 2) ∞ G] in
theorem hasMFDerivAt_translates (hg : ContMDiff (𝓡 2) I ∞ g) (hp : I.IsInteriorPoint (g b)) :
    HasMFDerivAt ((𝓡 2).prod (𝓡 2)) I (translates I (g b) g A) (b, 0)
      (ContinuousLinearMap.coprod (show Plane →L[ℝ] E4 from mfderiv (𝓡 2) I g b) A) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  set ψ := extChartAt I (g b)
  have h1 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, E4) (ψ ∘ g) b
      (show Plane →L[ℝ] E4 from mfderiv (𝓡 2) I g b) := by
    have h := (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H (g b))).hasMFDerivAt.comp b
      ((hg.mdifferentiableAt (by simp)).hasMFDerivAt (x := b))
    rw [mfderiv_extChartAt_self] at h
    exact h
  have h2 : HasMFDerivAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, E4) (fun q : G × Plane => ψ (g q.1) + A q.2)
      (b, (0 : Plane)) (ContinuousLinearMap.coprod
        (show Plane →L[ℝ] E4 from mfderiv (𝓡 2) I g b) A) := by
    have h := (h1.comp (b, (0 : Plane)) (hasMFDerivAt_fst _)).add
      (A.hasMFDerivAt.comp (b, (0 : Plane)) (hasMFDerivAt_snd _))
    exact h
  have h3 : HasMFDerivAt 𝓘(ℝ, E4) I ψ.symm (ψ (g b)) (ContinuousLinearMap.id ℝ E4) := by
    have hr := range_mem_nhds_isInteriorPoint hp
    have h := ((mdifferentiableWithinAt_extChartAt_symm
      (mem_extChartAt_target (I := I) (g b))).mdifferentiableAt hr).hasMFDerivAt
    rw [← mfderivWithin_of_mem_nhds hr, mfderivWithin_range_extChartAt_symm] at h
    exact h
  have h0 : ψ (g b) + A 0 = ψ (g b) := by rw [map_zero, add_zero]
  rw [← h0] at h3
  exact h3.comp (b, (0 : Plane)) h2

/-- **Tubes.**  A surface with injective differential has a tube near the point, with coordinates
that preserve orientation. -/
theorem exists_tube (oG : Manifold.Orientation (𝓡 2) G) (oM : Manifold.Orientation I M)
    (hg : ContMDiff (𝓡 2) I ∞ g) (hp : I.IsInteriorPoint (g b))
    (hA : Surjective (ContinuousLinearMap.coprod
      (show Plane →L[ℝ] E4 from mfderiv (𝓡 2) I g b) A)) :
    ∃ T : PartialDiffeomorph ((𝓡 2).prod (𝓡 2)) I (G × Plane) M ∞, (b, 0) ∈ T.source ∧
      (∀ᶠ y in 𝓝 b, T (y, 0) = g y) ∧
      (oG.prod (Manifold.Orientation.euclidean 2)).PreservesAt oM T (b, 0) := by
  suffices h : ∃ B : Plane →L[ℝ] E4, (oG.prod (Manifold.Orientation.euclidean 2)).PreservesAt oM
      (translates I (g b) g B) (b, 0) by
    obtain ⟨B, hB⟩ := h
    have hbij : Bijective (mfderiv ((𝓡 2).prod (𝓡 2)) I (translates I (g b) g B) (b, 0)) := by
      obtain ⟨e, he, -⟩ := hB
      exact (funext he : (e : _ → _) = _) ▸ e.bijective
    obtain ⟨T, hT, hTB⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (eventually_contMDiffAt_translates (A := B) hg hp) hbij
    refine ⟨T, hT, ?_, hB.congr_of_eventuallyEq (eventually_of_mem (T.open_source.mem_nhds hT) hTB)⟩
    have h1 : ∀ᶠ y in 𝓝 b, (y, (0 : Plane)) ∈ T.source :=
      (Continuous.prodMk_left (0 : Plane)).continuousAt.eventually (T.open_source.mem_nhds hT)
    have h2 : ∀ᶠ y in 𝓝 b, g y ∈ (extChartAt I (g b)).source :=
      hg.continuous.continuousAt.eventually (extChartAt_source_mem_nhds (g b))
    filter_upwards [h1, h2] with y hy hy'
    rw [← hTB hy, translates, map_zero, add_zero, (extChartAt I (g b)).left_inv hy']
  have hbij : Bijective (mfderiv ((𝓡 2).prod (𝓡 2)) I (translates I (g b) g A) (b, 0)) := by
    rw [(hasMFDerivAt_translates hg hp).mfderiv]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (ContinuousLinearMap.coprod (show Plane →L[ℝ] E4 from mfderiv (𝓡 2) I g b)
        A).toLinearMap) (by simp)).2 hA, hA⟩
  rcases Manifold.Orientation.preservesAt_or_neg (oG.prod (Manifold.Orientation.euclidean 2)) oM
    hbij with h | h
  · exact ⟨A, h⟩
  obtain ⟨ρ, hρ⟩ := exists_reflection
  refine ⟨A.comp (ρ : Plane →L[ℝ] Plane), ?_⟩
  have h1 := Manifold.Orientation.PreservesAt.prodMap (p := (b, (0 : Plane))) (oG.preservesAt_id b)
    (hρ 0) mdifferentiableAt_id ρ.differentiableAt.mdifferentiableAt
  rw [Manifold.Orientation.prod_neg] at h1
  have h0 : Prod.map id ρ (b, (0 : Plane)) = (b, 0) := Prod.ext rfl (map_zero ρ)
  have h2 : (-oG.prod (Manifold.Orientation.euclidean 2)).PreservesAt oM (translates I (g b) g A)
      (Prod.map id ρ (b, (0 : Plane))) := by
    rw [h0]
    exact Manifold.Orientation.preservesAt_neg_left_iff.2 h
  have h3 : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) I (translates I (g b) g A)
      (Prod.map id ρ (b, (0 : Plane))) := by
    rw [h0]
    exact (hasMFDerivAt_translates hg hp).mdifferentiableAt
  have h4 : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) (Prod.map id ρ)
      (b, (0 : Plane)) := mdifferentiableAt_id.prodMap ρ.differentiableAt.mdifferentiableAt
  exact h2.comp h1 h3 h4

end TransverseCount
