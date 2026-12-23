/-
Flattening charts of a set that is cut out by a regular inequality in a parametrisation.
-/
import Canon.Kirby.Dotted
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.Subdomain
import Canon.Lemmas.Manifold.SubmersiveLevelSet
import Canon.Lemmas.Manifold.SubmersiveLevelSet.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Regular subdomains

A subset of a manifold that, in a local parametrisation, is the set `0 ≤ F` of a function with
nonzero differential has a flattening chart there.  The boundary of a subdomain is the part off
the interior, and a map into a subdomain that agrees with a local diffeomorphism of the manifold
is a local diffeomorphism up to the boundary.

## Main results

* `HandleCalculus.SubdomainChart.exists_of_regular`: the chart.
* `HandleCalculus.SubdomainChart.notMem_interior`,
  `HandleCalculus.SubdomainChart.isBoundaryPoint_iff_notMem_interior`: the boundary.
* `HandleCalculus.SubdomainChart.isLocalDiffeomorphWithinAt_lift`: maps into a subdomain.
-/

noncomputable section

open Set Filter Function Module Manifold Manifold.SubdomainChart
open scoped Manifold ContDiff Topology

namespace HandleCalculus.SubdomainChart

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M] {K : Set M}

omit [IsManifold (𝓡 (n + 1)) ∞ M] in
/-- A set that in a parametrisation is `0 ≤ F`, with `F` vanishing and regular at a point, has a
flattening chart at the image of the point, which puts it on the edge. -/
theorem exists_of_regular {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : finrank ℝ V = n + 1) {e : V → M} {q : V}
    (he : IsLocalDiffeomorphAt 𝓘(ℝ, V) (𝓡 (n + 1)) ∞ e q) {F : V → ℝ}
    (hF : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ ∞ F y) (h0 : F q = 0) (hdF : fderiv ℝ F q ≠ 0)
    (hK : ∀ᶠ y in 𝓝 q, e y ∈ K ↔ 0 ≤ F y) :
    ∃ c : Manifold.SubdomainChart (n + 1) K, e q ∈ c.toFlat.source ∧ c.toFlat (e q) 0 = 0 := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  set D := fderiv ℝ F q with hD
  obtain ⟨π, T, hT⟩ := exists_continuousLinearEquiv_prod_of_surjective (E := V) (F := ℝ) (n := n)
    (by rw [hV, finrank_self]) (G' := D) (by
      obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := by
        by_contra h
        push Not at h
        exact hdF (ContinuousLinearMap.ext h)
      exact fun r => ⟨(r / D v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩)
  let C : (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (ContinuousLinearEquiv.prodComm ℝ _ ℝ).trans
      (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (EuclideanSpace.equiv (Fin n) ℝ)).trans
        ((Fin.consEquivL ℝ fun _ : Fin (n + 1) => ℝ).trans
          (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm))
  have hC : ∀ p, C p 0 = p.2 := fun p => rfl
  let g : V → EuclideanSpace ℝ (Fin (n + 1)) := fun y => C (π y, F y)
  have hgd : HasFDerivAt g ((T.trans C : V ≃L[ℝ] _) : V →L[ℝ] _) q := by
    have h1 := C.hasFDerivAt.comp q
      (π.hasFDerivAt.prodMk (hF.self_of_nhds.differentiableAt (by simp)).hasFDerivAt)
    rw [← hD, ← hT] at h1
    exact h1
  obtain ⟨Φ, hqΦ, hΦ⟩ := he
  obtain ⟨O, hO, hOo, hqO⟩ := eventually_nhds_iff.1
    ((hF.and hK).and (Φ.open_source.mem_nhds hqΦ))
  obtain ⟨Γ, hqΓ, hΓO, hΓg, hΓ, hΓs⟩ := exists_openPartialHomeomorph_contDiffOn hOo hqO
    (fun y hy => (C.contDiff.contDiffAt.comp y
      (π.contDiff.contDiffAt.prodMk (hO y hy).1.1)).contDiffWithinAt) hgd
  have hmem : Φ.symm (e q) = q := by
    rw [hΦ hqΦ]
    exact Φ.left_inv hqΦ
  refine ⟨{ toFlat := Φ.toOpenPartialHomeomorph.symm.trans Γ
            contMDiffOn := hΓ.contMDiffOn.comp (Φ.contMDiffOn_invFun.mono inter_subset_left)
              fun y hy => hy.2
            contMDiffOn_symm := Φ.contMDiffOn_toFun.comp (hΓs.contMDiffOn.mono inter_subset_left)
              fun z hz => hz.2
            mem_iff := ?_ }, ⟨?_, ?_⟩, ?_⟩
  · rintro x ⟨hx, hxΓ⟩
    have e1 : e (Φ.symm x) = x := (hΦ (Φ.map_target hx)).trans (Φ.right_inv hx)
    show _ ↔ 0 ≤ Γ (Φ.symm x) 0
    rw [hΓg, comp_apply, hC]
    conv_lhs => rw [← e1]
    exact (hO _ (hΓO hxΓ)).1.2
  · show e q ∈ Φ.target
    rw [hΦ hqΦ]
    exact Φ.map_source hqΦ
  · show Φ.symm (e q) ∈ Γ.source
    rwa [hmem]
  · show Γ (Φ.symm (e q)) 0 = 0
    rw [hmem, hΓg, comp_apply, hC, h0]

omit [IsManifold (𝓡 (n + 1)) ∞ M] in
/-- A flattening chart is a local diffeomorphism on its domain. -/
theorem isLocalDiffeomorphAt (c : Manifold.SubdomainChart (n + 1) K) {x : M}
    (hx : x ∈ c.toFlat.source) :
    IsLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ c.toFlat x :=
  ⟨{ toPartialEquiv := c.toFlat.toPartialEquiv
     open_source := c.toFlat.open_source
     open_target := c.toFlat.open_target
     contMDiffOn_toFun := c.contMDiffOn
     contMDiffOn_invFun := c.contMDiffOn_symm }, hx, fun _ _ => rfl⟩

omit [IsManifold (𝓡 (n + 1)) ∞ M] in
/-- A point that a flattening chart puts on the edge is not in the interior. -/
theorem notMem_interior (c : Manifold.SubdomainChart (n + 1) K) {x : M} (hx : x ∈ c.toFlat.source)
    (h0 : c.toFlat x 0 = 0) : x ∉ interior K := fun hi => by
  have hm : c.toFlat x ∈ interior {z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z 0} :=
    interior_maximal (s := {z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z 0})
      (t := c.toFlat '' (c.toFlat.source ∩ interior K))
      (image_subset_iff.2 fun y hy => (c.mem_iff y hy.1).1 (interior_subset hy.2))
      (c.toFlat.isOpen_image_of_subset_source (c.toFlat.open_source.inter isOpen_interior)
        inter_subset_left) ⟨x, ⟨hx, hi⟩, rfl⟩
  rw [← range_modelWithCornersEuclideanHalfSpace,
    interior_range_modelWithCornersEuclideanHalfSpace] at hm
  exact (ne_of_gt (show 0 < c.toFlat x 0 from hm)) h0

variable (h : ∀ x : K, ∃ c : Manifold.SubdomainChart (n + 1) K, (x : M) ∈ c.toFlat.source)

omit [IsManifold (𝓡 (n + 1)) ∞ M] in
/-- The boundary points of a subdomain are its points off the interior. -/
theorem isBoundaryPoint_iff_notMem_interior (x : K) :
    letI := chartedSpace h
    (𝓡∂ (n + 1)).IsBoundaryPoint x ↔ (x : M) ∉ interior K := by
  let _ := chartedSpace h
  refine ⟨fun hb hi => ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).1
    (isInteriorPoint_of_mem_interior h hi) hb, fun hx => ?_⟩
  obtain ⟨c, hc⟩ := h x
  refine (isBoundaryPoint_iff h c x hc).2 (le_antisymm (le_of_not_gt fun hpos => hx ?_)
    ((c.mem_iff _ hc).1 x.2))
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [c.toFlat.open_source.mem_nhds hc,
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.continuousAt.comp
      (c.toFlat.continuousAt hc)).eventually (eventually_gt_nhds hpos)] with y hy hy0
  exact (c.mem_iff y hy).2 (le_of_lt hy0)

omit [IsManifold (𝓡 (n + 1)) ∞ M] in
/-- A map into a subdomain that agrees on a set with a map of class `C^∞` with bijective
differential is, on that set, a local diffeomorphism up to the boundary. -/
theorem isLocalDiffeomorphWithinAt_lift {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : V → K} {G : V → M} {s : Set V} {p : V}
    (hgG : (fun y => (g y : M)) =ᶠ[𝓝[s] p] G) (hp : (g p : M) = G p)
    (hG : ContMDiffAt 𝓘(ℝ, V) (𝓡 (n + 1)) ∞ G p)
    (hGb : Bijective (mfderiv 𝓘(ℝ, V) (𝓡 (n + 1)) G p)) :
    letI := chartedSpace h
    Kirby.IsLocalDiffeomorphWithinAt (𝓡∂ (n + 1)) g s p := by
  let _ := chartedSpace h
  have hsm : ContMDiffWithinAt 𝓘(ℝ, V) (𝓡∂ (n + 1)) ∞ g s p := contMDiffWithinAt_of_comp_val h
    (hG.contMDiffWithinAt.congr_of_eventuallyEq hgG hp)
  set c := (h (g p)).choose
  have hc : (g p : M) ∈ c.toFlat.source := (h (g p)).choose_spec
  have hld : IsLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ c.toFlat (G p) :=
    hp ▸ isLocalDiffeomorphAt c hc
  have hcd : MDifferentiableAt (𝓡 (n + 1)) (𝓡 (n + 1)) c.toFlat (G p) :=
    hld.contMDiffAt.mdifferentiableAt (by simp)
  have hd := hcd.hasMFDerivAt.comp p (hG.mdifferentiableAt (by simp)).hasMFDerivAt
  rw [hasMFDerivAt_iff_hasFDerivAt] at hd
  refine ⟨hsm, (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) c.toFlat (G p)).comp
    (mfderiv 𝓘(ℝ, V) (𝓡 (n + 1)) G p), ⟨hsm.continuousWithinAt, ?_⟩,
    (hld.mfderivToContinuousLinearEquiv (by simp)).bijective.comp hGb⟩
  have e : (fun y => extChartAt (𝓡∂ (n + 1)) (g p) (g y)) =ᶠ[𝓝[s] p] c.toFlat ∘ G := by
    filter_upwards [hgG, (hG.continuousAt.continuousWithinAt (s := s)).eventually
      (c.toFlat.open_source.mem_nhds (hp ▸ hc))] with y hy hyc
    show (𝓡∂ (n + 1)) (c.chart (g p) (g y)) = _
    rw [c.chart_apply (g p) (x := g y) (by rw [show (g y : M) = G y from hy]; exact hyc)]
    exact congrArg c.toFlat hy
  have e0 : extChartAt (𝓡∂ (n + 1)) (g p) (g p) = c.toFlat (G p) :=
    (c.chart_apply (g p) hc).trans (congrArg c.toFlat hp)
  have h1 := hd.hasFDerivWithinAt (s := s) |>.congr_of_eventuallyEq e e0
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, comp_id, preimage_id, ModelWithCorners.Boundaryless.range_eq_univ,
    inter_univ, id_eq]
  exact h1

end HandleCalculus.SubdomainChart

end
