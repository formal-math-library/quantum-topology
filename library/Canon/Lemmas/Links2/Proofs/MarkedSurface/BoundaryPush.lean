/-
Boundary segments of a marked surface are homotopic to simple arcs inside the surface.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Links2.Proofs.MarkedSurface.IsotopyIff
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.OneManifold.Oriented
import Canon.Lemmas.Manifold.Orientation.BoundaryCurve
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.SurfaceCollar
import Canon.Other.Proofs.Manifold.Surface.IdealArc

/-!
# Pushing boundary segments into the surface

An ideal arc in the boundary of a marked surface runs from one marked point of a boundary circle to
the next one.  With another parameter it is a smooth curve, also at its ends.  Pushed off the
boundary it becomes the curve of a diagram with one arc and no crossings, and the push is a homotopy
of official curves.

## Main results

* `Published2.Links.MarkedSurface.exists_boundaryCircle`: smooth parametrisations of the boundary
  circles.
* `Published2.Links.MarkedSurface.exists_markedCurve_of_isBoundary`: boundary segments as smooth
  curves.
* `Published2.Links.MarkedSurface.exists_boundaryPush`: the push.
-/

noncomputable section

open Set Function Topology Skein Skein.HomotopicMulticurves Module
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

/-- **Boundary circles.**  The component of a boundary point in the boundary of a marked surface is
an embedded circle, run through smoothly and with nonzero velocity. -/
theorem exists_boundaryCircle (S : Canon.MarkedSurface) {x : S.carrier} (hx : x ∈ S.boundary) :
    ∃ φ : C(Circle, S.carrier), Injective φ ∧ range φ = connectedComponentIn S.boundary x ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t : ℝ => φ (Circle.exp t)) ∧
      ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => φ (Circle.exp t)) t (1 : ℝ) ≠ 0 := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S.carrier) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 S.carrier
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 2 S.carrier
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S.carrier) :=
    Manifold.BoundaryChart.isManifold_boundary 2 S.carrier
  have : CompactSpace ((𝓡∂ 2).boundary S.carrier) := Manifold.compactSpace_boundary
  have : LocallyConnectedSpace ((𝓡∂ 2).boundary S.carrier) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  obtain ⟨oM, -⟩ := Manifold.exists_orientation_boundary_reverses
    (Manifold.Orientation.ofOther S.orientation)
  let U : TopologicalSpace.Opens ((𝓡∂ 2).boundary S.carrier) :=
    ⟨connectedComponent ⟨x, hx⟩, isOpen_connectedComponent⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  obtain ⟨φ, -⟩ := Manifold.exists_diffeomorph_circle_preserves
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) (oM.restrictOpens U)
  have hv := Manifold.BoundaryChart.contMDiff_subtypeVal (n := 2) cs hcs
  have hg : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun t : ℝ => (φ (Circle.exp t)).1 := fun t =>
    ((Manifold.isLocalDiffeomorph_circleExp t).comp _ _ (φ.isLocalDiffeomorph _)).comp _ _
      (Manifold.isLocalDiffeomorph_subtype_val U _)
  refine ⟨⟨fun z => (φ z).1.1, by fun_prop⟩, fun z w h => φ.injective (Subtype.ext (Subtype.ext h)),
    ?_, hv.comp hg.contMDiff, fun t h => ?_⟩
  · rw [connectedComponentIn_eq_image hx]
    refine Subset.antisymm (range_subset_iff.2 fun z => ⟨(φ z).1, (φ z).2, rfl⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨φ.symm ⟨y, hy⟩, congrArg (fun u : U => u.1.1) (φ.apply_symm_apply _)⟩
  · have h1 := ((Manifold.BoundaryChart.hasMFDerivAt_subtypeVal (n := 2) cs hcs _).comp t
      (hg.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have h2 := congrArg (Manifold.BoundaryChartChange.dropZeroL 2)
      ((DFunLike.congr_fun h1 (1 : ℝ)).symm.trans h)
    have h3 := (Manifold.BoundaryChartChange.dropZero_insertZero _).symm.trans
      (h2.trans (map_zero (Manifold.BoundaryChartChange.dropZeroL 2)))
    exact one_ne_zero (α := ℝ)
      (((hg t).mfderivToContinuousLinearEquiv (by simp)).injective (h3.trans (map_zero _).symm))

/-- A continuous function that increases strictly inside an interval does so on the whole
interval. -/
theorem strictMonoOn_Icc {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
    {f : ℝ → α} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) (h : StrictMonoOn f (Ioo a b)) :
    StrictMonoOn f (Icc a b) := fun s hs t ht hst => by
  obtain ⟨u, hsu, hut⟩ := exists_between hst
  obtain ⟨v, huv, hvt⟩ := exists_between hut
  have hu : u ∈ Ioo a b := ⟨hs.1.trans_lt hsu, hut.trans_le ht.2⟩
  have hv : v ∈ Ioo a b := ⟨hu.1.trans huv, hvt.trans_le ht.2⟩
  have h1 : f s ≤ f u := le_on_closure (s := Ioo s u) (g := fun _ => f u)
    (fun x hx => (h ⟨hs.1.trans_lt hx.1, hx.2.trans hu.2⟩ hu hx.2).le)
    (by rw [closure_Ioo hsu.ne]; exact hf.mono (Icc_subset_Icc hs.1 hu.2.le)) continuousOn_const
    (by rw [closure_Ioo hsu.ne]; exact left_mem_Icc.2 hsu.le)
  have h2 : f v ≤ f t := le_on_closure (s := Ioo v t) (f := fun _ => f v)
    (fun x hx => (h hv ⟨hv.1.trans hx.1, hx.2.trans_le ht.2⟩ hx.1).le) continuousOn_const
    (by rw [closure_Ioo hvt.ne]; exact hf.mono (Icc_subset_Icc hv.1.le ht.2))
    (by rw [closure_Ioo hvt.ne]; exact right_mem_Icc.2 hvt.le)
  exact h1.trans_lt ((h hu hv huv).trans_le h2)

/-- A continuous function that is injective inside the unit interval has different values at the
ends, and takes inside exactly the values between them. -/
theorem image_Ioo_eq_openSegment {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hi : InjOn f (Ioo 0 1)) : f 0 ≠ f 1 ∧ f '' Ioo 0 1 = openSegment ℝ (f 0) (f 1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rcases (hf.mono Ioo_subset_Icc_self).strictMonoOn_of_injOn_Ioo zero_lt_one hi with h | h
  · replace h := strictMonoOn_Icc hf h
    have h01 := h h0 h1 zero_lt_one
    exact ⟨h01.ne, by rw [openSegment_eq_Ioo h01, hf.image_Ioo_of_strictMonoOn zero_le_one h]⟩
  · replace h : StrictAntiOn f (Icc 0 1) := strictMonoOn_Icc (α := ℝᵒᵈ) hf h
    have h01 := h h0 h1 zero_lt_one
    exact ⟨h01.ne', by rw [openSegment_symm, openSegment_eq_Ioo h01,
      hf.image_Ioo_of_strictAntiOn zero_le_one h]⟩

/-- **Boundary segments as smooth curves.**  The points strictly between the ends of an ideal arc in
the boundary, which may be reached in a way that is not smooth at the ends, are also those of a
smooth curve, which crosses itself nowhere and leaves a common end in two opposite directions. -/
theorem exists_markedCurve_of_isBoundary {S : Canon.MarkedSurface}
    [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] (a : Canon.IdealArc S) (ha : a.IsBoundary) :
    ∃ d : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier), d.loop = false ∧
      d.toFun '' Ioo 0 1 = a.inner ∧ InjOn d.toFun (Ioo 0 1) ∧
      (d.toFun 0 = d.toFun 1 → d.outward 1 = -d.outward 0) := by
  have hI : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hbd : MapsTo a (Icc 0 1) S.boundary := by
    have hcl : IsClosed S.boundary := (𝓡∂ 2).isClosed_boundary (M := S.carrier) (n := ∞) (by simp)
    have h := (mapsTo_iff_image_subset.2 ha).closure_of_continuousOn (hI ▸ a.continuousOn)
    rwa [hI, hcl.closure_eq] at h
  obtain ⟨φ, hφi, hφr, hφs, hφv⟩ := exists_boundaryCircle S (hbd h0)
  -- the segment lifts to the line
  have hψ : ∀ t : unitInterval, a t ∈ range φ := fun t => by
    rw [hφr]
    exact (isPreconnected_Icc.image a a.continuousOn).subset_connectedComponentIn ⟨0, h0, rfl⟩
      hbd.image_subset ⟨t, t.2, rfl⟩
  choose ψ hψ using hψ
  have hψc : Continuous ψ := (φ.continuous.isClosedEmbedding hφi).isInducing.continuous_iff.2
    ((a.continuousOn.comp_continuous continuous_subtype_val fun t => t.2).congr fun t =>
      (hψ t).symm)
  obtain ⟨Γ, hΓ, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts ⟨ψ, hψc⟩ (Complex.arg (ψ 0))
    (Circle.exp_arg _).symm
  set θ : ℝ → ℝ := IccExtend zero_le_one Γ
  have hθ : ∀ t ∈ Icc (0 : ℝ) 1, φ (Circle.exp (θ t)) = a t := fun t ht => by
    rw [← hψ ⟨t, ht⟩]
    exact congrArg φ ((congrArg Circle.exp (IccExtend_of_mem _ _ ht)).trans (congrFun hΓ ⟨t, ht⟩))
  have hθI : ∀ t ∈ Ioo (0 : ℝ) 1, φ (Circle.exp (θ t)) = a t := fun t ht =>
    hθ t (Ioo_subset_Icc_self ht)
  obtain ⟨hne, him⟩ := image_Ioo_eq_openSegment (f := θ) Γ.continuous.Icc_extend'.continuousOn
    fun s hs t ht e => a.injOn hs ht (by rw [← hθI s hs, ← hθI t ht, e])
  -- the lift, run through with constant speed
  set L : ℝ → ℝ := fun t => t * (θ 1 - θ 0) + θ 0 with hL
  replace him : θ '' Ioo 0 1 = L '' Ioo 0 1 := by
    rw [him, openSegment_eq_image_lineMap]
    exact image_congr fun t _ => AffineMap.lineMap_apply_ring' _ _ _
  have hL' : ∀ t, HasDerivAt L (θ 1 - θ 0) t := fun t =>
    (((hasDerivAt_id t).mul_const (θ 1 - θ 0)).add_const (θ 0)).congr_deriv (one_mul _)
  have hL0 : L 0 = θ 0 := by simp [hL]
  have hL1 : L 1 = θ 1 := by simp [hL]
  have hLs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ L :=
    ((contDiff_id.mul contDiff_const).add contDiff_const).contMDiff
  let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => φ (Circle.exp t)) t (1 : ℝ)
  have hv : ∀ (f : ℝ → ℝ) (c t : ℝ), HasDerivAt f c t →
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => φ (Circle.exp (f t))) t (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2)) = c • v (f t) := fun f c t hf => by
    have h := ((hφs.mdifferentiableAt (x := f t) (by simp)).hasMFDerivAt.comp t
      hf.hasFDerivAt.hasMFDerivAt).mfderiv
    have key : ∀ A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2),
        A (ContinuousLinearMap.toSpanSingleton ℝ c (1 : ℝ)) = c • A 1 := fun A => by
      rw [← map_smul, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    exact (DFunLike.congr_fun h (1 : ℝ)).trans (key _)
  set γ : ℝ → S.carrier := fun t => φ (Circle.exp (L t)) with hγ
  have hγs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ := hφs.comp hLs
  have hγI : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ s ∈ Ioo (0 : ℝ) 1, L t = θ s ∧ γ t = a s := fun t ht => by
    obtain ⟨s, hs, hst⟩ : L t ∈ θ '' Ioo 0 1 := him ▸ mem_image_of_mem _ ht
    exact ⟨s, hs, hst.symm, by rw [← hθI s hs, hst]⟩
  have hγe : γ 0 = a 0 ∧ γ 1 = a 1 :=
    ⟨by rw [← hθ 0 h0, ← hL0], by rw [← hθ 1 h1, ← hL1]⟩
  -- the official parametrisation
  set x : ℝ → S.carrier := fun t => γ (projIcc 0 1 zero_le_one t) with hx
  have hxγ : EqOn x γ (Icc 0 1) := fun t ht =>
    congrArg (fun s : Icc (0 : ℝ) 1 => γ s) (projIcc_of_mem zero_le_one ht)
  have hxv : ∀ t ∈ Icc (0 : ℝ) 1, (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) x (Icc 0 1) t (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)) = (θ 1 - θ 0) • v (L t) := fun t ht => by
    rw [mfderivWithin_congr hxγ (hxγ ht), ← hv L _ t (hL' t)]
    exact congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => A 1)
      (mfderivWithin_eq_mfderiv (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
        (uniqueDiffOn_Icc zero_lt_one t ht)) (hγs.mdifferentiableAt (by simp)))
  have hM : IsMarkedCurve (𝓡∂ 2) (S.marked : Set S.carrier) false x := by
    refine ⟨fun h => absurd h (by simp), fun _ t => ?_, hγs.contMDiffOn.congr hxγ,
      fun t ht h => ?_, fun _ => ⟨?_, ?_⟩, fun t ht => ?_⟩
    · exact (congrArg (fun s : Icc (0 : ℝ) 1 => γ s) (projIcc_val zero_le_one _)).symm
    · exact smul_ne_zero (sub_ne_zero.2 hne.symm) (hφv _)
        ((hxv t ht).symm.trans (DFunLike.congr_fun h (1 : ℝ)))
    · rw [hxγ h0, hγe.1]
      exact a.zero_mem
    · rw [hxγ h1, hγe.2]
      exact a.one_mem
    · replace ht := ht.resolve_left (by simp)
      obtain ⟨s, hs, -, hst⟩ := hγI t ht
      rw [hxγ (Ioo_subset_Icc_self ht), hst]
      exact a.notMem_marked s hs
  refine ⟨⟨(false, x), hM⟩, rfl, ?_, fun s hs t ht e => ?_, fun e => ?_⟩
  · show x '' Ioo 0 1 = a '' Ioo 0 1
    rw [(hxγ.mono Ioo_subset_Icc_self).image_eq, ← EqOn.image_eq hθI]
    show (fun t => φ (Circle.exp (L t))) '' Ioo 0 1 = (fun t => φ (Circle.exp (θ t))) '' Ioo 0 1
    rw [← image_image (fun t => φ (Circle.exp t)) L, ← him, image_image]
  · obtain ⟨s', hs', hL1, hγ1⟩ := hγI s hs
    obtain ⟨t', ht', hL2, hγ2⟩ := hγI t ht
    have h1 : x s = x t := e
    rw [hxγ (Ioo_subset_Icc_self hs), hxγ (Ioo_subset_Icc_self ht), hγ1, hγ2] at h1
    have h2 : L s = L t := by rw [hL1, hL2, a.injOn hs' ht' h1]
    exact mul_right_cancel₀ (sub_ne_zero.2 hne.symm) (add_right_cancel h2)
  · have he : x 0 = x 1 := e
    rw [hxγ h0, hxγ h1] at he
    have hc : Circle.exp (L 1 - L 0) = 1 := by
      rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, hφi he, mul_inv_cancel]
    have hv01 : v (L 1) = v (L 0) := by
      have h := hv (fun t => t + (L 1 - L 0)) 1 (L 0) ((hasDerivAt_id _).add_const _)
      rw [one_smul, add_sub_cancel] at h
      refine h.symm.trans (congrArg (fun f : ℝ → S.carrier =>
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) f (L 0) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) (funext fun t => ?_))
      rw [Circle.exp_add, hc, mul_one]
    have h2 := hxv 1 h1
    rw [hv01, ← hxv 0 h0] at h2
    exact (if_pos rfl).trans (congrArg Neg.neg (h2.trans (if_neg zero_ne_one).symm))

open Canon.MarkedSurface (CurveDiagram innerDomain) in
/-- **Pushing a boundary segment into the surface.**  The points strictly between the ends of an
ideal arc in the boundary are those of an official curve which is homotopic to the curve of a
diagram with one arc and no crossings: the segment is pushed off the boundary. -/
theorem exists_boundaryPush {S : Canon.MarkedSurface}
    [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] (a : Canon.IdealArc S) (ha : a.IsBoundary) :
    ∃ (D : CurveDiagram S) (i : Fin D.numCurves)
      (d : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)),
      D.numCurves = 1 ∧ D.isArc i = true ∧ D.IsCrossingless ∧ d.loop = false ∧
        d.toFun '' Ioo 0 1 = a.inner ∧ (toMarkedCurve D i).Homotopic d := by
  obtain ⟨d, hd, him, hinj, hout⟩ := exists_markedCurve_of_isBoundary a ha
  obtain ⟨P, hP⟩ := exists_isPush_boundary S
  have hm : d.toFun 0 ∈ S.marked ∧ d.toFun 1 ∈ S.marked := d.2.2.2.2.2.1 hd
  have hn : ∀ t ∈ Ioo (0 : ℝ) 1, d.toFun t ∉ S.marked := fun t ht => d.2.2.2.2.2.2 t (.inr ht)
  have hv : ∀ t ∈ MarkedCurve.params d.loop, d.outward t ≠ 0 := fun t ht h => by
    have h1 := d.2.2.2.2.1 t (show t ∈ MarkedCurve.domain d.loop by rw [hd] at ht ⊢; exact ht)
    refine h1 (ContinuousLinearMap.ext_ring ?_)
    by_cases ht1 : t = 1
    · exact neg_eq_zero.1 ((if_pos ht1).symm.trans h)
    · exact (if_neg ht1).symm.trans h
  -- different parameters of one point are the two ends
  have hpt : ∀ s ∈ MarkedCurve.params d.loop, ∀ t ∈ MarkedCurve.params d.loop,
      d.toFun s = d.toFun t → s ≠ t → d.toFun s ∈ S.marked ∧ d.outward s = -d.outward t := by
    rw [hd]
    intro s hs t ht e hne
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs <;>
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
    · exact absurd rfl hne
    · exact ⟨hm.1, by rw [hout e, neg_neg]⟩
    · exact absurd (e ▸ hm.1) (hn _ ht)
    · exact ⟨hm.2, hout e.symm⟩
    · exact absurd rfl hne
    · exact absurd (e ▸ hm.2) (hn _ ht)
    · exact absurd (e.symm ▸ hm.1) (hn _ hs)
    · exact absurd (e.symm ▸ hm.2) (hn _ hs)
    · exact absurd (hinj hs ht e) hne
  have hT : Skein.IsTransverseMulticurve (Finset.univ.val.map fun _ : Fin 1 => d) := by
    refine isTransverseMulticurve_map_iff.2 fun x => ⟨?_, fun hx => ?_⟩
    · rintro i j s t hs ht rfl htx hne
      obtain ⟨hM, ho⟩ := hpt s hs t ht htx.symm fun e =>
        hne (Prod.ext (Subsingleton.elim i j) e)
      refine ⟨fun _ hr => ?_, fun h => absurd hM h⟩
      rw [ho] at hr
      exact hv t ht (eq_zero_of_sameRay_self_neg hr.symm)
    · refine (encard_le_one_iff_subsingleton.2 fun p hp q hq =>
        Prod.ext (Subsingleton.elim _ _) ?_).trans one_le_two
      by_contra hne
      exact hx (hp.2 ▸ (hpt _ hp.1 _ hq.1 (hp.2.trans hq.2.symm) hne).1)
  have hiso : MarkedCurve.IsRegularHomotopy fun s : unitInterval => P (1 - (s : ℝ)) d :=
    (hP.isCurveIsotopy (isCurveIsotopy_const hT) (contDiff_const.sub contDiff_id)).1 0
  have h0 : P (1 - ((1 : unitInterval) : ℝ)) d = d := by simp [hP.time_zero]
  have h1 : P (1 - ((0 : unitInterval) : ℝ)) d = P 1 d := by simp
  have hl : (P 1 d).loop = false := (congrArg MarkedCurve.loop h1).symm.trans
    ((hiso.1 1).symm.trans ((congrArg MarkedCurve.loop h0).trans hd))
  refine ⟨hP.diagram hT, (0 : Fin 1), d, rfl, ?_, fun i j s hs t ht e =>
    ⟨Subsingleton.elim (α := Fin 1) i j, 0, ?_⟩, hd, him, _, hiso, ?_, .inl ?_⟩
  · show (!(P 1 d).loop) = true
    rw [hl, Bool.not_false]
  · change s ∈ innerDomain (!(P 1 d).loop) at hs
    change t ∈ innerDomain (!(P 1 d).loop) at ht
    rw [hl] at hs ht
    rw [Int.cast_zero, add_zero]
    exact (hinj hs ht (hP.toFun_eq_iff.1 e)).symm
  · exact h1.trans (congrFun (toMarkedCurve_mk (hP.isTransverseMulticurve hT)) (0 : Fin 1)).symm
  · exact congrArg MarkedCurve.toFun h0

end Published2.Links.MarkedSurface
