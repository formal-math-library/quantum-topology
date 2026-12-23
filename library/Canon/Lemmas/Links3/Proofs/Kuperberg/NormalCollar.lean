/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Other.Proofs.Floer.Heegaard.OrientedDiagram
import Canon.Other.Proofs.Lemmas.Manifold.SwapOrientation

/-!
# Local collars of an oriented Heegaard surface

An oriented embedding of the surface of a Heegaard diagram has at each point a normal vector from
the lower to the upper side.  Pushing the surface along that vector in a chart gives a product
neighbourhood near the point, with the two sides below and above the surface.

## Main results

* `Published3.Links.DiagramCode.exists_localCollar`: the product neighbourhood near a point.
-/

open Set Filter Function Module Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Published3.Links.DiagramCode

open Canon Floer.Heegaard

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- The two sides of a surface in a local product neighbourhood of it: if a normal ray lies on the
upper side and the opposite ray on the lower side, the same holds for the halves of the
neighbourhood. -/
theorem eventually_mem_sides_iff {S M : Type*} [TopologicalSpace S] [LocallyConnectedSpace S]
    [TopologicalSpace M] {G : S × ℝ → M} {p : S} {N : Set (S × ℝ)} (hN : N ∈ 𝓝 (p, (0 : ℝ)))
    (hGc : ContinuousOn G N) (hGi : InjOn G N) {ι : S → M} (hι : IsEmbedding ι)
    (h0 : ∀ᶠ q in 𝓝 p, G (q, 0) = ι q) {U V : Set M} (hU : IsClosed U) (hV : IsClosed V)
    (hUV : ∀ x, x ∈ U ∨ x ∈ V) (hr : range ι = U ∩ V)
    (hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), G (p, t) ∈ V \ U) (hn : ∀ᶠ t in 𝓝[<] (0 : ℝ), G (p, t) ∈ U \ V) :
    ∀ᶠ z in 𝓝 (p, (0 : ℝ)), (G z ∈ U ↔ z.2 ≤ 0) ∧ (G z ∈ V ↔ 0 ≤ z.2) := by
  have hGp : ContinuousAt G (p, 0) := hGc.continuousAt hN
  -- only the surface itself meets the surface
  have hsec : ContinuousAt (fun q : S => (q, (0 : ℝ))) p := by fun_prop
  obtain ⟨O, hO, hOp, hOs⟩ : ∃ O : Set M, IsOpen O ∧ ι p ∈ O ∧
      ∀ q, ι q ∈ O → (q, (0 : ℝ)) ∈ N ∧ G (q, 0) = ι q := by
    have h := (hsec.eventually_mem hN).and h0
    rw [hι.nhds_eq_comap, eventually_comap] at h
    obtain ⟨O, hO, hOo, hOp⟩ := mem_nhds_iff.1 h
    exact ⟨O, hOo, hOp, fun q hq => hO hq q rfl⟩
  have hlev : ∀ᶠ z in 𝓝 (p, (0 : ℝ)), z ∈ N ∧ (G z ∈ range ι → z.2 = 0) ∧ G (z.1, 0) = ι z.1 := by
    have h1 : ∀ᶠ z in 𝓝 (p, (0 : ℝ)), G z ∈ O :=
      hGp.eventually_mem (hO.mem_nhds (by rwa [h0.self_of_nhds]))
    filter_upwards [hN, h1, continuousAt_fst.eventually h0] with z hz hzO hz0
    refine ⟨hz, ?_, hz0⟩
    rintro ⟨q, hq⟩
    obtain ⟨h2, h3⟩ := hOs q (hq ▸ hzO)
    rw [← hGi h2 hz (h3.trans hq)]
  -- a connected neighbourhood
  rw [nhds_prod_eq, eventually_prod_iff] at hlev
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hlev
  obtain ⟨W, hWP, hWo, hWp, hWc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› p _ hP
  obtain ⟨δ, hδ, hδQ⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  have hside : ∀ (J : Set ℝ) (l : Filter ℝ) [NeBot l] (X Y : Set M), IsPreconnected J →
      J ⊆ Metric.ball 0 δ → (0 : ℝ) ∉ J → J ∈ l → IsClosed X → IsClosed Y →
      (∀ x, x ∈ X ∨ x ∈ Y) → X ∩ Y ⊆ range ι → (∀ᶠ t in l, G (p, t) ∈ X \ Y) →
      ∀ z ∈ W ×ˢ J, G z ∈ X ∧ G z ∉ Y := by
    intro J l _ X Y hJ hJδ hJ0 hJl hX hY hXY hXYr hev z hz
    have hgood : ∀ z ∈ W ×ˢ J, z ∈ N ∧ (G z ∈ range ι → z.2 = 0) ∧ G (z.1, 0) = ι z.1 :=
      fun z hz => hPQ (hWP hz.1) (hδQ _ (hJδ hz.2))
    obtain ⟨t, ht1, ht2⟩ := (hev.and hJl).exists
    have hpre : IsPreconnected (G '' (W ×ˢ J)) :=
      (hWc.isPreconnected.prod hJ).image _ (hGc.mono fun z hz => (hgood z hz).1)
    have hoff : G '' (W ×ˢ J) ⊆ Yᶜ ∪ Xᶜ := by
      rintro _ ⟨w, hw, rfl⟩
      by_contra h
      simp only [mem_union, mem_compl_iff, not_or, not_not] at h
      exact hJ0 ((hgood w hw).2.1 (hXYr ⟨h.2, h.1⟩) ▸ hw.2)
    have h := hpre.subset_left_of_subset_union hY.isOpen_compl hX.isOpen_compl
      (disjoint_left.2 fun x h h' => (hXY x).elim h' h) hoff
      ⟨_, mem_image_of_mem _ (⟨hWp, ht2⟩ : (p, t) ∈ W ×ˢ J), ht1.2⟩ (mem_image_of_mem _ hz)
    exact ⟨(hXY _).resolve_right h, h⟩
  have hpos := hside (Ioo 0 δ) (𝓝[>] 0) V U isPreconnected_Ioo
    (fun t ht => by simpa [abs_of_pos ht.1] using ht.2) (by simp) (Ioo_mem_nhdsGT hδ) hV hU
    (fun x => (hUV x).symm) (by rw [hr, inter_comm]) hp
  have hneg := hside (Ioo (-δ) 0) (𝓝[<] 0) U V isPreconnected_Ioo
    (fun t ht => by simpa [abs_of_neg ht.2] using neg_lt.1 ht.1) (by simp)
    (Ioo_mem_nhdsLT (neg_lt_zero.2 hδ)) hU hV hUV hr.ge hn
  filter_upwards [prod_mem_nhds (hWo.mem_nhds hWp) (Metric.ball_mem_nhds (0 : ℝ) hδ)] with z hz
  rcases lt_trichotomy z.2 0 with h | h | h
  · have h1 := hneg z ⟨hz.1, by
      have := (mem_ball_zero_iff.1 hz.2)
      rw [Real.norm_eq_abs, abs_of_neg h] at this
      exact neg_lt.1 this, h⟩
    exact ⟨iff_of_true h1.1 h.le, iff_of_false h1.2 (not_le.2 h)⟩
  · have h1 : G z ∈ U ∩ V := by
      rw [← hr]
      exact ⟨z.1, by rw [← (hPQ (hWP hz.1) (hδQ _ hz.2)).2.2, ← h]⟩
    exact ⟨iff_of_true h1.1 h.le, iff_of_true h1.2 h.ge⟩
  · have h1 := hpos z ⟨hz.1, h, by
      have := (mem_ball_zero_iff.1 hz.2)
      rwa [Real.norm_eq_abs, abs_of_pos h] at this⟩
    exact ⟨iff_of_false h1.2 (not_le.2 h), iff_of_true h1.1 h.le⟩

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {S : Type*} {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]

/-- The points near a surface, pushed along a fixed vector in a chart. -/
def normalPush (ι : S → M) (p : S) (ν : E3) (z : S × ℝ) : M :=
  (extChartAt (𝓡 3) (ι p)).symm (extChartAt (𝓡 3) (ι p) (ι z.1) + z.2 • ν)

variable {ι : S → M} {p : S} {ν : E3}

/-- The surface itself is not moved. -/
theorem normalPush_zero {q : S} (hq : ι q ∈ (extChartAt (𝓡 3) (ι p)).source) :
    normalPush ι p ν (q, 0) = ι q := by
  simp only [normalPush, zero_smul, add_zero, (extChartAt (𝓡 3) (ι p)).left_inv hq]

variable [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 3) ∞ M]

/-- The differential of the push at the surface: that of the surface and the vector. -/
theorem hasMFDerivAt_normalPush (hι : MDifferentiableAt (𝓡 2) (𝓡 3) ι p) :
    HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (normalPush ι p ν) (p, 0)
      ((differential (𝓡 2) (𝓡 3) ι p).comp (ContinuousLinearMap.fst ℝ E2 ℝ) +
        (ContinuousLinearMap.snd ℝ E2 ℝ).smulRight ν) := by
  have : IsManifold (𝓡 3) 1 M := .of_le (n := ∞) (by simp)
  set e := extChartAt (𝓡 3) (ι p)
  have h1 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, E3) (fun q => e (ι q)) p (differential (𝓡 2) (𝓡 3) ι p) := by
    have h := (mdifferentiableAt_extChartAt (I := 𝓡 3) (mem_chart_source E3 (ι p))).hasMFDerivAt
    rw [mfderiv_extChartAt_self] at h
    exact (h.comp p hι.hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.ext fun v => rfl)
  have h2 : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, E3) (fun z : S × ℝ => e (ι z.1)) (p, 0)
      ((differential (𝓡 2) (𝓡 3) ι p).comp (ContinuousLinearMap.fst ℝ E2 ℝ)) :=
    HasMFDerivAt.comp (g := fun q => e (ι q)) (f := Prod.fst) (p, (0 : ℝ)) h1
      (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ)) (p, (0 : ℝ)))
  have h3 : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, E3) (fun z : S × ℝ => z.2 • ν) (p, 0)
      ((ContinuousLinearMap.snd ℝ E2 ℝ).smulRight ν) :=
    (HasMFDerivAt.comp (g := ContinuousLinearMap.toSpanSingleton ℝ ν) (f := Prod.snd) (p, (0 : ℝ))
      (ContinuousLinearMap.toSpanSingleton ℝ ν).hasFDerivAt.hasMFDerivAt
      (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ)) (p, (0 : ℝ)))).congr_mfderiv
      (ContinuousLinearMap.ext fun v => rfl)
  have h4 : HasMFDerivAt 𝓘(ℝ, E3) (𝓡 3) e.symm (e (ι p)) (ContinuousLinearMap.id ℝ E3) := by
    have h := (mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 3)
      (mem_extChartAt_target (I := 𝓡 3) (ι p))).hasMFDerivWithinAt
    rw [mfderivWithin_range_extChartAt_symm, ModelWithCorners.range_eq_univ] at h
    exact hasMFDerivWithinAt_univ.1 h
  have h5 : HasMFDerivAt 𝓘(ℝ, E3) (𝓡 3) e.symm (e (ι p) + (0 : ℝ) • ν)
      (ContinuousLinearMap.id ℝ E3) := by
    rwa [zero_smul, add_zero]
  exact (HasMFDerivAt.comp (p, (0 : ℝ)) (g := e.symm) h5 (h2.add h3)).congr_mfderiv
    (ContinuousLinearMap.ext fun v => rfl)

/-- The pushed surface is a local diffeomorphism, with the orientation of the surface followed by
the direction of the push. -/
theorem isLocalDiffeomorphAt_normalPush [IsManifold (𝓡 2) ∞ S] {oS : ManifoldOrientation (𝓡 2) S}
    {o : ManifoldOrientation (𝓡 3) M} (hι : ContMDiff (𝓡 2) (𝓡 3) ∞ ι)
    (hν : PreservesOrientation (normalFirstMap (𝓡 3) (𝓡 2) ι p ν).toLinearMap
      (prodOrientation realOrientation (oS.orient p)) (o.orient (ι p))) :
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (normalPush ι p ν) (p, 0) ∧
      PreservesOrientation
        (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (normalPush ι p ν) (p, 0)).toLinearMap
        (prodOrientation (oS.orient p) realOrientation) (o.orient (normalPush ι p ν (p, 0))) := by
  have h0 : normalPush ι p ν (p, 0) = ι p := normalPush_zero (mem_extChartAt_source _)
  have hd := hasMFDerivAt_normalPush (p := p) (ν := ν) (hι.mdifferentiableAt (by simp))
  have ho : PreservesOrientation
      (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (normalPush ι p ν) (p, 0)).toLinearMap
      (prodOrientation (oS.orient p) realOrientation) (o.orient (normalPush ι p ν (p, 0))) := by
    rw [h0]
    refine (preservesOrientation_prodComm_line_plane (finrank_self ℝ) finrank_euclideanSpace_fin
      realOrientation (oS.orient p)).of_comp_right ?_
    rw [differential, hd.mfderiv]
    refine cast (congrArg (fun X => PreservesOrientation X
      (prodOrientation realOrientation (oS.orient p)) (o.orient (ι p)))
      (LinearMap.ext fun v => ?_)) hν
    show v.1 • ν + differential (𝓡 2) (𝓡 3) ι p v.2 = differential (𝓡 2) (𝓡 3) ι p v.2 + v.1 • ν
    exact add_comm _ _
  refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint (I := (𝓡 2).prod 𝓘(ℝ))) ?_ ho.bijective, ho⟩
  have hs : ContinuousAt (fun z : S × ℝ => extChartAt (𝓡 3) (ι p) (ι z.1) + z.2 • ν) (p, 0) := by
    refine ContinuousAt.add (ContinuousAt.comp (g := extChartAt (𝓡 3) (ι p))
      (f := fun z : S × ℝ => ι z.1) ?_ ?_) ?_
    · exact continuousAt_extChartAt (ι p)
    · exact hι.continuous.continuousAt.comp continuousAt_fst
    · fun_prop
  have h1 : ∀ᶠ z : S × ℝ in 𝓝 (p, 0), ι z.1 ∈ (chartAt E3 (ι p)).source :=
    (hι.continuous.comp continuous_fst).continuousAt.eventually_mem (chart_source_mem_nhds E3 (ι p))
  have h2 : ∀ᶠ z : S × ℝ in 𝓝 (p, 0), extChartAt (𝓡 3) (ι p) (ι z.1) + z.2 • ν ∈
      (extChartAt (𝓡 3) (ι p)).target :=
    hs.eventually_mem (by
      simp only [zero_smul, add_zero]
      exact extChartAt_target_mem_nhds _)
  filter_upwards [h1, h2] with z hz1 hz2
  have h3 : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, E3) ∞
      (fun z : S × ℝ => extChartAt (𝓡 3) (ι p) (ι z.1)) z :=
    (contMDiffAt_extChartAt' hz1).comp z ((hι _).comp z contMDiffAt_fst)
  exact ContMDiffAt.comp z (g := (extChartAt (𝓡 3) (ι p)).symm)
    (f := fun z : S × ℝ => extChartAt (𝓡 3) (ι p) (ι z.1) + z.2 • ν)
    ((contMDiffOn_extChartAt_symm (ι p)).contMDiffAt
      ((isOpen_extChartAt_target (ι p)).mem_nhds hz2))
    (h3.add (contMDiffAt_snd.smul contMDiffAt_const))

/-- Near each point an oriented embedding of a Heegaard surface extends to a positive product
neighbourhood which goes from the lower to the upper side. -/
theorem exists_localCollar {Hd : PointedHeegaardDiagram} {T : ClosedOrientedManifold 3}
    {ι : Hd.surface → T.carrier} {U V : Set T.carrier} (h : Hd.IsOrientedEmbedding T ι U V)
    (p : Hd.surface) :
    ∃ G : Hd.surface × ℝ → T.carrier,
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ G (p, 0) ∧
      PreservesOrientation (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) G (p, 0)).toLinearMap
        (prodOrientation (Hd.orientation.orient p) realOrientation)
        (T.orientation.orient (G (p, 0))) ∧
      (∀ᶠ q in 𝓝 p, G (q, 0) = ι q) ∧
      ∀ᶠ z in 𝓝 (p, (0 : ℝ)), (G z ∈ U ↔ z.2 ≤ 0) ∧ (G z ∈ V ↔ 0 ≤ z.2) := by
  obtain ⟨hι, hs, hr, -, -, hν⟩ := h
  obtain ⟨ν, hV, hU, ho⟩ := hν p
  obtain ⟨hG, hGo⟩ := isLocalDiffeomorphAt_normalPush hι.contMDiff ho
  have h0 : ∀ᶠ q in 𝓝 p, normalPush ι p ν (q, 0) = ι q := by
    filter_upwards [hι.isEmbedding.continuous.continuousAt.eventually_mem
      (extChartAt_source_mem_nhds (I := 𝓡 3) (ι p))] with q hq using normalPush_zero hq
  have := ChartedSpace.locallyConnectedSpace E2 Hd.surface
  refine ⟨normalPush ι p ν, hG, hGo, h0, ?_⟩
  obtain ⟨Φ, hΦ, hGΦ⟩ := hG
  exact eventually_mem_sides_iff (Φ.open_source.mem_nhds hΦ)
    (Φ.contMDiffOn.continuousOn.congr hGΦ) (Φ.injOn.congr hGΦ.symm) hι.isEmbedding h0
    hs.isClosed_left hs.isClosed_right (fun x => hs.union_eq_univ.ge (mem_univ x)) hr hV hU

end Published3.Links.DiagramCode
