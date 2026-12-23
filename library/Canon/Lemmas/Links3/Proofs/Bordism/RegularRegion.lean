/-
Regions of a manifold realised by bordisms and regular domains.
-/
import Canon.Bordism.Domain
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Bordism.OutgoingRegion.Basic
import Canon.Lemmas.Links3.Manifold.EmbeddedRange
import Canon.Lemmas.Manifold.HalfLineDeriv
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Published3.Bordism.RegularDomain

/-!
# Regions realised by bordisms

`BordismB.IsOutgoingRegion` says that a bordism from the empty manifold is the inclusion of a
region of an oriented manifold, in terms of local diffeomorphisms off the boundary and near it.
Officially the bordism is a domain of the manifold, `BordismB.IsDomain`, without points on the
boundary of the manifold, and the region is a regular domain, `Published3.IsRegularDomain`.

## Main results

* `Published3.Links.RegularRegion.exists_bicollar`: a smooth map of a half cylinder continues
  across the edge.
* `Published3.Links.RegularRegion.isOutgoingRegion_iff`: the two notions of a region.
* `Published3.Links.RegularRegion.isRegularDomain`: the region is a regular domain.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

namespace Published3.Links.RegularRegion

variable {m : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  [IsManifold (𝓡∂ (m + 1)) ∞ X]

/-- The inclusion of the half cylinder `[0, ∞) × L` in `ℝ × L` is smooth. -/
theorem contMDiff_coord {L : Type} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) L] :
    ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (Prod.map halfLineCoord id : EuclideanHalfSpace 1 × L → ℝ × L) :=
  contMDiff_halfLineCoord.prodMap contMDiff_id

/-- The inclusion of the half cylinder `[0, ∞) × L` in `ℝ × L` has bijective differentials. -/
theorem bijective_mfderiv_coord {L : Type} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) L] (p : EuclideanHalfSpace 1 × L) :
    Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) (Prod.map halfLineCoord id) p) := by
  rw [mfderiv_prodMap (hasMFDerivAt_halfLineCoord p.1).mdifferentiableAt mdifferentiableAt_id,
    (hasMFDerivAt_halfLineCoord p.1).mfderiv, mfderiv_id]
  refine Bijective.prodMap (f := fun v : EuclideanSpace ℝ (Fin 1) => v 0) ⟨fun a b h => ?_, fun x =>
    ⟨EuclideanSpace.single 0 x, by simp⟩⟩ bijective_id
  ext i
  rw [Subsingleton.elim i 0]
  exact h

omit [IsManifold (𝓡∂ (m + 1)) ∞ X] in
/-- The differential of a map of the cylinder `ℝ × L` is invertible if the one of its restriction
to the half cylinder is, and conversely. -/
theorem bijective_mfderiv_iff {L : Type} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) L] {h : EuclideanHalfSpace 1 × L → X} {β : ℝ × L → X}
    {y : L} (hβ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) β (0, y))
    (hev : h =ᶠ[𝓝 (halfLineMk 0, y)] β ∘ Prod.map halfLineCoord id) :
    Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) h (halfLineMk 0, y)) ↔
      Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) β (0, y)) := by
  have h0 : ((0 : ℝ), y) = Prod.map halfLineCoord id ((halfLineMk 0, y) :
    EuclideanHalfSpace 1 × L) := Prod.ext (halfLineCoord_mk_of_nonneg le_rfl).symm rfl
  rw [h0] at hβ ⊢
  rw [((hβ.hasMFDerivAt.comp _
    (contMDiff_coord.mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq hev).mfderiv]
  exact Bijective.of_comp_iff _ (bijective_mfderiv_coord _)

/-- A smooth map of the half cylinder `[0, ∞) × L` which has an invertible differential at a point
of the edge and maps this point to an interior point continues across the edge. -/
theorem exists_bicollar {L : Type} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) L] [IsManifold (𝓡 m) ∞ L]
    {h : EuclideanHalfSpace 1 × L → X} (hh : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ h)
    (y : L) (hint : (𝓡∂ (m + 1)).IsInteriorPoint (h (halfLineMk 0, y)))
    (hbij : Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) h (halfLineMk 0, y))) :
    ∃ β : ℝ × L → X, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β (0, y) ∧
      ∀ᶠ p in 𝓝 ((halfLineMk 0, y) : EuclideanHalfSpace 1 × L),
        h p = β (halfLineCoord p.1, p.2) := by
  set φ := extChartAt (𝓡∂ (m + 1)) (h (halfLineMk 0, y))
  set ψ := extChartAt (𝓡 m) y
  have hφs : φ.source ∈ 𝓝 (h (halfLineMk 0, y)) := extChartAt_source_mem_nhds _
  let c : ℝ × EuclideanSpace ℝ (Fin m) → EuclideanHalfSpace 1 × L :=
    fun q => (halfLineMk q.1, ψ.symm q.2)
  have hc : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ((𝓡∂ 1).prod (𝓡 m)) ∞ c
      {q | q.2 ∈ ψ.target ∧ 0 ≤ q.1} := by
    refine ContMDiffOn.prodMk (contMDiffOn_iff_halfLineCoord_comp.2 ?_)
      ((contMDiffOn_extChartAt_symm y).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.1)
    exact contDiff_fst.contMDiff.contMDiffOn.congr fun q hq => halfLineCoord_mk_of_nonneg hq.2
  have hcy : c (0, ψ y) = (halfLineMk 0, y) := Prod.ext rfl (extChartAt_to_inv y)
  have hcc : ContinuousAt c (0, ψ y) :=
    (continuous_halfLineMk.comp continuous_fst).continuousAt.prodMk
      (ContinuousAt.comp (f := Prod.snd) (continuousAt_extChartAt_symm y) continuousAt_snd)
  let U : Set (ℝ × EuclideanSpace ℝ (Fin m)) := {q | q.2 ∈ ψ.target ∧ h (c q) ∈ φ.source}
  have hU : U ∈ 𝓝 ((0, ψ y) : ℝ × EuclideanSpace ℝ (Fin m)) := by
    have ht : ψ.target ∈ 𝓝 (ψ y) := extChartAt_target_mem_nhds y
    refine inter_mem (continuousAt_snd.preimage_mem_nhds ht) ?_
    refine (hh.continuous.continuousAt.comp hcc).preimage_mem_nhds ?_
    rw [comp_apply, hcy]
    exact hφs
  obtain ⟨g, O, hO, h0, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
    (f := fun q => φ (h (c q))) (U := U) (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m)))
    (e := (1, 0)) rfl (a := 0) (by
      refine ContMDiffOn.contDiffOn ?_
      exact (contMDiffOn_extChartAt (x := h (halfLineMk 0, y))).comp
        (hh.comp_contMDiffOn (hc.mono fun q hq => ⟨hq.1.1, hq.2⟩)) fun q hq => by
          rw [← extChartAt_source (𝓡∂ (m + 1))]
          exact hq.1.2) hU
  have hg0 : g (0, ψ y) = φ (h (halfLineMk 0, y)) := by
    rw [hgf _ h0 (le_refl (0 : ℝ)), hcy]
  let ψ' : ℝ × L → ℝ × EuclideanSpace ℝ (Fin m) := fun p => (p.1, ψ p.2)
  have hψc : ContinuousAt ψ' (0, y) := continuousAt_fst.prodMk
    (ContinuousAt.comp (f := Prod.snd) (continuousAt_extChartAt y) continuousAt_snd)
  have hsource : ∀ᶠ p in 𝓝 ((0, y) : ℝ × L), p.2 ∈ ψ.source :=
    continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds y)
  have hO' : ∀ᶠ p in 𝓝 ((0, y) : ℝ × L), ψ' p ∈ O := hψc.preimage_mem_nhds (hO.mem_nhds h0)
  let β : ℝ × L → X := fun p => φ.symm (g (ψ' p))
  have hβ : ∀ᶠ p in 𝓝 ((0, y) : ℝ × L),
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β p := by
    have htarget : ∀ᶠ p in 𝓝 ((0, y) : ℝ × L), g (ψ' p) ∈ interior φ.target := by
      refine ContinuousAt.preimage_mem_nhds (f := g ∘ ψ')
        (ContinuousAt.comp (hg.continuousOn.continuousAt (hO.mem_nhds h0)) hψc) ?_
      rw [comp_apply, hg0]
      exact isOpen_interior.mem_nhds (ModelWithCorners.isInteriorPoint_iff.1 hint)
    filter_upwards [hsource, hO', htarget] with p h1 h2 h3
    have h4 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞ ψ' p :=
      contMDiffAt_fst.prodMk_space
        ((contMDiffAt_extChartAt' ((extChartAt_source (𝓡 m) y) ▸ h1)).comp p contMDiffAt_snd)
    exact ((contMDiffOn_extChartAt_symm _).contMDiffAt (mem_interior_iff_mem_nhds.1 h3)).comp p
      (((hg.contDiffAt (hO.mem_nhds h2)).contMDiffAt).comp p h4)
  have hκ0 : Prod.map halfLineCoord id ((halfLineMk 0, y) : EuclideanHalfSpace 1 × L) = (0, y) :=
    Prod.ext (halfLineCoord_mk_of_nonneg le_rfl) rfl
  have hκn : Tendsto (Prod.map halfLineCoord id : EuclideanHalfSpace 1 × L → ℝ × L)
      (𝓝 (halfLineMk 0, y)) (𝓝 (0, y)) := hκ0 ▸ (contMDiff_coord (m := m)).continuous.continuousAt
  have hev : h =ᶠ[𝓝 ((halfLineMk 0, y) : EuclideanHalfSpace 1 × L)]
      β ∘ Prod.map halfLineCoord id := by
    filter_upwards [hκn.eventually hsource, hκn.eventually hO',
      hh.continuous.continuousAt.preimage_mem_nhds hφs] with p h1 h2 h3
    have h4 : c (ψ' (Prod.map halfLineCoord id p)) = p :=
      Prod.ext (halfLineMk_coord p.1) (ψ.left_inv h1)
    change h p = φ.symm (g (ψ' (Prod.map halfLineCoord id p)))
    rw [hgf _ h2 (halfLineCoord_nonneg p.1), h4]
    exact (φ.left_inv h3).symm
  exact ⟨β, isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hβ ((bijective_mfderiv_iff
      (hβ.self_of_nhds.mdifferentiableAt (by simp)) hev).1 hbij), hev⟩

variable {L : BordismB.ClosedOrientedManifold m}
  {W : BordismB (BordismB.ClosedOrientedManifold.empty m) L}

/-- The boundary of a bordism from the empty manifold is the foot of the outgoing collar. -/
theorem isInteriorPoint_iff (w : W.carrier) :
    (𝓡∂ (m + 1)).IsInteriorPoint w ↔ w ∉ W.outCollar '' {p | p.1.1 0 = 0} := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  change ¬ w ∈ (𝓡∂ (m + 1)).boundary W.carrier ↔ _
  rw [W.boundary_eq, mem_union, or_iff_right]
  rintro ⟨p, -, -⟩
  exact p.2.elim

/-- The boundary of a bordism from the empty manifold is in the closure of its interior. -/
theorem mem_closure_interior (y : L.carrier) :
    W.outCollar (halfLineMk 0, y) ∈ closure {w | (𝓡∂ (m + 1)).IsInteriorPoint w} := by
  have hc : Continuous fun t : ℝ => W.outCollar (halfLineMk t, y) :=
    W.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
      (continuous_halfLineMk.prodMk continuous_const)
  refine map_mem_closure (f := fun t : ℝ => W.outCollar (halfLineMk t, y)) hc
    (s := Ioi (0 : ℝ)) (by simp) fun t ht => (isInteriorPoint_iff _).2 ?_
  rintro ⟨p, hp, he⟩
  rw [W.injective_outCollar he] at hp
  exact (ne_of_gt ht) ((halfLineCoord_mk_of_nonneg (le_of_lt ht)).symm.trans hp)

omit [IsManifold (𝓡∂ (m + 1)) ∞ X] in
/-- The differential of a map on a bordism is invertible if the one of its composite with the
outgoing collar is, and conversely. -/
theorem bijective_mfderiv_comp_outCollar_iff {j : W.carrier → X}
    (hj : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j) (p : EuclideanHalfSpace 1 × L.carrier) :
    Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) (j ∘ W.outCollar) p) ↔
      Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j (W.outCollar p)) := by
  have hc := W.isLocalDiffeomorph_outCollar p
  rw [mfderiv_comp p (hj.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))]
  exact Bijective.of_comp_iff _ (hc.mfderivToContinuousLinearEquiv (by simp)).bijective

/-- **A bordism realises a region of an oriented manifold exactly if it is a domain with this
image**, for regions without points on the boundary of the manifold. -/
theorem isOutgoingRegion_iff [T2Space X] {o : Manifold.Orientation (𝓡∂ (m + 1)) X} {P : Set X}
    {j : W.carrier → X} : BordismB.IsOutgoingRegion o P W j ↔
      (BordismB.IsDomain o W j ∧ range j = P) ∧ ∀ x ∈ P, (𝓡∂ (m + 1)).IsInteriorPoint x := by
  constructor
  · intro h
    have hb : ∀ y, Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j
        (W.outCollar (halfLineMk 0, y))) := fun y => by
      obtain ⟨β, hβ, hev⟩ := h.exists_bicollar y
      exact (bijective_mfderiv_comp_outCollar_iff h.contMDiff _).1
        ((bijective_mfderiv_iff (hβ.mdifferentiableAt (by simp)) hev).2
          (hβ.mfderivToContinuousLinearEquiv (by simp)).bijective)
    refine ⟨⟨⟨h.injective, h.contMDiff, fun J S _ _ f s hs => h.contMDiffAt_of_comp hs,
      fun w => ?_⟩, h.range_eq⟩, ?_⟩
    · by_cases hw : w ∈ W.outCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := BordismB.IsOutgoingRegion.exists_eq_outCollar_zero hw
        exact Orientation.preservesAt_of_mem_closure ((h.contMDiff _).of_le (by simp)) (hb y)
          (closure_mono (fun w hw => h.preservesAt w ((isInteriorPoint_iff w).1 hw))
            (mem_closure_interior y))
      · exact h.preservesAt w hw
    · rw [← h.range_eq]
      rintro _ ⟨w, rfl⟩
      by_cases hw : w ∈ W.outCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := BordismB.IsOutgoingRegion.exists_eq_outCollar_zero hw
        obtain ⟨β, hβ, hev⟩ := h.exists_bicollar y
        have h0 := hev.self_of_nhds
        rw [halfLineCoord_mk_of_nonneg le_rfl] at h0
        rw [h0]
        exact (hβ.isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
      · exact ((h.isLocalDiffeomorphAt w hw).isInteriorPoint_iff (by simp)).1
          ((isInteriorPoint_iff w).2 hw)
  · rintro ⟨⟨⟨hinj, hj, -, ho⟩, hP⟩, hint⟩
    have hi : ∀ w, (𝓡∂ (m + 1)).IsInteriorPoint (j w) := fun w => hint _ (hP ▸ mem_range_self w)
    refine ⟨hj.continuous, hinj, hP, fun w hw => (ho w).isLocalDiffeomorphAt
      ((isInteriorPoint_iff w).2 hw) (Eventually.of_forall hj), fun w _ => ho w, fun y => ?_⟩
    refine exists_bicollar (hj.comp W.isLocalDiffeomorph_outCollar.contMDiff) y (hi _)
      ((bijective_mfderiv_comp_outCollar_iff hj _).2 ?_)
    obtain ⟨A, hA, -⟩ := ho (W.outCollar (halfLineMk 0, y))
    rw [show ⇑(mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j (W.outCollar (halfLineMk 0, y))) = A from
      funext fun v => (hA v).symm]
    exact A.bijective

/-- The regions that bordisms realise are regular domains. -/
theorem isRegularDomain [T2Space X] {o : Manifold.Orientation (𝓡∂ (m + 1)) X} {P : Set X}
    {j : W.carrier → X} (h : BordismB.IsOutgoingRegion o P W j) :
    IsRegularDomain (𝓡∂ (m + 1)) P := by
  obtain ⟨⟨⟨hinj, hj, -, ho⟩, rfl⟩, -⟩ := isOutgoingRegion_iff.1 h
  have hc := hj.continuous.isClosedEmbedding hinj
  obtain ⟨c, hm, hv, -⟩ := exists_isEmbeddedSubmanifold_range (IA := 𝓡∂ (m + 1)) (I := 𝓡∂ (m + 1))
    ⟨hc.isEmbedding, hj, fun w => by
      obtain ⟨A, hA, -⟩ := ho w
      rw [show ⇑(mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j w) = A from funext fun v => (hA v).symm]
      exact A.injective⟩
  exact ⟨hc.isClosed_range, c, hm, hv⟩

end Published3.Links.RegularRegion
