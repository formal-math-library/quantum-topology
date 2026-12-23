/-
Flat tangles of a planar handlebody over a disc are known by the ends which they join.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.DiscArcs
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatCollars
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.IsotopicTangles
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.LiftedIsotopy
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.MatchedEnds
import Canon.Lemmas.Skein.Relative.ArcRead

/-!
# Flat tangles over a disc

A planar handlebody is a rounded product over a part of a surface.  When this part is a closed disc,
two flat tangles without closed bands whose centre lines join the same ends are isotopic, so they
have the same vector.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.eqvGen_of_disc`: the isotopy.
* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.mk_eq_mk_of_disc`: the vectors are equal.
-/

open scoped Manifold ContDiff Topology
open BordismB WRT Set Function Manifold Skein Skein.KRel

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- **A relative framed link of an embedded manifold** is one of its image. -/
theorem isRelLinkParam_image {W : Type*} [TopologicalSpace W] [T2Space W] {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H W] [IsManifold I ∞ W] [BoundarylessManifold I W]
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    [IsManifold (𝓡∂ (2 + 1)) ∞ X] [CompactSpace X] {κ : X → W} {k n m : ℕ} {ξ : Fin k → ℝ → X}
    {b : Fin n → ℝ × ℝ → X} {a : Fin m → ℝ × ℝ → X} (hκ : ContMDiff (𝓡∂ (2 + 1)) I ∞ κ)
    (hinj : Injective κ) (hbij : ∀ y, Bijective (mfderiv (𝓡∂ (2 + 1)) I κ y))
    (h : IsRelLinkParam (𝓡∂ (2 + 1)) univ ξ b a) :
    IsRelLinkParam I (range κ) (fun i t => κ (ξ i t)) (fun i p => κ (b i p))
      fun j p => κ (a j p) := by
  have hint := mem_interior_range_iff hκ hinj hbij
  have key : ∀ x, x ∈ univ \ regionBoundary (𝓡∂ (2 + 1)) univ ↔
      κ x ∈ range κ \ regionBoundary I (range κ) := fun x => by
    rw [mem_diff_regionBoundary_iff, mem_diff_regionBoundary_iff, hint, interior_univ,
      and_iff_right (mem_univ x), and_iff_left BoundarylessManifold.isInteriorPoint]
  exact h.comp_left hκ hinj.injOn (fun x _ => (hbij x).1)
    (fun x _ hx => (key x).1 ⟨mem_univ x, hx⟩)
    (fun x _ hx => ⟨mem_range_self x, by_contra fun h => ((key x).2 ⟨mem_range_self x, h⟩).2 hx⟩)
    fun _ _ _ _ _ => rfl

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] {nV nE : ℕ} {G : StripGraph F nV nE} {o : Manifold.Orientation (𝓡 2) F}
  {point : Fin nV → ℕ} {S E : ExtendedSurface} {P : BandedPoints S} {H : ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ} {ρ : F → ℝ} {T T' K K' : Set H.toBordismB.carrier}

/-- **Flat tangles over a disc which join the same ends are isotopic.** -/
theorem IsFlatPresentation.eqvGen_of_disc (hκ : IsFlatPresentation G o point P H κ)
    (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1}) (e : {x | 0 ≤ ρ x} ≃ₜ Metric.closedBall (0 : ℂ) 1)
    (hT : P.IsTangle H.toBordismB.outCollar T) (hT' : P.IsTangle H.toBordismB.outCollar T')
    (hK : Directed.IsRelFramingOf (𝓡∂ (2 + 1)) univ
      (fun j t => H.toBordismB.outCollar (halfLineMk 0, P.cable j t)) T K)
    (hK' : Directed.IsRelFramingOf (𝓡∂ (2 + 1)) univ
      (fun j t => H.toBordismB.outCollar (halfLineMk 0, P.cable j t)) T' K')
    (h0 : κ '' T ⊆ univ ×ˢ {0}) (h0' : κ '' T' ⊆ univ ×ˢ {0})
    (hc : ∀ x ∈ K,
      (connectedComponentIn K x ∩ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier).Nonempty)
    (hc' : ∀ x ∈ K',
      (connectedComponentIn K' x ∩ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier).Nonempty)
    (hpair : ∀ x ∈ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier,
      connectedComponentIn K x ∩ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier =
        connectedComponentIn K' x ∩ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier) :
    Relation.EqvGen (Directed.RelBandIsotopic (𝓡∂ (2 + 1)) univ fun j t =>
      H.toBordismB.outCollar (halfLineMk 0, P.cable j t)) T T' := by
  obtain ⟨-, n, m, b, a, hp, hTe, rfl⟩ := hK
  obtain ⟨-, n', m', b', a', hp', hTe', rfl⟩ := hK'
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcm := H.toBordismB.isCollarMap_outCollar
  simp only [← regionBoundary_univ_eq_boundary] at hc hc' hpair
  obtain rfl := eq_zero_of_forall_inter_nonempty hp hc
  obtain rfl := eq_zero_of_forall_inter_nonempty hp' hc'
  obtain ⟨a'', hp'', hs'', he''⟩ := exists_matched_ends (fun i i' h => (BandedPoints.cable_eq_cable
    hz hz (Prod.ext_iff.1 (hcm.injective h)).2).1) hp hp' hpair
  -- both have products at their ends
  obtain ⟨ε, hε, hP⟩ := hT.2
  obtain ⟨ε', hε', hP'⟩ := hT'.2
  obtain ⟨a₁, δ₁, hδ₁, -, hp₁, hs₁, h0₁, hpr₁⟩ := hp.exists_productEnds hcm P.contMDiffOn_cable
    P.mfderivWithin_cable_ne_zero (fun i i' t ht t' ht' h => BandedPoints.cable_eq_cable ht ht' h)
    hε (hTe ▸ hP) one_pos
  obtain ⟨a₂, δ₂, hδ₂, -, hp₂, hs₂, h0₂, hpr₂⟩ := hp''.exists_productEnds hcm P.contMDiffOn_cable
    P.mfderivWithin_cable_ne_zero (fun i i' t ht t' ht' h => BandedPoints.cable_eq_cable ht ht' h)
    hε' (by rw [hs'', ← hTe']; exact hP') one_pos
  have hend : ∀ j, ∀ q ∈ bandRect, q.1 ≤ min δ₁ δ₂ ∨ 1 - min δ₁ δ₂ ≤ q.1 → a₂ j q = a₁ j q := by
    intro j
    have key : ∀ e, ∀ s ∈ Icc (0 : ℝ) (min δ₁ δ₂), ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a₂ j) e (s, t) = endGerm (a₁ j) e (s, t) := by
      intro e s hs t ht
      obtain ⟨i, hi⟩ := hp.exists_endGerm_zero_eq j e
      have h1 : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a'' j) e (0, t) = endGerm (a j) e (0, t) := by
        intro t ht
        cases e
        · exact (he'' j (-t) ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩).1
        · rw [endGerm_true, endGerm_true, sub_zero]
          exact (he'' j t ht).2
      rw [hpr₂ j e i (fun t ht => (h1 t ht).trans (hi t ht)) s
        ⟨hs.1, hs.2.trans (min_le_right _ _)⟩ t ht, hpr₁ j e i hi s
        ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ t ht]
    rintro ⟨s, t⟩ ⟨hs, ht⟩ (h | h)
    · have h1 := key false s ⟨hs.1, h⟩ (-t) ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
      rwa [endGerm_false, endGerm_false, neg_neg] at h1
    · have h1 := key true (1 - s) ⟨sub_nonneg.2 hs.2, sub_le_comm.1 h⟩ t ht
      rwa [endGerm_true, endGerm_true, sub_sub_cancel] at h1
  -- the shadows
  have hint := mem_interior_range_iff hκ.contMDiff hκ.injective hκ.bijective_mfderiv
  obtain rfl : b = b' := Subsingleton.elim _ _
  have hpush : ∀ {c : Fin m → ℝ × ℝ → H.toBordismB.carrier} {T : Set H.toBordismB.carrier},
      IsRelLinkParam (𝓡∂ (2 + 1)) univ
        (fun j t => H.toBordismB.outCollar (halfLineMk 0, P.cable j t)) b c →
      T = bandSet b ∪ arcSet c → κ '' T ⊆ univ ×ˢ {0} →
      IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) (range κ)
        (fun j t => κ (H.toBordismB.outCollar (halfLineMk 0, P.cable j t)))
        (fun i q => ((κ (b i q)).1, (0 : ℝ))) (fun j q => ((κ (c j q)).1, (0 : ℝ))) ∧
      bandSet (fun i q => ((κ (b i q)).1, (0 : ℝ))) ∪ arcSet (fun j q => ((κ (c j q)).1, (0 : ℝ))) =
        κ '' T := by
    intro c T hc hT h0
    have hlev : ∀ j, ∀ p ∈ bandRect, ((κ (c j p)).1, (0 : ℝ)) = κ (c j p) := fun j p hp =>
      Prod.ext rfl (h0 (mem_image_of_mem κ (hT ▸ Or.inr
        ⟨j, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩))).2.symm
    have hb : (fun i q => ((κ (b i q)).1, (0 : ℝ))) = fun i q => κ (b i q) := Subsingleton.elim _ _
    refine ⟨hb ▸ ArcUnit.isRelLinkParam_congr (isRelLinkParam_image hκ.contMDiff hκ.injective
      hκ.bijective_mfderiv hc) hlev, ?_⟩
    rw [hb, arcSet_congr hlev, hT, image_union, bandSet_comp, arcSet_map]
  obtain ⟨g₁, e₁⟩ := hpush hp₁ (hTe.trans (by rw [hs₁])) h0
  obtain ⟨g₂, e₂⟩ := hpush hp₂ (hTe'.trans (by rw [hs₂, hs''])) h0'
  obtain ⟨ρ', hρ', hr', hint'⟩ := hκ.exists_isGraphRegion
  have hρρ' : {x | 0 ≤ ρ x} = {x | 0 ≤ ρ' x} := by
    ext x
    simpa using Set.ext_iff.1 (hr.symm.trans hr') (x, 0)
  have key := FurtherTheorems.GraphLikeBasis.eqvGen_of_disc e (N := range κ) (fun x hx => ?_)
    (fun x => ?_) g₁ g₂ (lt_min hδ₁ hδ₂) fun j q hq hq' => by rw [hend j q hq hq']
  · rw [e₁, e₂] at key
    have h1 := Quot.eqvGen_exact (congrArg (Quot.map (κ ⁻¹' ·) fun L L' =>
      relBandIsotopic_preimage hκ.contMDiff hκ.injective hκ.bijective_mfderiv)
      (Quot.eqvGen_sound key))
    simpa only [preimage_image_eq _ hκ.injective] using h1
  · exact (show (0 : ℝ) ^ 2 ≤ ρ x from hr.subset hx).trans_eq' (by norm_num)
  · rw [hρρ', mem_interior_iff_pos hρ'.contMDiff hρ'.regular]
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨y, hy⟩ := interior_subset hx
      rw [← hy, hint, hint', hy] at hx
      simpa using hx
    · obtain ⟨y, hy⟩ := hr'.superset (show ((x, 0) : F × ℝ).2 ^ 2 ≤ ρ' x by simpa using hx.le)
      rw [← hy, hint, hint', hy]
      simpa using hx

/-- **Flat tangles over a disc which join the same ends have the same vector.** -/
theorem IsFlatPresentation.mk_eq_mk_of_disc {p : ℕ} {A : ℂˣ} [IsEmpty E.surface.carrier]
    (hu : HasUniqueValues p A) (hκ : IsFlatPresentation G o point P H κ)
    (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (hB : Nonempty ({x | 0 ≤ ρ x} ≃ₜ Metric.closedBall (0 : ℂ) 1))
    (hT : P.IsTangle H.toBordismB.outCollar T) (hT' : P.IsTangle H.toBordismB.outCollar T')
    (hK : Directed.IsRelFramingOf (𝓡∂ (2 + 1)) univ
      (fun j t => H.toBordismB.outCollar (halfLineMk 0, P.cable j t)) T K)
    (hK' : Directed.IsRelFramingOf (𝓡∂ (2 + 1)) univ
      (fun j t => H.toBordismB.outCollar (halfLineMk 0, P.cable j t)) T' K')
    (h0 : κ '' T ⊆ univ ×ˢ {0}) (h0' : κ '' T' ⊆ univ ×ˢ {0})
    (hc : ∀ x ∈ K,
      (connectedComponentIn K x ∩ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier).Nonempty)
    (hc' : ∀ x ∈ K',
      (connectedComponentIn K' x ∩ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier).Nonempty)
    (hpair : ∀ x ∈ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier,
      connectedComponentIn K x ∩ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier =
        connectedComponentIn K' x ∩ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier) :
    PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩ =
      PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T', hT'⟩ := by
  obtain ⟨e⟩ := hB
  exact mk_eq_mk_of_relBandIsotopic hu hT hT'
    (hκ.eqvGen_of_disc hr e hT hT' hK hK' h0 h0' hc hc' hpair)

end FurtherTheorems.GraphLikeBasis
