import Canon.Lemmas.FurtherProofs.BlobAction.DiffuseMeasures
import Canon.Lemmas.FurtherProofs.BlobAction.MovedParts
import Canon.Lemmas.FurtherProofs.BlobAction.Proofs.BlobBoxes
import Canon.Lemmas.FurtherProofs.BlobAction.RegionInteriors
import Canon.Lemmas.FurtherProofs.BlobAction.SmallRegions
import Canon.Lemmas.FurtherProofs.PLTopology.PartFibres
import Canon.Lemmas.Topology.MeagreReal

/-!
# Enlarging small regions near a point

Small regions inside a region `v₀` can be enlarged within `v₀`, monotonically and so that they stay
small, until they contain a neighbourhood of a given point of `v₀`.

## Main definitions

* `PLBlob.Region.Site v₀`: one of the balls of `v₀`, or the whole manifold.

## Main results

* `PLBlob.Region.exists_enlarges`: small regions can be enlarged near each point.
-/

open Set Filter Topology MeasureTheory PLTopology FurtherProofs.BlobAction
open scoped ENNReal

noncomputable section

namespace PLBlob.Region

variable {n k : ℕ} {S : SystemOfFields n} {X : Manifold (k + 1)}

/-- A part of `v₀`: one of its balls, or the whole manifold. -/
structure Site (v₀ : WithTop (Region S X)) where
  /-- The part as a manifold. -/
  space : Manifold (k + 1)
  /-- The map to the manifold. -/
  map : space → X
  isPart_map : IsPart map
  /-- The part itself, if it is a blob. -/
  blobs : Finset (Blob X)
  exists_homeo : ∀ b ∈ blobs, ∃ e : b.ball.Homeo space, map ∘ e = b.map
  exists_hasPart : ∀ Φ x, S.IsCut Φ x → blobs ⊆ Φ → ∃ (M : Manifold (k + 1))
    (h : GluingSequence M X) (m : S.Field M), S.Splits h x m ∧ (∀ b ∈ Φ, h.HasPart b.map) ∧
      h.HasPart map
  isPlace : IsPlace S v₀ {b | ∃ s : b.ball → space, IsPart s ∧ map ∘ s = b.map} blobs

/-- The parts of `v₀` have no common blobs, and they cover the interior of `v₀`. -/
theorem exists_sites (v₀ : WithTop (Region S X)) : ∃ (ι : Type) (_ : Finite ι) (P : ι → Site v₀),
    (∀ i j, ∀ b : Blob X, (∃ s : b.ball → (P i).space, IsPart s ∧ (P i).map ∘ s = b.map) →
      (∃ s : b.ball → (P j).space, IsPart s ∧ (P j).map ∘ s = b.map) → i = j) ∧
    ∀ x ∈ interiorHom S X v₀, x ∉ X.rim → ∃ i, x ∈ (P i).map '' (P i).space.rimᶜ := by
  induction v₀ using WithTop.recTopCoe with
  | top =>
    refine ⟨Unit, inferInstance, fun _ => ⟨X, id, isPart_id X, ∅, by simp, ?_, ?_⟩,
      fun _ _ _ _ _ => rfl, fun x _ hx => ⟨(), x, hx, rfl⟩⟩
    · rintro Φ x ⟨M, h, m, hm, hb⟩ -
      exact ⟨M, h, m, hm, hb, h.hasPart_id⟩
    · exact ⟨by simp, by simp [blobsOf], fun _ _ b' _ _ _ _ => ⟨b'.map, b'.isPart_map, rfl⟩,
        fun w hw => absurd hw (WithTop.coe_ne_top).symm⟩
  | coe v =>
    have key : ∀ {b : Blob X} {d T}, d ∈ v.blobs → T ∈ v.blobs → b ≤ d → b ≤ T → d = T :=
      fun hd hT hbd hbT => (v.isCut.le_or_le hd hT hbd hbT).elim (v.isAntichain.eq hd hT)
        fun h => (v.isAntichain.eq hT hd h).symm
    refine ⟨v.blobs, inferInstance, fun T => ⟨T.1.ball, T.1.map, T.1.isPart_map, {T.1}, ?_, ?_, ?_⟩,
      fun i j b hi hj => Subtype.ext (key i.2 j.2 hi hj), fun x hx _ => ?_⟩
    · intro b hb
      obtain rfl := Finset.mem_singleton.1 hb
      exact ⟨.refl _, rfl⟩
    · rintro Φ x ⟨M, h, m, hm, hb⟩ hΦ
      exact ⟨M, h, m, hm, hb, hb _ (hΦ (Finset.mem_singleton_self _))⟩
    · refine ⟨Finset.singleton_subset_iff.2 T.2, fun b hb hbT =>
        Finset.mem_singleton.2 (v.isAntichain.eq hb T.2 hbT), fun r hr b' hb' b hb hbb' => ?_,
        fun w hw b hb => ⟨T, (WithTop.coe_injective hw) ▸ T.2, hb⟩⟩
      obtain ⟨d, hd, hbd⟩ := (WithTop.coe_le_coe.1 hr).1 b' hb'
      exact key hd T.2 (hbb'.trans hbd) hb ▸ hbd
    · obtain ⟨b, hb, hx⟩ := mem_iUnion₂.1 hx
      exact ⟨⟨b, hb⟩, hx⟩

/-- **Regions are enlarged near a point.**  Small regions inside `v₀` can be enlarged, so that they
stay small and contain the points of `v₀` in a neighbourhood of the point `q`. -/
theorem exists_enlarge_nhds {μ : OuterMeasure X} (hμ : IsDiffuse μ) (v₀ : WithTop (Region S X))
    (q : X) : ∃ ν : OuterMeasure X, IsDiffuse ν ∧ ∃ V ∈ 𝓝 q, ∀ (F : Type) [Finite F] [Preorder F]
      (r : F →o Region S X), (∀ a, r a ∈ smallRegions ν ∧ r a ≤ v₀) → ∃ e : F →o Region S X,
        ∀ a, r a ≤ e a ∧ e a ∈ smallRegions μ ∧ e a ≤ v₀ ∧
          ∀ x ∈ V, x ∈ interiorHom S X v₀ → x ∉ X.rim → x ∈ (e a).interior := by
  classical
  obtain ⟨ι, _, P, hP, hcover⟩ := exists_sites v₀
  have hfin (i) := (P i).isPart_map.finite_preimage q
  -- the points of the parts over `q`, and boxes around them
  let J := Σ i, ((P i).map ⁻¹' {q})
  have : ∀ i, Finite ((P i).map ⁻¹' {q}) := hfin
  have := Fintype.ofFinite J
  let C (j : J) : BoxChart (P j.1).space j.2.1 := (nonempty_boxChart _ _).some
  obtain ⟨N, hN, hμN⟩ := isDiffuse_iff.1 hμ q (1 / 2) (by simp)
  choose U hU hUd using fun i => (hfin i).t2_separation
  have hε : ∀ j : J, ∃ ε > 0, ε < (C j).size ∧ ∀ y, (C j).radius y ≤ ε →
      (P j.1).map y ∈ N ∧ y ∈ U j.1 j.2 := fun j => by
    obtain ⟨ε, hε, h⟩ := (C j).exists_forall_radius_le (inter_mem
      ((P j.1).isPart_map.isPL.continuous.continuousAt.preimage_mem_nhds
        (by rw [show (P j.1).map j.2 = q from j.2.2]; exact hN))
      ((hU j.1 j.2).2.mem_nhds (hU j.1 j.2).1))
    exact ⟨min ε ((C j).size / 2), lt_min hε (half_pos (C j).size_pos),
      (min_le_right _ _).trans_lt (half_lt_self (C j).size_pos),
      fun y hy => h y (hy.trans (min_le_left _ _))⟩
  choose ε hε hεC hεN using hε
  let I (j : J) := Ioo (ε j / 2) (ε j)
  have hI (j) : I j ⊆ Ioo 0 (C j).size := Ioo_subset_Ioo (half_pos (hε j)).le (hεC j).le
  let B (j : J) := (C j).boxes S (P j.1).isPart_map (P j.1).exists_homeo (P j.1).exists_hasPart
    (hI j)
  have hne : ∀ i j : J, i ≠ j → ∀ t ∈ I i, ∀ t' ∈ I j,
      (∃ s : ((B i).box t).ball → (P j.1).space, IsPart s ∧ (P j.1).map ∘ s = ((B i).box t).map) →
        t' ∉ (B j).levels ((B i).box t) := by
    rintro ⟨i, y⟩ ⟨j, y'⟩ hij t ht t' ht' hA ⟨s, hs, hsE, x, hx⟩
    obtain rfl := hP i j _ ((B ⟨i, y⟩).box_mem ht) hA
    obtain ⟨u, hu, hup, huE⟩ := BoxChart.isBlob_blob (P i).isPart_map (hI ⟨i, y⟩ ht)
    obtain rfl := (P i).isPart_map.eq_of_comp_eq hs hup.isPL.continuous (hsE.trans huE.symm)
    have h1 := hu.range_eq.subset (mem_range_self x)
    exact (hUd i y.2 y'.2 fun h => hij (by rw [Subtype.ext h])).le_bot
      ⟨(hεN ⟨i, y⟩ _ (h1.trans ht.2.le)).2, (hεN ⟨i, y'⟩ _ (hx.trans_lt ht'.2).le).2⟩
  -- the measure of the sizes that are not free
  have hI0 (j) : volume (I j) ≠ 0 :=
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.2 (half_lt_self (hε j)))).ne'
  have hI1 (j) : volume (I j) ≠ ∞ := by simp [I]
  let ν (j : J) : OuterMeasure X := (volume (I j))⁻¹ • OuterMeasure.map (P j.1).map
    (OuterMeasure.comap (C j).radius volume.toOuterMeasure)
  have hν (j) : IsDiffuse (ν j) := (isDiffuse_levels (P j.1).isPart_map.isPL.continuous
    (P j.1).isPart_map.finite_preimage (C j).continuous_radius).smul
      (ENNReal.inv_ne_top.2 (hI0 j))
  -- near `q` all points of the parts lie in the boxes
  have hV : ∀ᶠ x in 𝓝 q, ∀ i, ∀ y ∈ (P i).map ⁻¹' {x}, ∃ y₀ : (P i).map ⁻¹' {q},
      (C ⟨i, y₀⟩).radius y < ε ⟨i, y₀⟩ / 2 :=
    eventually_all.2 fun i => (P i).isPart_map.isPL.continuous.isClosedMap.eventually_nhds_fiber q
      fun y₀ hy₀ => ((C ⟨i, y₀, hy₀⟩).continuous_radius.tendsto' _ _
        (C ⟨i, y₀, hy₀⟩).radius_self |>.eventually (gt_mem_nhds (half_pos (hε _)))).mono
          fun y hy => ⟨⟨y₀, hy₀⟩, hy⟩
  refine ⟨(2 : ℝ≥0∞) • μ ⊔ ⨆ j, ν j, (hμ.smul (by simp)).sup (.iSup hν), _, hV,
    fun F _ _ r hr => ?_⟩
  have hfree : ∀ j a, ∃ᶠ t in residual ℝ, t ∈ I j ∧ ∀ b ∈ (r a).blobs,
      (∃ s : b.ball → (P j.1).space, IsPart s ∧ (P j.1).map ∘ s = b.map) →
        t ∉ (B j).levels b := fun j a => by
    have hcl : IsClosed ((C j).radius '' ((P j.1).map ⁻¹' (r a).space)) :=
      (((r a).isClosed_space.preimage (P j.1).isPart_map.isPL.continuous).isCompact.image
        (C j).continuous_radius).isClosed
    refine Frequently.mono (hcl.not_isMeagre_Ioo_sdiff (lt_of_not_ge fun h => ?_)) fun t ht =>
      ⟨ht.1, fun b hb _ ⟨s, hs, hsb, y, hy⟩ =>
        ht.2 ⟨s y, range_subset_space hb ⟨y, (congrFun hsb y).symm⟩, hy⟩⟩
    refine ((hr a).1.trans_le ?_).not_ge ((le_iSup ν j).trans le_sup_right (r a).space)
    exact (ENNReal.inv_mul_cancel (hI0 j) (hI1 j)).ge.trans (mul_le_mul_right h _)
  obtain ⟨e, he⟩ := exists_enlarge B (fun j => (P j.1).isPlace) hne r (fun a => (hr a).2) hfree
    Finset.univ
  refine ⟨e, fun a => ⟨(he a).1, ?_, (he a).2.1, fun x hx hxO hxr => ?_⟩⟩
  · have h1 : (e a).space ⊆ (r a).space ∪ N := iUnion₂_subset fun b hb => by
      obtain hb | ⟨j, -, t, ht, rfl⟩ := (he a).2.2.1 b hb
      · exact (range_subset_space hb).trans subset_union_left
      · obtain ⟨u, hu, -, huE⟩ := BoxChart.isBlob_blob (P j.1).isPart_map (hI j ht)
        rintro _ ⟨x, rfl⟩
        exact .inr (congrFun huE x ▸
          (hεN j _ ((hu.range_eq.subset (mem_range_self x)).trans ht.2.le)).1)
    have h2 : μ (r a).space < 1 / 2 := by
      rw [ENNReal.lt_div_iff_mul_lt (by simp) (by simp), mul_comm]
      exact ((le_sup_left : (2 : ℝ≥0∞) • μ ≤ _) _).trans_lt (hr a).1
    calc μ (e a).space ≤ μ (r a).space + μ N := (μ.mono h1).trans (measure_union_le _ _)
      _ < 1 / 2 + 1 / 2 := ENNReal.add_lt_add_of_lt_of_le (hμN.trans_lt (by simp)).ne h2 hμN
      _ = 1 := ENNReal.add_halves 1
  · obtain ⟨i, y, hy, rfl⟩ := hcover x hxO hxr
    obtain ⟨y₀, h0⟩ := hx i y rfl
    obtain ⟨t, ht, b, hb, s, hs, hsb⟩ := (he a).2.2.2 ⟨i, y₀⟩ (Finset.mem_univ _)
    obtain ⟨u, hu, -, huE⟩ := BoxChart.isBlob_blob (P i).isPart_map (hI ⟨i, y₀⟩ ht)
    obtain ⟨z, rfl⟩ := hu.range_eq.superset (h0.trans ht.1).le
    exact image_subset_interior hb
      ⟨s z, fun h => (C ⟨i, y₀⟩).notMem_rim hu (h0.trans ht.1) hy (hs.mem_rim h),
        (congrFun hsb z).trans (congrFun huE z).symm⟩

/-- **Small regions can be enlarged near each point.** -/
theorem exists_enlarges {μ : OuterMeasure X} (hμ : IsDiffuse μ) (v₀ : WithTop (Region S X)) :
    ∃ ν : OuterMeasure X, IsDiffuse ν ∧
      (smallRegions ν : Set (Region S X)) ⊆ smallRegions μ ∧
        Enlarges (interiorHom S X) X.rim v₀ ((↑) '' (smallRegions ν : Set (Region S X)))
          ((↑) '' (smallRegions μ : Set (Region S X))) := by
  choose ν hν V hV h using exists_enlarge_nhds hμ v₀
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun q => _root_.interior (V q))
    fun q => interior_mem_nhds.2 (hV q)
  refine ⟨μ ⊔ ⨆ q : t, ν q, hμ.sup (.iSup fun q => hν q), fun r hr =>
    ((le_sup_left : μ ≤ _) _).trans_lt hr, fun F _ _ r hr p => ?_⟩
  obtain ⟨q, hq, hp⟩ := mem_iUnion₂.1 (ht.superset (mem_univ p))
  choose r₀ hr₀ hr' using fun a => (hr a).1
  have hle : ν q ≤ μ ⊔ ⨆ q : t, ν q := (le_iSup (fun q : t => ν q) ⟨q, hq⟩).trans le_sup_right
  obtain ⟨e, he⟩ := h q F ⟨r₀, fun a a' haa => by
    rw [← WithTop.coe_le_coe, hr', hr']
    exact r.monotone haa⟩ fun a => ⟨(hle _).trans_lt (hr₀ a), hr' a ▸ (hr a).2⟩
  refine ⟨V q, mem_interior_iff_mem_nhds.1 hp, WithTop.coeOrderHom.toOrderHom.comp e,
    fun a => ⟨hr' a ▸ WithTop.coe_le_coe.2 (he a).1, ⟨_, (he a).2.1, rfl⟩, (he a).2.2.1,
      fun x hx => ?_⟩⟩
  by_cases hxr : x ∈ X.rim
  · exact .inr (.inr hxr)
  · by_cases hxO : x ∈ interiorHom S X v₀
    exacts [.inl ((he a).2.2.2 x hx hxO hxr), .inr (.inl hxO)]

end PLBlob.Region
