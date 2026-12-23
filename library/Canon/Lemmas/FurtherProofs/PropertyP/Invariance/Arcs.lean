/-
Oriented curves from arcs through their points.
-/
import Canon.Lemmas.Topology.OrientedCurveCount.Sum
import Mathlib.Topology.Order.IntermediateValue

/-!
# Oriented curves from arcs

A Hausdorff space in which every point lies on an arc whose small pieces are neighbourhoods of the
point is a curve, and the arcs are charts.  If the arcs run the same way where they meet, the curve
is oriented.

## Main definitions and results

* `Invariance.IsArc`: an arc at a point.
* `Invariance.IsArc.exists_transition`: the change of parameter between two arcs.
* `Invariance.isOrientedCurve_of_isArc`: the oriented curve.
-/

open Set Filter Topology

namespace FurtherProofs.PropertyP.Invariance

variable {Z : Type*} [TopologicalSpace Z]

/-- An arc at `z`: a continuous injective curve on `(-δ, δ)` through `z`, whose small pieces are
neighbourhoods of `z`. -/
structure IsArc (φ : ℝ → Z) (δ : ℝ) (z : Z) : Prop where
  pos : 0 < δ
  centre : φ 0 = z
  continuousOn : ContinuousOn φ (Ioo (-δ) δ)
  injOn : InjOn φ (Ioo (-δ) δ)
  image_mem_nhds : ∀ η > 0, φ '' Ioo (-η) η ∈ 𝓝 z

variable [T2Space Z] {φ ψ : ℝ → Z} {δ δ' : ℝ} {z : Z}

/-- **The change of parameter between two arcs.** -/
theorem IsArc.exists_transition (hφ : IsArc φ δ z) {s : ℝ} (hs : s ∈ Ioo (-δ) δ)
    (hψ : IsArc ψ δ' (φ s)) : ∃ (r : ℝ) (h : ℝ → ℝ), 0 < r ∧ Icc (s - r) (s + r) ⊆ Ioo (-δ) δ ∧
      ContinuousOn h (Icc (s - r) (s + r)) ∧ InjOn h (Icc (s - r) (s + r)) ∧ h s = 0 ∧
      ∀ u ∈ Icc (s - r) (s + r), h u ∈ Ioo (-δ') δ' ∧ ψ (h u) = φ u := by
  classical
  have hpos := hψ.pos
  set J := Icc (-(δ' / 2)) (δ' / 2)
  have hJ : J ⊆ Ioo (-δ') δ' := fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hemb : IsClosedEmbedding (J.domRestrict ψ) :=
    (continuousOn_iff_continuous_domRestrict.1 (hψ.continuousOn.mono hJ)).isClosedEmbedding
      (injOn_iff_injective.1 (hψ.injOn.mono hJ))
  have hnhds : φ ⁻¹' (ψ '' J) ∩ Ioo (-δ) δ ∈ 𝓝 s := by
    refine inter_mem (ContinuousAt.preimage_mem_nhds
      (hφ.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hs)) ?_) (isOpen_Ioo.mem_nhds hs)
    exact mem_of_superset (hψ.image_mem_nhds (δ' / 2) (by linarith))
      (image_mono Ioo_subset_Icc_self)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnhds
  rw [Real.closedBall_eq_Icc] at hball
  set I := Icc (s - r) (s + r)
  choose! h hhJ hh using fun u (hu : u ∈ I) => (hball hu).1
  have hcont : ContinuousOn h I := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun u : I => (⟨h u, hhJ u u.2⟩ : J) := by
      rw [hemb.isInducing.continuous_iff]
      have h2 : J.domRestrict ψ ∘ (fun u : I => (⟨h u, hhJ u u.2⟩ : J)) = I.domRestrict φ :=
        funext fun u => hh u u.2
      rw [h2]
      exact continuousOn_iff_continuous_domRestrict.1
        (hφ.continuousOn.mono fun u hu => (hball hu).2)
    exact continuous_subtype_val.comp h1
  have hsI : s ∈ I := ⟨by linarith, by linarith⟩
  refine ⟨r, h, hr, fun u hu => (hball hu).2, hcont, fun u hu u' hu' he => ?_, ?_,
    fun u hu => ⟨hJ (hhJ u hu), hh u hu⟩⟩
  · exact hφ.injOn (hball hu).2 (hball hu').2 (by rw [← hh u hu, ← hh u' hu', he])
  · exact hψ.injOn (hJ (hhJ s hsI)) ⟨by linarith, hpos⟩ (by rw [hh s hsI, hψ.centre])

/-- The pieces of an arc are neighbourhoods of their points, when there are arcs everywhere. -/
theorem IsArc.nhds_le_map (hφ : IsArc φ δ z) {s : ℝ} (hs : s ∈ Ioo (-δ) δ)
    (hψ : IsArc ψ δ' (φ s)) : 𝓝 (φ s) ≤ map φ (𝓝 s) := by
  obtain ⟨r, h, hr, -, hc, hi, hs0, hh⟩ := hφ.exists_transition hs hψ
  intro V hV
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_map.1 hV)
  rw [Real.closedBall_eq_Icc] at hball
  set t := min r ρ
  have ht : 0 < t := lt_min hr hρ
  have hsub : Icc (s - t) (s + t) ⊆ Icc (s - r) (s + r) :=
    Icc_subset_Icc (by linarith [min_le_left r ρ]) (by linarith [min_le_left r ρ])
  have hle : s - t ≤ s + t := by linarith
  have hl : s - t ∈ Icc (s - t) (s + t) := left_mem_Icc.2 hle
  have hr' : s + t ∈ Icc (s - t) (s + t) := right_mem_Icc.2 hle
  have hm : s ∈ Icc (s - t) (s + t) := ⟨by linarith, by linarith⟩
  obtain ⟨η, hη, hηsub⟩ : ∃ η > 0, Ioo (-η) η ⊆ h '' Icc (s - t) (s + t) := by
    rcases (hc.mono hsub).strictMonoOn_of_injOn_Icc' hle (hi.mono hsub) with hmono | hanti
    · have h1 := hmono hl hm (by linarith)
      have h2 := hmono hm hr' (by linarith)
      rw [hs0] at h1 h2
      refine ⟨min (-h (s - t)) (h (s + t)), lt_min (by linarith) h2, fun v hv => ?_⟩
      exact intermediate_value_Icc hle (hc.mono hsub)
        ⟨by linarith [hv.1, min_le_left (-h (s - t)) (h (s + t))],
          by linarith [hv.2, min_le_right (-h (s - t)) (h (s + t))]⟩
    · have h1 := hanti hl hm (by linarith)
      have h2 := hanti hm hr' (by linarith)
      rw [hs0] at h1 h2
      refine ⟨min (-h (s + t)) (h (s - t)), lt_min (by linarith) h1, fun v hv => ?_⟩
      exact intermediate_value_Icc' hle (hc.mono hsub)
        ⟨by linarith [hv.1, min_le_left (-h (s + t)) (h (s - t))],
          by linarith [hv.2, min_le_right (-h (s + t)) (h (s - t))]⟩
  refine mem_of_superset (hψ.image_mem_nhds η hη) ?_
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨u, hu, rfl⟩ := hηsub hv
  rw [(hh u (hsub hu)).2]
  exact hball ⟨by linarith [hu.1, min_le_right r ρ], by linarith [hu.2, min_le_right r ρ]⟩

/-- Two arcs which run the same way at a common point have the same one sided neighbourhoods
there. -/
theorem IsArc.map_eq (hφ : IsArc φ δ z) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) (hψ : IsArc ψ δ' (φ s))
    (hdir : ∃ᶠ u in 𝓝[>] s, ∃ v ∈ Ioo 0 δ', φ u = ψ v) :
    map φ (𝓝[<] s) = map ψ (𝓝[<] 0) ∧ map φ (𝓝[>] s) = map ψ (𝓝[>] 0) := by
  obtain ⟨r, h, hr, -, hc, hi, hs0, hh⟩ := hφ.exists_transition hs hψ
  have hle : s - r ≤ s + r := by linarith
  have hm : s ∈ Icc (s - r) (s + r) := ⟨by linarith, by linarith⟩
  have hI : Icc (s - r) (s + r) ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hmono : StrictMonoOn h (Icc (s - r) (s + r)) := by
    refine (hc.strictMonoOn_of_injOn_Icc' hle hi).resolve_right fun hanti => ?_
    obtain ⟨u, ⟨v, hv, hu⟩, huI, hus⟩ := (hdir.and_eventually
      (inter_mem (mem_nhdsWithin_of_mem_nhds hI) self_mem_nhdsWithin)).exists
    have h1 := hanti hm huI hus
    have h2 : h u = v := hψ.injOn (hh u huI).1 ⟨by linarith [hv.1, hψ.pos], hv.2⟩
      (by rw [(hh u huI).2, hu])
    rw [hs0, h2] at h1
    exact lt_asymm h1 hv.1
  have hcs : ContinuousAt h s := hc.continuousAt hI
  have key : ∀ l ≤ 𝓝 s, map φ l = map ψ (map h l) := fun l hl => by
    rw [map_map]
    exact map_congr (mem_of_superset (hl hI) fun u hu => (hh u hu).2.symm)
  rw [key _ nhdsWithin_le_nhds, key _ nhdsWithin_le_nhds]
  constructor
  · congr 1
    refine le_antisymm (tendsto_nhdsWithin_iff.2
      ⟨by simpa [hs0] using hcs.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩) fun V hV => ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds hI, self_mem_nhdsWithin] with u hu hus
      simpa [hs0] using hmono hu hm hus
    · obtain ⟨a, ha, hab⟩ := (mem_nhdsLT_iff_exists_Ico_subset).1
        (mem_map.1 hV)
      set a' := max a (s - r)
      have ha' : a' < s := max_lt ha (by linarith)
      have hsub : Icc a' s ⊆ Icc (s - r) (s + r) :=
        Icc_subset_Icc (le_max_right _ _) (by linarith)
      have h1 := hmono (hsub (left_mem_Icc.2 ha'.le)) hm ha'
      rw [hs0] at h1
      refine mem_of_superset (Ico_mem_nhdsLT h1) fun v hv => ?_
      obtain ⟨u, hu, rfl⟩ := intermediate_value_Ico ha'.le (hc.mono hsub) (hs0.symm ▸ hv)
      exact hab ⟨(le_max_left _ _).trans hu.1, hu.2⟩
  · congr 1
    refine le_antisymm (tendsto_nhdsWithin_iff.2
      ⟨by simpa [hs0] using hcs.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩) fun V hV => ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds hI, self_mem_nhdsWithin] with u hu hus
      simpa [hs0] using hmono hm hu hus
    · obtain ⟨a, ha, hab⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1
        (mem_map.1 hV)
      set a' := min a (s + r)
      have ha' : s < a' := lt_min ha (by linarith)
      have hsub : Icc s a' ⊆ Icc (s - r) (s + r) :=
        Icc_subset_Icc (by linarith) (min_le_right _ _)
      have h1 := hmono hm (hsub (right_mem_Icc.2 ha'.le)) ha'
      rw [hs0] at h1
      refine mem_of_superset (Ioc_mem_nhdsGT h1) fun v hv => ?_
      obtain ⟨u, hu, rfl⟩ := intermediate_value_Ioc ha'.le (hc.mono hsub) (hs0.symm ▸ hv)
      exact hab ⟨hu.1, hu.2.trans (min_le_left _ _)⟩

/-- **The oriented curve given by arcs.** -/
theorem isOrientedCurve_of_isArc {φ : Z → ℝ → Z} {δ : Z → ℝ} (hφ : ∀ z, IsArc (φ z) (δ z) z)
    (hdir : ∀ z, ∀ s ∈ Ioo (-δ z) (δ z), ∃ᶠ u in 𝓝[>] s, ∃ v ∈ Ioo 0 (δ (φ z s)),
      φ z u = φ (φ z s) v) :
    Topology.IsOrientedCurve (fun z => map (φ z) (𝓝[<] 0)) (fun z => map (φ z) (𝓝[>] 0)) := by
  intro z
  have hopen : IsOpenMap ((Ioo (-δ z) (δ z)).domRestrict (φ z)) := by
    refine isOpenMap_iff_nhds_le.2 fun s => ?_
    have h1 : map (φ z) (𝓝 (s : ℝ)) = map ((Ioo (-δ z) (δ z)).domRestrict (φ z)) (𝓝 s) := by
      rw [← map_nhds_subtype_coe_eq_nhds s.2 (isOpen_Ioo.mem_nhds s.2), map_map]
      rfl
    rw [← h1]
    exact (hφ z).nhds_le_map s.2 (hφ _)
  refine ⟨.ofContinuousOpenRestrict ((hφ z).injOn.toPartialEquiv (φ z) (Ioo (-δ z) (δ z)))
    (hφ z).continuousOn hopen isOpen_Ioo, ⟨0, ⟨by linarith [(hφ z).pos], (hφ z).pos⟩,
      (hφ z).centre⟩, fun s hs => (hφ z).map_eq hs (hφ _) (hdir z s hs)⟩

end FurtherProofs.PropertyP.Invariance
