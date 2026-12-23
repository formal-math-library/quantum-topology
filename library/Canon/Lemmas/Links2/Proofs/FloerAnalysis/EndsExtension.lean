import Canon.Lemmas.FloerAnalysis.GLUB.EndsCompactification
import Canon.TopologicalFour.Tower.EndCompactification

/-!
# The ends of a one-manifold

`FloerAnalysis.GLUB.EndsExtension` adds one point to a one-manifold for each half line of a given
family.  For a system of ends of a Hausdorff one-manifold this is the official end-point
compactification `TopologicalFour.EndCompactification`: each half line runs into exactly one end,
every end is reached, and the two topologies agree.

## Main results

* `Published2.Links.EndsExtension.finite_of_isEndSystem`: a system of ends is finite.
* `Published2.Links.EndsExtension.exists_homeomorph_endCompactification`: the two spaces agree.
-/

open Set Filter Topology TopologicalSpace
open FloerAnalysis.GLUB TopologicalFour

universe u v

namespace Published2.Links.EndsExtension

variable {M : Type u} [TopologicalSpace M] {ι : Type v} {e : ι → ℝ → M}

/-- A half line of a system of ends that has left a compact set stays in one component. -/
theorem tail_subset_connectedComponentIn (h : IsEndSystem e) {i : ι} {K : Set M} {t : ℝ}
    (ht : 0 < t) (hK : ∀ s, t ≤ s → e i s ∉ K) :
    e i '' Ici t ⊆ connectedComponentIn Kᶜ (e i t) :=
  (isPreconnected_Ici.image _ ((h.continuousOn i).mono fun _ hs => ht.trans_le hs)
    ).subset_connectedComponentIn (mem_image_of_mem _ self_mem_Ici) (by
      rintro _ ⟨s, hs, rfl⟩
      exact hK s hs)

/-- Two ends that have a point in common in every complementary component agree. -/
theorem spaceEnd_ext {x y : SpaceEnd M}
    (h : ∀ K, (x.component K ∩ y.component K).Nonempty) : x = y := by
  refine Subtype.ext (funext fun K => ?_)
  obtain ⟨p, (hp : p ∈ x.1 K), (hq : p ∈ y.1 K)⟩ := h K
  obtain ⟨a, -, ha⟩ := x.2.1 K
  obtain ⟨b, -, hb⟩ := y.2.1 K
  rw [ha] at hp ⊢
  rw [hb] at hq ⊢
  rw [connectedComponentIn_eq hp, connectedComponentIn_eq hq]

/-- The points of the space in a neighbourhood of ends. -/
theorem of_mem_endNhd {K : Compacts M} {C : Set M} {p : M} :
    EndCompactification.of p ∈ EndCompactification.endNhd K C ↔ p ∈ C := by
  refine ⟨?_, fun hp => .inl (mem_image_of_mem _ hp)⟩
  rintro (⟨q, hq, h⟩ | ⟨x, -, h⟩)
  · exact Sum.inl_injective h ▸ hq
  · exact absurd h Sum.inr_ne_inl

/-- The ends in a neighbourhood of ends. -/
theorem ofEnd_mem_endNhd {K : Compacts M} {C : Set M} {x : SpaceEnd M} :
    EndCompactification.ofEnd x ∈ EndCompactification.endNhd K C ↔ x.component K = C := by
  refine ⟨?_, fun hx => .inr (mem_image_of_mem _ hx)⟩
  rintro (⟨q, -, h⟩ | ⟨y, hy, h⟩)
  · exact absurd h Sum.inl_ne_inr
  · exact Sum.inr_injective h ▸ hy

/-- Every half line of a system of ends runs into an end of the space. -/
theorem exists_spaceEnd (h : IsEndSystem e) (i : ι) :
    ∃ x : SpaceEnd M, ∀ K : Compacts M, ∀ᶠ t in atTop, e i t ∈ x.component K := by
  have hex : ∀ K : Compacts M, ∃ t : ℝ, 0 < t ∧ ∀ s, t ≤ s → e i s ∉ (K : Set M) := fun K => by
    obtain ⟨t, ht⟩ := eventually_atTop.1
      ((h.tendsto i).eventually K.isCompact.compl_mem_cocompact)
    exact ⟨max t 1, by positivity, fun s hs => ht s ((le_max_left _ _).trans hs)⟩
  choose t ht htK using hex
  have hmem : ∀ K s, t K ≤ s → e i s ∈ connectedComponentIn (K : Set M)ᶜ (e i (t K)) :=
    fun K s hs => tail_subset_connectedComponentIn h (ht K) (htK K) (mem_image_of_mem _ hs)
  refine ⟨⟨fun K => connectedComponentIn (K : Set M)ᶜ (e i (t K)),
    fun K => ⟨_, htK K _ le_rfl, rfl⟩, fun K L hKL => ?_⟩,
    fun K => eventually_atTop.2 ⟨t K, hmem K⟩⟩
  show connectedComponentIn _ _ ⊆ connectedComponentIn _ _
  rw [connectedComponentIn_eq (hmem K _ (le_max_left (t K) (t L)))]
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (hmem L _ (le_max_right _ _))
    ((connectedComponentIn_subset _ _).trans (compl_subset_compl.2 hKL))

section OneManifold

variable (h : IsEndSystem e) (hM : ∀ p : M, ∃ Φ : OpenPartialHomeomorph M ℝ, p ∈ Φ.source)
include h hM

/-- A system of ends of a Hausdorff one-manifold is finite: of the half lines that start in a small
arc, at most two leave it. -/
theorem finite_of_isEndSystem [T2Space M] : Finite ι := by
  obtain ⟨T, hT, hK⟩ := h.isCompact
  have hloc : ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ {i | e i T ∈ U}.Finite := fun p => by
    obtain ⟨Φ, hΦ⟩ := hM p
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (Φ.open_target.mem_nhds (Φ.map_source hΦ))
    rw [Real.closedBall_eq_Icc] at hball
    set a := Φ p
    have hsub : Ioo (a - ε) (a + ε) ⊆ Φ.target := Ioo_subset_Icc_self.trans hball
    have hJ : IsCompact (Φ.symm '' Icc (a - ε) (a + ε)) :=
      isCompact_Icc.image_of_continuousOn (Φ.continuousOn_symm.mono hball)
    have hU : IsOpen (Φ.symm '' Ioo (a - ε) (a + ε)) :=
      Φ.isOpen_image_symm_of_subset_target isOpen_Ioo hsub
    have hone : ∀ q : M, {i | ∃ s, T ≤ s ∧ e i s = q}.Subsingleton := by
      rintro q i ⟨s, hs, hi⟩ j ⟨t, ht, hj⟩
      exact (h.inj i j s t (hT.trans_le hs) (hT.trans_le ht) (hi.trans hj.symm)).1
    refine ⟨_, hU, ⟨a, ⟨by linarith, by linarith⟩, Φ.left_inv hΦ⟩,
      ((hone (Φ.symm (a - ε))).finite.union (hone (Φ.symm (a + ε))).finite).subset fun i hi => ?_⟩
    by_contra hne
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and] at hne
    -- the half line would stay in the compact arc
    have hstay : e i '' Ici T ⊆ Φ.symm '' Ioo (a - ε) (a + ε) := by
      refine (isPreconnected_Ici.image _ ((h.continuousOn i).mono fun _ hs =>
        hT.trans_le hs)).subset_left_of_subset_union hU hJ.isClosed.isOpen_compl
        (disjoint_compl_right.mono_left (image_mono Ioo_subset_Icc_self)) ?_
        ⟨_, mem_image_of_mem _ self_mem_Ici, hi⟩
      rintro _ ⟨s, hs, rfl⟩
      refine or_iff_not_imp_right.2 fun hc => ?_
      obtain ⟨r, hr, hrs⟩ := not_not.1 hc
      refine ⟨r, ⟨lt_of_le_of_ne hr.1 fun hr' => (hne.1 s hs) ?_,
        lt_of_le_of_ne hr.2 fun hr' => (hne.2 s hs) ?_⟩, hrs⟩
      · rw [hr', hrs]
      · rw [← hr', hrs]
    obtain ⟨s, hs, hsT⟩ := (((h.tendsto i).eventually hJ.compl_mem_cocompact).and
      (eventually_ge_atTop T)).exists
    exact hs (image_mono Ioo_subset_Icc_self (hstay (mem_image_of_mem _ hsT)))
  choose U hU hpU hfin using hloc
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU fun p _ => mem_iUnion.2 ⟨p, hpU p⟩
  refine finite_univ_iff.1 ((s.finite_toSet.biUnion fun p _ => hfin p).subset fun i _ => ?_)
  have hi : e i T ∈ (⋃ j, e j '' Ioi T)ᶜ := fun hi => by
    obtain ⟨j, t, ht, hj⟩ := mem_iUnion.1 hi
    exact (mem_Ioi.1 ht).ne' (h.inj j i t T (hT.trans ht) hT hj).2
  obtain ⟨p, hp, hip⟩ := mem_iUnion₂.1 (hs hi)
  exact mem_iUnion₂.2 ⟨p, hp, hip⟩

/-- Beyond a truncation the half lines are the components of the complement of a compact set. -/
theorem exists_compacts [T2Space M] : ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T, T₀ ≤ T → ∃ K : Compacts M,
    (K : Set M) = (⋃ i, e i '' Ioi T)ᶜ ∧
      ∀ i t, T < t → connectedComponentIn (K : Set M)ᶜ (e i t) = e i '' Ioi T := by
  have := finite_of_isEndSystem h hM
  obtain ⟨T₀, hT₀, hK⟩ := h.isCompact
  refine ⟨T₀, hT₀, fun T hT => ?_⟩
  have hT0 : 0 < T := hT₀.trans_le hT
  have hopen : ∀ i, IsOpen (e i '' Ioi T) := fun i =>
    h.isOpen_image hM i isOpen_Ioi (Ioi_subset_Ioi hT0.le)
  have hc : IsCompact (⋃ i, e i '' Ioi T)ᶜ := by
    refine (hK.union (isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn
      ((h.continuousOn i).mono fun t (ht : t ∈ Icc T₀ T) => hT₀.trans_le ht.1))).of_isClosed_subset
      (isOpen_iUnion hopen).isClosed_compl fun p hp => ?_
    by_contra hne
    rw [mem_union, not_or, notMem_compl_iff] at hne
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hne.1
    exact hne.2 (mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨(mem_Ioi.1 ht).le,
      not_lt.1 fun htT => hp (mem_iUnion.2 ⟨i, mem_image_of_mem _ htT⟩)⟩⟩)
  refine ⟨⟨_, hc⟩, rfl, fun i t ht => ?_⟩
  have hmem : e i t ∈ e i '' Ioi T := mem_image_of_mem _ ht
  show connectedComponentIn (⋃ i, e i '' Ioi T)ᶜᶜ (e i t) = _
  rw [compl_compl]
  refine Subset.antisymm ?_ ((isPreconnected_Ioi.image _ ((h.continuousOn i).mono fun _ hs =>
    hT0.trans hs)).subset_connectedComponentIn hmem (subset_iUnion (fun i => e i '' Ioi T) i))
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (hopen i)
    (isOpen_biUnion (s := {j | j ≠ i}) fun j _ => hopen j) ?_
    (fun p hp => ?_) ⟨_, mem_connectedComponentIn (mem_iUnion.2 ⟨i, hmem⟩), hmem⟩
  · refine disjoint_iUnion₂_right.2 fun j hj => disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨r, hr, hrs⟩
    exact hj (h.inj j i r s (hT0.trans hr) (hT0.trans hs) hrs).1
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hp)
    rcases eq_or_ne j i with rfl | hne
    · exact .inl hj
    · exact .inr (mem_iUnion₂.2 ⟨j, hne, hj⟩)

/-- Every end of a one-manifold is reached by a half line of a system of ends. -/
theorem exists_eventually_mem_component [T2Space M] (x : SpaceEnd M) :
    ∃ i, ∀ K : Compacts M, ∀ᶠ t in atTop, e i t ∈ x.component K := by
  have := finite_of_isEndSystem h hM
  obtain ⟨T₀, hT₀, hK⟩ := exists_compacts h hM
  have hx : ∀ T (K : Compacts M), (K : Set M) = (⋃ i, e i '' Ioi T)ᶜ →
      (∀ i t, T < t → connectedComponentIn (K : Set M)ᶜ (e i t) = e i '' Ioi T) →
      ∃ i, x.component K = e i '' Ioi T := fun T K hKT hc => by
    obtain ⟨p, hp, hpx⟩ := x.2.1 K
    rw [hKT, notMem_compl_iff] at hp
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    exact ⟨i, hpx.trans (hc i t ht)⟩
  obtain ⟨K₀, hK₀, hc₀⟩ := hK T₀ le_rfl
  obtain ⟨i, hi⟩ := hx T₀ K₀ hK₀ hc₀
  refine ⟨i, fun K => ?_⟩
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((eventually_all.2 fun j =>
    (h.tendsto j).eventually K.isCompact.compl_mem_cocompact).and (eventually_ge_atTop T₀))
  obtain ⟨K₁, hK₁, hc₁⟩ := hK T (hT T le_rfl).2
  obtain ⟨j, hj⟩ := hx T K₁ hK₁ hc₁
  have h₀ : x.component K₁ ⊆ x.component K₀ := x.2.2 <| SetLike.coe_subset_coe.1 <| by
    rw [hK₀, hK₁, compl_subset_compl]
    exact iUnion_mono fun i => image_mono (Ioi_subset_Ioi (hT T le_rfl).2)
  have h₁ : x.component K₁ ⊆ x.component K := x.2.2 <| SetLike.coe_subset_coe.1 <| by
    rw [hK₁, subset_compl_comm]
    exact iUnion_subset fun i => by
      rintro _ ⟨t, ht, rfl⟩
      exact (hT t (mem_Ioi.1 ht).le).1 i
  have hT0 := hT₀.trans_le (hT T le_rfl).2
  rw [hj] at h₀ h₁
  obtain ⟨s, hs, hsT⟩ := hi ▸ h₀ (mem_image_of_mem _ (lt_add_one T))
  obtain rfl := (h.inj i j s (T + 1) (hT₀.trans hs) (by linarith) hsT).1
  filter_upwards [eventually_gt_atTop T] with t ht using h₁ (mem_image_of_mem _ ht)

/-- **The one-manifold with its ends added is the end-point compactification**: for a system of ends
`e` of a Hausdorff one-manifold `M` the two spaces are homeomorphic by a map that is the identity on
`M` and takes the point added to a half line to the end into which the half line runs. -/
theorem exists_homeomorph_endCompactification [T2Space M] :
    ∃ f : EndsExtension e ≃ₜ EndCompactification M,
      (∀ p, f (EndsExtension.point p) = EndCompactification.of p) ∧
      ∀ i, ∃ x : SpaceEnd M, f (EndsExtension.tip i) = EndCompactification.ofEnd x ∧
        ∀ K : Compacts M, ∀ᶠ t in atTop, e i t ∈ x.component K := by
  obtain ⟨T₀, hT₀, hK⟩ := exists_compacts h hM
  choose x hx using exists_spaceEnd h
  -- the component chosen by the end of a half line beyond a truncation
  have hcomp : ∀ i T (K : Compacts M),
      (∀ i t, T < t → connectedComponentIn (K : Set M)ᶜ (e i t) = e i '' Ioi T) →
      (x i).component K = e i '' Ioi T := fun i T K hc => by
    obtain ⟨t, ht, hTt⟩ := ((hx i K).and (eventually_gt_atTop T)).exists
    obtain ⟨a, -, ha⟩ := (x i).2.1 K
    have ht' : e i t ∈ (x i).1 K := ht
    rw [ha] at ht'
    exact ha.trans ((connectedComponentIn_eq ht').trans (hc i t hTt))
  have hxb : Function.Bijective x := by
    refine ⟨fun i j hij => ?_, fun y => ?_⟩
    · obtain ⟨K₀, -, hc₀⟩ := hK T₀ le_rfl
      have hi := hcomp i T₀ K₀ hc₀
      rw [hij, hcomp j T₀ K₀ hc₀] at hi
      obtain ⟨s, hs, hsT⟩ := hi ▸ mem_image_of_mem (e j) (mem_Ioi.2 (lt_add_one T₀))
      exact (h.inj i j s (T₀ + 1) (hT₀.trans hs) (by linarith) hsT).1
    · obtain ⟨i, hi⟩ := exists_eventually_mem_component h hM y
      exact ⟨i, spaceEnd_ext fun K => ((hx i K).and (hi K)).exists.imp' _ fun t ht => ht⟩
  let : ChartedSpace ℝ M :=
    { atlas := univ
      chartAt := fun p => (hM p).choose
      mem_chart_source := fun p => (hM p).choose_spec
      chart_mem_atlas := fun _ => mem_univ _ }
  have := ChartedSpace.locallyConnectedSpace ℝ M
  let F : EndsExtension e ≃ EndCompactification M :=
    (Equiv.refl M).sumCongr (Equiv.ofBijective x hxb)
  have hF : Continuous F := by
    refine continuous_generateFrom_iff.2 ?_
    rintro _ (⟨U, hU, rfl⟩ | ⟨K, y, rfl⟩)
    · refine EndsExtension.isOpen_iff.2 ⟨?_, ?_⟩
      · exact (preimage_image_eq U (Sum.inl_injective (β := SpaceEnd M))).symm ▸ hU
      · rintro i ⟨p, -, hp⟩
        exact absurd hp Sum.inl_ne_inr
    · obtain ⟨a, -, ha⟩ := y.2.1 K
      refine EndsExtension.isOpen_iff.2 ⟨?_, fun i hi => ?_⟩
      · rw [show EndsExtension.point ⁻¹' (F ⁻¹' EndCompactification.endNhd K (y.component K)) =
          y.1 K from ext fun p => of_mem_endNhd, ha]
        exact K.isCompact.isClosed.isOpen_compl.connectedComponentIn
      · filter_upwards [hx i K] with t ht
        exact of_mem_endNhd.2 (ofEnd_mem_endNhd.1 hi ▸ ht)
  have hF' : IsOpenMap F := fun s hs => by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    rcases EndsExtension.point_or_tip z with ⟨p, rfl⟩ | ⟨i, rfl⟩
    · have ho : IsOpen (EndCompactification.of '' (EndsExtension.point ⁻¹' s)) :=
        isOpen_generateFrom_of_mem (.inl ⟨_, hs.1, rfl⟩)
      refine mem_of_superset (ho.mem_nhds (mem_image_of_mem _ hz)) ?_
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨_, hq, rfl⟩
    · obtain ⟨T, hT⟩ := eventually_atTop.1 ((hs.2 i hz).and (eventually_ge_atTop T₀))
      obtain ⟨K, -, hc⟩ := hK T (hT T le_rfl).2
      have ho : IsOpen (EndCompactification.endNhd K ((x i).component K)) :=
        isOpen_generateFrom_of_mem (.inr ⟨K, x i, rfl⟩)
      refine mem_of_superset (ho.mem_nhds (ofEnd_mem_endNhd.2 rfl)) ?_
      rintro _ (⟨q, hq, rfl⟩ | ⟨y, hy, rfl⟩)
      · rw [hcomp i T K hc] at hq
        obtain ⟨t, ht, rfl⟩ := hq
        exact ⟨_, (hT t (mem_Ioi.1 ht).le).1, rfl⟩
      · obtain ⟨j, rfl⟩ := hxb.2 y
        have hj : (x j).component K = (x i).component K := hy
        rw [hcomp j T K hc, hcomp i T K hc] at hj
        obtain ⟨r, hr, hrT⟩ := hj ▸ mem_image_of_mem (e j) (mem_Ioi.2 (lt_add_one T))
        have hT0 := hT₀.trans_le (hT T le_rfl).2
        obtain rfl := (h.inj i j r (T + 1) (hT0.trans hr) (by linarith) hrT).1
        exact ⟨_, hz, rfl⟩
  exact ⟨F.toHomeomorphOfContinuousOpen hF hF', fun p => rfl, fun i => ⟨x i, rfl, hx i⟩⟩

end OneManifold

end Published2.Links.EndsExtension
