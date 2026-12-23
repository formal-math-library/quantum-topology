/-
Sections of principal bundles over surfaces with boundary that extend a section over the boundary.
-/
import Canon.ChernSimons.Classical.BorderedField
import Canon.Lemmas.ChernSimons.SurfaceModel
import Canon.Lemmas.Gauge.SimplyConnectedSection
import Canon.Lemmas.Manifold.EmbeddedCollar

/-!
# Extension of sections over the boundary of a surface

A smooth section of a principal bundle over the boundary of a compact manifold extends to a
neighbourhood of the boundary: near a boundary point it is carried along a collar in a local
trivialisation, and two such extensions differ by a function with values near the identity of the
group, which can be cut off. If the group is simply connected and the manifold is a surface, the
section then extends over one chart after the other, as over a closed surface.

## Main results

* `FurtherTheory.exists_section_boundary`: the extension to a neighbourhood of the boundary.
* `FurtherTheory.exists_section_eq_of_surface`: the extension over a surface.
* `FurtherTheory.BorderedField.exists_section_eq_boundarySection`: the section of a bordered field.
-/

open Bundle MulOpposite Set Function Topology
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherTheory

section Interpolation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- Near the identity of a Lie group points are joined to the identity by smooth segments. -/
theorem exists_segment_to_one : ∃ (W : Set G) (κ : ℝ × G → G), IsOpen W ∧ 1 ∈ W ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ κ (Icc 0 1 ×ˢ W) ∧ (∀ g ∈ W, κ (0, g) = 1) ∧
    (∀ g ∈ W, κ (1, g) = g) ∧ ∀ t, κ (t, 1) = 1 := by
  set φ := extChartAt I (1 : G) with hφ
  obtain ⟨η, hη, hball⟩ :=
    Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) (1 : G))
  have hsym : φ.symm (φ 1) = 1 := φ.left_inv (mem_extChartAt_source (1 : G))
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ 1) η, fun q => φ.symm (φ 1 + q.1 • (φ q.2 - φ 1)),
    (continuousOn_extChartAt (1 : G)).isOpen_inter_preimage (isOpen_extChartAt_source (1 : G))
      Metric.isOpen_ball, ⟨mem_extChartAt_source (1 : G), Metric.mem_ball_self hη⟩, ?_,
    fun g _ => by simpa using hsym, fun g hg => by simpa using φ.left_inv hg.1,
    fun t => by simpa using hsym⟩
  refine (contMDiffOn_extChartAt_symm (1 : G)).comp ?_ fun q hq => hball
    (Convex.add_smul_sub_mem ((convex_ball _ _).inter I.convex_range)
      ⟨Metric.mem_ball_self hη, extChartAt_target_subset_range _ (mem_extChartAt_target (1 : G))⟩
      ⟨hq.2.2, extChartAt_target_subset_range _ (φ.map_source hq.2.1)⟩ hq.1)
  have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ (fun q : ℝ × G => φ q.2)
      (Icc 0 1 ×ˢ (φ.source ∩ φ ⁻¹' Metric.ball (φ 1) η)) :=
    (contMDiffOn_extChartAt (x := (1 : G))).comp contMDiffOn_snd fun q hq => by
      rw [← extChartAt_source I]
      exact hq.2.1
  exact contMDiffOn_const.add (contMDiffOn_fst.smul (h1.sub contMDiffOn_const))

end Interpolation

section Boundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [CompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E]

/-- Two local sections that agree on a set `B` make up one near the part of `B` in their domains. -/
theorem exists_section_union_of_eqOn {e : Trivialization G P.proj}
    (he : ContMDiffOn I' (IM.prod I) ∞ e e.source)
    (he' : ContMDiffOn (IM.prod I) I' ∞ e.toOpenPartialHomeomorph.symm e.target)
    {N V B K : Set M} {s t : M → P.E} (hN : IsOpen N) (hV : IsOpen V) (hVe : V ⊆ e.baseSet)
    (hs : ContMDiffOn IM I' ∞ s N) (hsp : ∀ b ∈ N, P.proj (s b) = b)
    (ht : ContMDiffOn IM I' ∞ t V) (htp : ∀ b ∈ V, P.proj (t b) = b)
    (hst : ∀ b ∈ B, b ∈ N → b ∈ V → s b = t b) (hK : IsClosed K) (hKN : K ⊆ N) :
    ∃ (N' : Set M) (s' : M → P.E), IsOpen N' ∧ K ∪ B ∩ V ⊆ N' ∧ ContMDiffOn IM I' ∞ s' N' ∧
      (∀ b ∈ N', P.proj (s' b) = b) ∧
      ∀ b ∈ B, b ∈ N' → b ∈ N ∧ s' b = s b ∨ b ∈ V ∧ s' b = t b := by
  classical
  obtain ⟨W, κ, hW, h1W, hκ, hκ0, hκ1, hκt⟩ := exists_segment_to_one I G
  obtain ⟨ρ, hρ0, hρ1, hρI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) IM hK
    hN.isClosed_compl (disjoint_compl_right_iff_subset.2 hKN : Disjoint K Nᶜ)
  obtain ⟨O₀, hO₀, hKO₀, hρO₀⟩ := eventually_nhdsSet_iff_exists.1 hρ0
  obtain ⟨O₁, hO₁, hNO₁, hρO₁⟩ := eventually_nhdsSet_iff_exists.1 hρ1
  have hsrc : ∀ b ∈ N ∩ V, s b ∈ e.source := fun b hb =>
    e.mem_source.2 (by rw [hsp b hb.1]; exact hVe hb.2)
  have htsrc : ∀ b ∈ V, t b ∈ e.source := fun b hb =>
    e.mem_source.2 (by rw [htp b hb]; exact hVe hb)
  have ha : ContMDiffOn IM I ∞ (fun b => (e (s b)).2) (N ∩ V) :=
    contMDiff_snd.comp_contMDiffOn (he.comp (hs.mono inter_subset_left) hsrc)
  have hb : ContMDiffOn IM I ∞ (fun b => (e (t b)).2) (N ∩ V) :=
    contMDiff_snd.comp_contMDiffOn (he.comp (ht.mono inter_subset_right) fun b hb => htsrc b hb.2)
  set h : M → G := fun b => (e (s b)).2⁻¹ * (e (t b)).2 with hh
  have hhs : ContMDiffOn IM I ∞ h (N ∩ V) := ha.inv.mul hb
  set D := (N ∩ V) ∩ h ⁻¹' W with hD
  have hDo : IsOpen D := hhs.continuousOn.isOpen_inter_preimage (hN.inter hV) hW
  set c : M → P.E := fun b => e.toOpenPartialHomeomorph.symm (b, (e (s b)).2 * κ (ρ b, h b)) with hc
  have hcD : ContMDiffOn IM I' ∞ c D := by
    refine he'.comp (contMDiffOn_id.prodMk ((ha.mono inter_subset_left).mul (hκ.comp
      (ρ.contMDiff.contMDiffOn.prodMk (hhs.mono inter_subset_left)) fun b hb => ⟨hρI b, hb.2⟩)))
      fun b hb => e.mem_target.2 (hVe hb.1.2)
  have hback : ∀ b, ∀ q ∈ e.source, P.proj q = b →
      e.toOpenPartialHomeomorph.symm (b, (e q).2) = q := by
    rintro b q hq rfl
    rw [← e.coe_fst hq]
    exact e.toOpenPartialHomeomorph.left_inv hq
  set s' : M → P.E := fun b => if b ∈ O₀ then s b else if b ∈ O₁ ∩ V then t b else c b with hs'
  have h0 : ∀ b ∈ O₀ ∩ N, s' b = s b := fun b hb => if_pos hb.1
  have h1 : ∀ b ∈ O₁ ∩ V, s' b = t b := fun b hb => by
    have hb0 : b ∉ O₀ := fun h' => zero_ne_one ((hρO₀ b h').symm.trans (hρO₁ b hb.1))
    simp only [hs', if_neg hb0, if_pos hb]
  have hD' : ∀ b ∈ D, s' b = c b := fun b hb => by
    by_cases hb0 : b ∈ O₀
    · rw [h0 b ⟨hb0, hb.1.1⟩]
      simp only [hc, hρO₀ b hb0, hκ0 _ hb.2, mul_one]
      exact (hback b _ (hsrc b hb.1) (hsp b hb.1.1)).symm
    · by_cases hb1 : b ∈ O₁ ∩ V
      · rw [h1 b hb1]
        have hk : κ (ρ b, h b) = h b := by rw [hρO₁ b hb1.1, hκ1 _ hb.2]
        simp only [hc, hk]
        simp only [hh, mul_inv_cancel_left]
        exact (hback b _ (htsrc b hb1.2) (htp b hb1.2)).symm
      · simp only [hs', if_neg hb0, if_neg hb1]
  have hBD : ∀ b ∈ B, b ∈ N → b ∈ V → h b = 1 := fun b hb hbN hbV => by
    simp only [hh, hst b hb hbN hbV, inv_mul_cancel]
  refine ⟨O₀ ∩ N ∪ (O₁ ∩ V ∪ D), s', (hO₀.inter hN).union ((hO₁.inter hV).union hDo),
    ?_, ?_, ?_, ?_⟩
  · rintro b (hb | hb)
    · exact .inl ⟨hKO₀ hb, hKN hb⟩
    · by_cases hbN : b ∈ N
      · exact .inr (.inr ⟨⟨hbN, hb.2⟩, by rw [mem_preimage, hBD b hb.1 hbN hb.2]; exact h1W⟩)
      · exact .inr (.inl ⟨hNO₁ hbN, hb.2⟩)
  · rintro b (hb | hb | hb)
    · exact (((hs.mono inter_subset_right).congr h0).contMDiffAt
        ((hO₀.inter hN).mem_nhds hb)).contMDiffWithinAt
    · exact (((ht.mono inter_subset_right).congr h1).contMDiffAt
        ((hO₁.inter hV).mem_nhds hb)).contMDiffWithinAt
    · exact ((hcD.congr hD').contMDiffAt (hDo.mem_nhds hb)).contMDiffWithinAt
  · rintro b (hb | hb | hb)
    · rw [h0 b hb, hsp b hb.2]
    · rw [h1 b hb, htp b hb.2]
    · rw [hD' b hb]
      exact e.proj_symm_apply' (hVe hb.1.2)
  · rintro b hbB (hb | hb | hb)
    · exact .inl ⟨hb.2, h0 b hb⟩
    · exact .inr ⟨hb.2, h1 b hb⟩
    · refine .inl ⟨hb.1.1, ?_⟩
      rw [hD' b hb]
      simp only [hc, hBD b hbB hb.1.1 hb.1.2, hκt, mul_one]
      exact hback b _ (hsrc b hb.1) (hsp b hb.1.1)

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] {ES : Type*} [NormedAddCommGroup ES]
  [NormedSpace ℝ ES] {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS}
  [ChartedSpace HS S] [IsManifold I' ∞ P.E]

/-- A smooth section over a compact subset that is parametrised by a manifold `S`, and onto which a
neighbourhood can be retracted smoothly, extends to a neighbourhood. -/
theorem exists_section_boundary (hP : P.IsSmooth IM I I') {j : S → M} (hj : ContMDiff IS IM ∞ j)
    {σ : S → P.E} (hσ : ContMDiff IS I' ∞ σ) (hσj : ∀ x, P.proj (σ x) = j x) {U : Set M}
    (hU : IsOpen U) (hjU : ∀ x, j x ∈ U) {r : M → S} (hr : ContMDiffOn IM IS ∞ r U)
    (hrj : ∀ x, r (j x) = x) :
    ∃ (N : Set M) (s : M → P.E), IsOpen N ∧ range j ⊆ N ∧ ContMDiffOn IM I' ∞ s N ∧
      (∀ b ∈ N, P.proj (s b) = b) ∧ ∀ x, s (j x) = σ x := by
  classical
  -- the local extensions
  have hlocal : ∀ x : S, ∃ (e : Trivialization G P.proj) (V C : Set M) (t : M → P.E),
      ContMDiffOn I' (IM.prod I) ∞ e e.source ∧
      ContMDiffOn (IM.prod I) I' ∞ e.toOpenPartialHomeomorph.symm e.target ∧
      IsOpen V ∧ V ⊆ e.baseSet ∧ IsCompact C ∧ j x ∈ interior C ∧ C ⊆ V ∧
      ContMDiffOn IM I' ∞ t V ∧ (∀ b ∈ V, P.proj (t b) = b) ∧ ∀ y, j y ∈ V → t (j y) = σ y := by
    intro x
    obtain ⟨e, hx, -, he, he'⟩ := hP.exists_trivialization (j x)
    have hV : IsOpen (U ∩ r ⁻¹' (j ⁻¹' e.baseSet)) :=
      hr.continuousOn.isOpen_inter_preimage hU (e.open_baseSet.preimage hj.continuous)
    set V := U ∩ r ⁻¹' (j ⁻¹' e.baseSet) ∩ e.baseSet with hVdef
    have hVo : IsOpen V := hV.inter e.open_baseSet
    obtain ⟨C, hC, hxC, hCV⟩ := exists_compact_subset hVo
      (⟨⟨hjU x, by simpa [hrj] using hx⟩, hx⟩ : j x ∈ V)
    have hsrc : ∀ b ∈ V, σ (r b) ∈ e.source := fun b hb =>
      e.mem_source.2 (by rw [hσj]; exact hb.1.2)
    refine ⟨e, V, C, fun b => e.toOpenPartialHomeomorph.symm (b, (e (σ (r b))).2), he, he', hVo,
      inter_subset_right, hC, hxC, hCV, he'.comp (contMDiffOn_id.prodMk
        (contMDiff_snd.comp_contMDiffOn (he.comp (hσ.comp_contMDiffOn
          (hr.mono (inter_subset_left.trans inter_subset_left))) hsrc)))
        fun b hb => e.mem_target.2 hb.2, fun b hb => e.proj_symm_apply' hb.2, fun y hy => ?_⟩
    have hy' : σ y ∈ e.source := e.mem_source.2 (by rw [hσj]; exact hy.2)
    simp only [hrj]
    conv_lhs => arg 2; arg 1; rw [← hσj y, ← e.coe_fst hy']
    exact e.toOpenPartialHomeomorph.left_inv hy'
  choose e V C t he he' hV hVe hC hjC hCV ht htp htj using hlocal
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x => j ⁻¹' interior (C x))
    (fun _ => isOpen_interior.preimage hj.continuous) fun x _ => mem_iUnion.2 ⟨x, hjC x⟩
  suffices key : ∀ F : Finset S, ∃ (N : Set M) (s : M → P.E), IsOpen N ∧
      (⋃ x ∈ F, C x) ∩ range j ⊆ N ∧ ContMDiffOn IM I' ∞ s N ∧ (∀ b ∈ N, P.proj (s b) = b) ∧
      ∀ x, j x ∈ N → s (j x) = σ x by
    obtain ⟨N, s, hN, hFN, hs, hsp, hsj⟩ := key F
    have hall : ∀ x, j x ∈ N := fun x => hFN ⟨by
      obtain ⟨y, hy, hb⟩ := mem_iUnion₂.1 (hF (mem_univ x))
      exact mem_iUnion₂.2 ⟨y, hy, interior_subset hb⟩, mem_range_self x⟩
    exact ⟨N, s, hN, range_subset_iff.2 hall, hs, hsp, fun x => hsj x (hall x)⟩
  intro F
  induction F using Finset.induction with
  | empty =>
    exact ⟨∅, surjInv P.surjective_proj, isOpen_empty, by simp, fun b hb => hb.elim,
      fun b hb => hb.elim, fun x hx => hx.elim⟩
  | insert a F _ ih =>
    obtain ⟨N, s, hN, hFN, hs, hsp, hsj⟩ := ih
    obtain ⟨N', s', hN', hsub, hs', hsp', hB⟩ := exists_section_union_of_eqOn (he a) (he' a) hN
      (hV a) (hVe a) hs hsp (ht a) (htp a) (B := range j)
      (by rintro _ ⟨x, rfl⟩ hx hx'; rw [hsj x hx, htj a x hx'])
      ((F.isCompact_biUnion fun x _ => hC x).inter_right
        (isCompact_range hj.continuous).isClosed).isClosed hFN
    refine ⟨N', s', hN', ?_, hs', hsp', fun x hx => ?_⟩
    · have hCB : C a ∩ range j ⊆ range j ∩ V a := fun b hb => ⟨hb.2, hCV a hb.1⟩
      rw [Finset.set_biUnion_insert, union_inter_distrib_right, union_comm]
      exact (union_subset_union_right _ hCB).trans hsub
    · rcases hB (j x) (mem_range_self x) hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2, hsj x h1]
      · rw [h2, htj a x h1]

end Boundary

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [IsTopologicalGroup G] [SimplyConnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [T2Space M] [CompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E]

/-- A section near a compact set extends to a compact set in the interior of a chart over which the
bundle is trivial, and does not change outside the chart. -/
theorem exists_section_union_interior {K C : Set M} (hK : IsCompact K) (hC : IsCompact C) {x₀ : M}
    {e : Trivialization G P.proj} (he : ContMDiffOn I' ((𝓡∂ 2).prod I) ∞ e e.source)
    (he' : ContMDiffOn ((𝓡∂ 2).prod I) I' ∞ e.toOpenPartialHomeomorph.symm e.target) {U : Set M}
    (hU : U = (extChartAt (𝓡∂ 2) x₀).source ∩
      extChartAt (𝓡∂ 2) x₀ ⁻¹' interior (range (𝓡∂ 2)) ∩ e.baseSet) (hCU : C ⊆ U) {N : Set M}
    {s : M → P.E} (hN : IsOpen N) (hKN : K ⊆ N) (hs : ContMDiffOn (𝓡∂ 2) I' ∞ s N)
    (hsp : ∀ b ∈ N, P.proj (s b) = b) :
    ∃ (N' : Set M) (s' : M → P.E), IsOpen N' ∧ K ∪ C ⊆ N' ∧ ContMDiffOn (𝓡∂ 2) I' ∞ s' N' ∧
      (∀ b ∈ N', P.proj (s' b) = b) ∧ ∀ b ∉ U, s' b = s b := by
  classical
  set φ := extChartAt (𝓡∂ 2) x₀ with hφ
  have hφc : ContinuousOn φ φ.source := continuousOn_extChartAt x₀
  have hUo : IsOpen U := hU ▸ (hφc.isOpen_inter_preimage (isOpen_extChartAt_source x₀)
    isOpen_interior).inter e.open_baseSet
  have hUs : U ⊆ φ.source := hU ▸ fun b hb => hb.1.1
  have hUi : ∀ b ∈ U, φ b ∈ interior (range (𝓡∂ 2)) := hU ▸ fun b hb => hb.1.2
  have hUe : U ⊆ e.baseSet := hU ▸ fun b hb => hb.2
  obtain ⟨K₁, hK₁, hKK₁, hK₁N⟩ := exists_compact_between hK hN hKN
  obtain ⟨C₁, hC₁, hCC₁, hC₁U⟩ := exists_compact_between hC hUo hCU
  have hT : IsOpen (φ.target ∩ interior (range (𝓡∂ 2))) := by
    rw [hφ, extChartAt_target, inter_assoc, inter_eq_self_of_subset_right interior_subset]
    exact ((chartAt _ x₀).open_target.preimage (𝓡∂ 2).continuous_symm).inter isOpen_interior
  set N₀ := φ.target ∩ interior (range (𝓡∂ 2)) ∩ φ.symm ⁻¹' (N ∩ U) with hN₀
  have hN₀o : IsOpen N₀ := ((continuousOn_extChartAt_symm x₀).mono
    inter_subset_left).isOpen_inter_preimage hT (hN.inter hUo)
  set g : EuclideanSpace ℝ (Fin 2) → G := fun z => (e (s (φ.symm z))).2 with hg
  have hmem : ∀ z ∈ N₀, s (φ.symm z) ∈ e.source := fun z hz =>
    e.mem_source.2 (by rw [hsp _ hz.2.1]; exact hUe hz.2.2)
  have hgs : ContMDiffOn (𝓡 2) I ∞ g N₀ :=
    contMDiff_snd.comp_contMDiffOn (he.comp (hs.comp ((contMDiffOn_extChartAt_symm x₀).mono
      (inter_subset_left.trans inter_subset_left)) fun z hz => hz.2.1) hmem)
  have hD : IsCompact (φ '' (K₁ ∩ C₁)) := (hK₁.inter_right hC₁.isClosed).image_of_continuousOn
    (hφc.mono fun b hb => hUs (hC₁U hb.2))
  have hDN : φ '' (K₁ ∩ C₁) ⊆ N₀ := by
    rintro _ ⟨b, hb, rfl⟩
    have hbU := hC₁U hb.2
    refine ⟨⟨φ.map_source (hUs hbU), hUi b hbU⟩, ?_⟩
    rw [mem_preimage, φ.left_inv (hUs hbU)]
    exact ⟨hK₁N hb.1, hbU⟩
  obtain ⟨f, O, hf, -, hDO, hfg⟩ :=
    PrincipalBundle.exists_contMDiff_eqOn_nhds_plane (I := I) hN₀o hgs hD hDN
  set t : M → P.E := fun b => e.toOpenPartialHomeomorph.symm (b, f (φ b)) with ht
  set s' : M → P.E := fun b => if b ∈ interior C₁ then t b else s b with hs'
  have hout : ∀ b ∈ interior K₁, s' b = s b := fun b hb => by
    by_cases hbC : b ∈ interior C₁
    · have hbU := hC₁U (interior_subset hbC)
      have h1 : f (φ b) = (e (s b)).2 := by
        rw [hfg (hDO (mem_image_of_mem φ ⟨interior_subset hb, interior_subset hbC⟩)), hg]
        simp only [φ.left_inv (hUs hbU)]
      have hsb : P.proj (s b) = b := hsp b (hK₁N (interior_subset hb))
      have hsrc : s b ∈ e.source := e.mem_source.2 (by rw [hsb]; exact hUe hbU)
      simp only [hs', if_pos hbC, ht, h1]
      conv_lhs => arg 2; arg 1; rw [← hsb, ← e.coe_fst hsrc]
      exact e.toOpenPartialHomeomorph.left_inv hsrc
    · simp only [hs', if_neg hbC]
  have htC : ContMDiffOn (𝓡∂ 2) I' ∞ t (interior C₁) := by
    refine he'.comp (contMDiffOn_id.prodMk (hf.comp_contMDiffOn
      ((contMDiffOn_extChartAt (I := 𝓡∂ 2) (x := x₀)).mono fun b hb => ?_))) fun b hb =>
        e.mem_target.2 (hUe (hC₁U (interior_subset hb)))
    rw [← extChartAt_source (𝓡∂ 2)]
    exact hUs (hC₁U (interior_subset hb))
  refine ⟨interior K₁ ∪ interior C₁, s', isOpen_interior.union isOpen_interior,
    union_subset_union hKK₁ hCC₁, fun b hb => ContMDiffAt.contMDiffWithinAt ?_, ?_,
    fun b hb => if_neg fun hbC => hb (hC₁U (interior_subset hbC))⟩
  · rcases hb with hb | hb
    · exact ((hs.mono (interior_subset.trans hK₁N)).congr hout).contMDiffAt
        (isOpen_interior.mem_nhds hb)
    · exact (htC.congr fun y hy => by simp only [hs', if_pos hy]).contMDiffAt
        (isOpen_interior.mem_nhds hb)
  · rintro b hb
    by_cases hbC : b ∈ interior C₁
    · simp only [hs', if_pos hbC, ht]
      exact e.proj_symm_apply' (hUe (hC₁U (interior_subset hbC)))
    · simp only [hs', if_neg hbC]
      exact hsp b (hK₁N (interior_subset (hb.resolve_right hbC)))

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) S] [IsManifold (𝓡 1) ∞ S] {j : S → M}

/-- A neighbourhood of the boundary retracts smoothly onto the boundary. -/
theorem exists_retraction_boundary [Nonempty S]
    (hj : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ j) (hji : Injective j)
    (hjb : ∀ x, (𝓡∂ 2).IsBoundaryPoint (j x))
    (hjd : ∀ x, Injective (mfderiv (𝓡 1) (𝓡∂ 2) j x)) :
    ∃ (U : Set M) (r : M → S), IsOpen U ∧ (∀ x, j x ∈ U) ∧ ContMDiffOn (𝓡∂ 2) (𝓡 1) ∞ r U ∧
      ∀ x, r (j x) = x := by
  obtain ⟨c, hc, hci, hcj⟩ := Manifold.exists_collar_of_embedding hj hji hjb hjd
  refine ⟨range c, fun y => (invFun c y).2, hc.isOpen_range, fun x => ⟨_, hcj x⟩, ?_, fun x => ?_⟩
  · rintro _ ⟨p, rfl⟩
    obtain ⟨Φ, hp, hΦ⟩ := hc p
    have hcp : c p ∈ Φ.target := hΦ hp ▸ Φ.map_source hp
    refine ContMDiffAt.contMDiffWithinAt (((contMDiff_snd _).comp (c p)
      (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hcp))).congr_of_eventuallyEq ?_)
    filter_upwards [Φ.open_target.mem_nhds hcp] with y hy
    have hy' : c (Φ.symm y) = y := (hΦ (Φ.symm.map_source hy)).trans (Φ.right_inv hy)
    conv_lhs => rw [← hy', leftInverse_invFun hci]
    rfl
  · show (invFun c (j x)).2 = x
    rw [← hcj x, leftInverse_invFun hci]

/-- **Extension of sections over a surface.** A smooth section over the boundary of a principal
bundle with simply connected group over a compact surface extends to a smooth section. -/
theorem exists_section_eq_of_surface [IsManifold I' ∞ P.E] (hP : P.IsSmooth (𝓡∂ 2) I I')
    (hj : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ j) (hji : Injective j) (hjr : range j = (𝓡∂ 2).boundary M)
    (hjd : ∀ x, Injective (mfderiv (𝓡 1) (𝓡∂ 2) j x)) {σ : S → P.E} (hσ : ContMDiff (𝓡 1) I' ∞ σ)
    (hσj : ∀ x, P.proj (σ x) = j x) :
    ∃ q : M → P.E, ContMDiff (𝓡∂ 2) I' ∞ q ∧ (∀ b, P.proj (q b) = b) ∧ ∀ x, q (j x) = σ x := by
  classical
  obtain ⟨N, s, hN, hjN, hs, hsp, hsj⟩ : ∃ (N : Set M) (s : M → P.E), IsOpen N ∧ range j ⊆ N ∧
      ContMDiffOn (𝓡∂ 2) I' ∞ s N ∧ (∀ b ∈ N, P.proj (s b) = b) ∧ ∀ x, s (j x) = σ x := by
    rcases isEmpty_or_nonempty S with h | h
    · exact ⟨∅, surjInv P.surjective_proj, isOpen_empty, by simp [range_eq_empty],
        fun b hb => hb.elim, fun b hb => hb.elim, fun x => isEmptyElim x⟩
    · obtain ⟨U, r, hU, hjU, hr, hrj⟩ := exists_retraction_boundary hj hji
        (fun x => (hjr ▸ mem_range_self x : j x ∈ (𝓡∂ 2).boundary M)) hjd
      exact exists_section_boundary hP hj hσ hσj hU hjU hr hrj
  obtain ⟨K, hK, hjK, hKN⟩ := exists_compact_between (isCompact_range hj.continuous) hN hjN
  set V : M → Trivialization G P.proj → Set M := fun x e => (extChartAt (𝓡∂ 2) x).source ∩
    extChartAt (𝓡∂ 2) x ⁻¹' interior (range (𝓡∂ 2)) ∩ e.baseSet with hV
  have hVo : ∀ x e, IsOpen (V x e) := fun x e => ((continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) isOpen_interior).inter e.open_baseSet
  -- no boundary point lies in these sets
  have hVj : ∀ x e y, j y ∉ V x e := fun x e y hy => by
    have hsrc : j y ∈ (chartAt (EuclideanHalfSpace 2) x).source := by
      rw [← extChartAt_source (𝓡∂ 2)]
      exact hy.1.1
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint (j y)).1
      (((𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ x) hsrc).2
        ((chartAt _ x).mem_interior_extend_target ((chartAt _ x).map_source hsrc) hy.1.2))
      (hjr ▸ mem_range_self y : j y ∈ (𝓡∂ 2).boundary M)
  have hlocal : ∀ x : M, ∃ (e : Trivialization G P.proj) (C : Set M), IsCompact C ∧
      (x ∉ range j → x ∈ interior C) ∧ C ⊆ V x e ∧
      ContMDiffOn I' ((𝓡∂ 2).prod I) ∞ e e.source ∧
      ContMDiffOn ((𝓡∂ 2).prod I) I' ∞ e.toOpenPartialHomeomorph.symm e.target := by
    intro x
    obtain ⟨e, hxe, -, he, he'⟩ := hP.exists_trivialization x
    by_cases hx : x ∈ range j
    · exact ⟨e, ∅, isCompact_empty, fun h => (h hx).elim, empty_subset _, he, he'⟩
    · rw [hjr] at hx
      obtain ⟨C, hC, hxC, hCU⟩ := exists_compact_subset (hVo x e) (⟨⟨mem_extChartAt_source x,
        ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).2 hx⟩, hxe⟩ : x ∈ V x e)
      exact ⟨e, C, hC, fun _ => hxC, hCU, he, he'⟩
  choose e C hC hxC hCU he he' using hlocal
  obtain ⟨F, hF⟩ := isOpen_interior.isClosed_compl.isCompact.elim_finite_subcover
    (fun x => interior (C x)) (fun _ => isOpen_interior) (fun x (hx : x ∈ (interior K)ᶜ) =>
      mem_iUnion.2 ⟨x, hxC x fun h => hx (hjK h)⟩)
  suffices key : ∀ F : Finset M, ∃ (N : Set M) (s : M → P.E), IsOpen N ∧
      (K ∪ ⋃ x ∈ F, C x) ⊆ N ∧ ContMDiffOn (𝓡∂ 2) I' ∞ s N ∧ (∀ b ∈ N, P.proj (s b) = b) ∧
      ∀ x, s (j x) = σ x by
    obtain ⟨N, s, -, hN, hs, hsp, hsj⟩ := key F
    have hall : ∀ b, b ∈ N := fun b => hN (by
      by_cases hb : b ∈ interior K
      · exact .inl (interior_subset hb)
      · obtain ⟨x, hx, hb⟩ := mem_iUnion₂.1 (hF hb)
        exact .inr (mem_iUnion₂.2 ⟨x, hx, interior_subset hb⟩))
    exact ⟨s, fun b => (hs b (hall b)).contMDiffAt
      (Filter.mem_of_superset Filter.univ_mem fun y _ => hall y), fun b => hsp b (hall b), hsj⟩
  intro F
  induction F using Finset.induction with
  | empty => exact ⟨N, s, hN, by simpa using hKN, hs, hsp, hsj⟩
  | insert a F _ ih =>
    obtain ⟨N, s, hN, hFN, hs, hsp, hsj⟩ := ih
    obtain ⟨N', s', hN', hsub, hs', hsp', hout⟩ := exists_section_union_interior
      (hK.union (F.isCompact_biUnion fun x _ => hC x)) (hC a) (he a) (he' a) rfl (hCU a) hN hFN hs
      hsp
    refine ⟨N', s', hN', ?_, hs', hsp', fun x => (hout _ (hVj a (e a) x)).trans (hsj x)⟩
    rw [Finset.set_biUnion_insert, union_comm (C a), ← union_assoc]
    exact hsub

end Surface

namespace BorderedField

open ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [IsTopologicalGroup G] [SimplyConnectedSpace G]

/-- Over a simply connected group the section of a bordered field over the boundary extends to a
smooth section over the surface. -/
theorem exists_section_eq_boundarySection (W : BorderedField I G) :
    ∃ q : W.carrier → W.bundle.E, ContMDiff W.IY W.IQ ∞ q ∧ (∀ y, W.bundle.proj (q y) = y) ∧
      ∀ x, q (W.incl x) = W.boundarySection x := by
  obtain ⟨cs, hm, o, i, i', -, -, hj, hb, -⟩ := W.isBoundary.exists_halfSpaceModel W.contMDiff_incl
  let _ := cs
  have := hm
  have hP : W.bundle.IsSmooth (𝓡∂ 2) I W.IQ :=
    ⟨i'.comp W.isSmooth.contMDiff_proj, fun b => by
      obtain ⟨e, hb, heq, he, he'⟩ := W.isSmooth.exists_trivialization b
      exact ⟨e, hb, heq, (i'.prodMap contMDiff_id).comp_contMDiffOn he,
        he'.comp (i.prodMap contMDiff_id).contMDiffOn fun _ h => h⟩, W.isSmooth.contMDiff_smul⟩
  obtain ⟨q, hq, hqp, hqj⟩ := exists_section_eq_of_surface hP hj hb.2.1.injective hb.2.2.1
    hb.2.2.2.1 W.contMDiff_boundarySection W.proj_boundarySection
  exact ⟨q, hq.comp i', hqp, hqj⟩

end BorderedField

end FurtherTheory
