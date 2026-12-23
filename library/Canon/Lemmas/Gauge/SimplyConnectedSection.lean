/-
Smooth sections of principal bundles with simply connected group over closed surfaces.
-/
import Canon.Lemmas.Gauge.BundleBase
import Canon.Lemmas.Manifold.LieGroupSmoothing
import Canon.Lemmas.Topology.SimplyConnectedGridExtension
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Principal bundles with simply connected group over surfaces

A smooth principal bundle with simply connected group over a compact Hausdorff surface without
boundary has a smooth section.  The surface is covered by finitely many compact sets lying in
charts over which the bundle is trivial; a section given near the sets already treated becomes in
the next chart a map of an open set of the plane to the group, which agrees near a compact set
with a smooth map of the whole plane.

## Main results

* `PrincipalBundle.exists_contMDiff_eqOn_nhds_plane`: smooth extension from a neighbourhood of a
  compact subset of the plane.
* `PrincipalBundle.IsSmooth.exists_smooth_section`: the smooth section.
-/

open Bundle MulOpposite Set Function Topology
open scoped Manifold ContDiff

universe u

noncomputable section

namespace PrincipalBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [IsTopologicalGroup G] [SimplyConnectedSpace G]

/-- A smooth map of an open set of the Euclidean plane to a simply connected Lie group agrees
near every compact subset of the set with a smooth map of the whole plane. -/
theorem exists_contMDiff_eqOn_nhds_plane {N K : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → G} (hN : IsOpen N) (hg : ContMDiffOn (𝓡 2) I ∞ g N)
    (hK : IsCompact K) (hKN : K ⊆ N) :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → G) (O : Set (EuclideanSpace ℝ (Fin 2))),
      ContMDiff (𝓡 2) I ∞ f ∧ IsOpen O ∧ K ⊆ O ∧ EqOn f g O := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  obtain ⟨h, O, hh, hO, hKO, hON, heq⟩ := SimplyConnectedSpace.exists_continuous_eqOn_nhds
    (hN.preimage e.symm.continuous)
    (hg.continuousOn.comp e.symm.continuous.continuousOn fun w hw => hw)
    (hK.image e.continuous) (by rintro _ ⟨z, hz, rfl⟩; simpa using hKN hz)
  have heq' : EqOn (fun z => h (e z)) g (e ⁻¹' O) := fun z hz => by simp [heq hz]
  obtain ⟨f, O', hf, hO', hKO', hfg⟩ := Manifold.exists_contMDiff_eqOn_nhds (I := I)
    (hh.comp e.continuous) (hO.preimage e.continuous)
    ((hg.mono fun z hz => by simpa using hON hz).congr fun z hz => heq' hz) hK
    fun z hz => hKO (mem_image_of_mem e hz)
  exact ⟨f, O' ∩ e ⁻¹' O, hf, hO'.inter (hO.preimage e.continuous),
    subset_inter hKO' fun z hz => hKO (mem_image_of_mem e hz),
    fun z hz => (hfg hz.1).trans (heq' hz.2)⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]
  {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

omit [IsManifold I' ∞ P.E] in
/-- One step of the construction: a section near a compact set extends to a compact set lying
in a chart and in a smooth trivialisation. -/
private theorem exists_section_union {K C : Set M}
    (hK : IsCompact K) (hC : IsCompact C) {x₀ : M} {e : Trivialization G P.proj}
    (he : ContMDiffOn I' ((𝓡 2).prod I) ∞ e e.source)
    (he' : ContMDiffOn ((𝓡 2).prod I) I' ∞ e.toOpenPartialHomeomorph.symm e.target)
    (hCU : C ⊆ (extChartAt (𝓡 2) x₀).source ∩ e.baseSet)
    {N : Set M} {s : M → P.E} (hN : IsOpen N) (hKN : K ⊆ N)
    (hs : ContMDiffOn (𝓡 2) I' ∞ s N) (hsp : ∀ b ∈ N, P.proj (s b) = b) :
    ∃ (N' : Set M) (s' : M → P.E), IsOpen N' ∧ K ∪ C ⊆ N' ∧ ContMDiffOn (𝓡 2) I' ∞ s' N' ∧
      ∀ b ∈ N', P.proj (s' b) = b := by
  classical
  set φ := extChartAt (𝓡 2) x₀ with hφ
  set U := φ.source ∩ e.baseSet with hU
  have hUo : IsOpen U := (isOpen_extChartAt_source x₀).inter e.open_baseSet
  obtain ⟨K₁, hK₁, hKK₁, hK₁N⟩ := exists_compact_between hK hN hKN
  obtain ⟨C₁, hC₁, hCC₁, hC₁U⟩ := exists_compact_between hC hUo hCU
  have hφc : ContinuousOn φ φ.source := continuousOn_extChartAt x₀
  set N₀ := φ.target ∩ φ.symm ⁻¹' (N ∩ U) with hN₀
  have hN₀o : IsOpen N₀ := (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
    (isOpen_extChartAt_target x₀) (hN.inter hUo)
  set g : EuclideanSpace ℝ (Fin 2) → G := fun z => (e (s (φ.symm z))).2 with hg
  have hmem : ∀ z ∈ N₀, s (φ.symm z) ∈ e.source := fun z hz =>
    e.mem_source.2 (by rw [hsp _ hz.2.1]; exact hz.2.2.2)
  have hgs : ContMDiffOn (𝓡 2) I ∞ g N₀ :=
    contMDiff_snd.comp_contMDiffOn (he.comp (hs.comp
      ((contMDiffOn_extChartAt_symm x₀).mono inter_subset_left) fun z hz => hz.2.1) hmem)
  have hD : IsCompact (φ '' (K₁ ∩ C₁)) := (hK₁.inter_right hC₁.isClosed).image_of_continuousOn
    (hφc.mono fun b hb => (hC₁U hb.2).1)
  have hDN : φ '' (K₁ ∩ C₁) ⊆ N₀ := by
    rintro _ ⟨b, hb, rfl⟩
    refine ⟨φ.map_source (hC₁U hb.2).1, ?_⟩
    rw [mem_preimage, φ.left_inv (hC₁U hb.2).1]
    exact ⟨hK₁N hb.1, hC₁U hb.2⟩
  obtain ⟨f, O, hf, -, hDO, hfg⟩ := exists_contMDiff_eqOn_nhds_plane (I := I) hN₀o hgs hD hDN
  set t : M → P.E := fun b => e.toOpenPartialHomeomorph.symm (b, f (φ b)) with ht
  set s' : M → P.E := fun b => if b ∈ interior C₁ then t b else s b with hs'
  have hout : ∀ b ∈ interior K₁, s' b = s b := fun b hb => by
    by_cases hbC : b ∈ interior C₁
    · have hbU := hC₁U (interior_subset hbC)
      have h1 : f (φ b) = (e (s b)).2 := by
        rw [hfg (hDO (mem_image_of_mem φ ⟨interior_subset hb, interior_subset hbC⟩)), hg]
        simp only [φ.left_inv hbU.1]
      have hsb : P.proj (s b) = b := hsp b (hK₁N (interior_subset hb))
      have hsrc : s b ∈ e.source := e.mem_source.2 (by rw [hsb]; exact hbU.2)
      simp only [hs', if_pos hbC, ht, h1]
      conv_lhs => arg 2; arg 1; rw [← hsb, ← e.coe_fst hsrc]
      exact e.toOpenPartialHomeomorph.left_inv hsrc
    · simp only [hs', if_neg hbC]
  have htC : ContMDiffOn (𝓡 2) I' ∞ t (interior C₁) := by
    refine he'.comp (contMDiffOn_id.prodMk (hf.comp_contMDiffOn
      ((contMDiffOn_extChartAt (I := 𝓡 2) (x := x₀)).mono fun b hb => ?_))) fun b hb =>
        e.mem_target.2 (hC₁U (interior_subset hb)).2
    rw [← extChartAt_source (𝓡 2)]
    exact (hC₁U (interior_subset hb)).1
  refine ⟨interior K₁ ∪ interior C₁, s', isOpen_interior.union isOpen_interior,
    union_subset_union hKK₁ hCC₁, fun b hb => ContMDiffAt.contMDiffWithinAt ?_, ?_⟩
  · rcases hb with hb | hb
    · exact ((hs.mono (interior_subset.trans hK₁N)).congr hout).contMDiffAt
        (isOpen_interior.mem_nhds hb)
    · exact (htC.congr fun y hy => by simp only [hs', if_pos hy]).contMDiffAt
        (isOpen_interior.mem_nhds hb)
  · rintro b hb
    by_cases hbC : b ∈ interior C₁
    · simp only [hs', if_pos hbC, ht]
      exact e.proj_symm_apply' (hC₁U (interior_subset hbC)).2
    · simp only [hs', if_neg hbC]
      exact hsp b (hK₁N (interior_subset (hb.resolve_right hbC)))

/-- A smooth principal bundle with simply connected group over a compact Hausdorff surface
without boundary has a smooth section. -/
theorem IsSmooth.exists_smooth_section (hP : P.IsSmooth (𝓡 2) I I') :
    ∃ s : M → P.E, ContMDiff (𝓡 2) I' ∞ s ∧ ∀ b, P.proj (s b) = b := by
  classical
  have hlocal : ∀ x : M, ∃ (e : Trivialization G P.proj) (C : Set M), IsCompact C ∧
      x ∈ interior C ∧ C ⊆ (extChartAt (𝓡 2) x).source ∩ e.baseSet ∧
      ContMDiffOn I' ((𝓡 2).prod I) ∞ e e.source ∧
      ContMDiffOn ((𝓡 2).prod I) I' ∞ e.toOpenPartialHomeomorph.symm e.target := by
    intro x
    obtain ⟨e, hx, -, he, he'⟩ := hP.exists_trivialization x
    obtain ⟨C, hC, hxC, hCU⟩ := exists_compact_subset
      ((isOpen_extChartAt_source (I := 𝓡 2) x).inter e.open_baseSet)
      ⟨mem_extChartAt_source x, hx⟩
    exact ⟨e, C, hC, hxC, hCU, he, he'⟩
  choose e C hC hxC hCU he he' using hlocal
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (C x))
    (fun _ => isOpen_interior) fun x _ => mem_iUnion.2 ⟨x, hxC x⟩
  suffices key : ∀ F : Finset M, ∃ (N : Set M) (s : M → P.E), IsOpen N ∧
      (⋃ x ∈ F, C x) ⊆ N ∧ ContMDiffOn (𝓡 2) I' ∞ s N ∧ ∀ b ∈ N, P.proj (s b) = b by
    obtain ⟨N, s, -, hN, hs, hsp⟩ := key F
    have hall : ∀ b, b ∈ N := fun b => hN (by
      obtain ⟨x, hx, hb⟩ := mem_iUnion₂.1 (hF (mem_univ b))
      exact mem_iUnion₂.2 ⟨x, hx, interior_subset hb⟩)
    exact ⟨s, fun b => (hs b (hall b)).contMDiffAt
      (Filter.mem_of_superset Filter.univ_mem fun y _ => hall y), fun b => hsp b (hall b)⟩
  intro F
  induction F using Finset.induction with
  | empty =>
    exact ⟨∅, surjInv P.surjective_proj, isOpen_empty, by simp, fun b hb => hb.elim,
      fun b hb => hb.elim⟩
  | insert a F _ ih =>
    obtain ⟨N, s, hN, hFN, hs, hsp⟩ := ih
    obtain ⟨N', s', hN', hsub, hs', hsp'⟩ := exists_section_union
      (F.isCompact_biUnion fun x _ => hC x) (hC a) (he a) (he' a) (hCU a) hN hFN hs hsp
    refine ⟨N', s', hN', ?_, hs', hsp'⟩
    rw [Finset.set_biUnion_insert, union_comm]
    exact hsub

end PrincipalBundle
