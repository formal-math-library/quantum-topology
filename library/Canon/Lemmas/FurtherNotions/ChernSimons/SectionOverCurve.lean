/-
Sections of principal bundles over surfaces that extend a section over the boundary and a curve.
-/
import Canon.Lemmas.ChernSimons.BorderedMaps
import Canon.Lemmas.FurtherTheory.ChernSimons.BorderedSection
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.SubmanifoldRetraction

/-!
# Extension of sections over curves in a surface

For a simply connected group a section of a principal bundle over the boundary of a compact surface
and over closed curves in its interior extends to a smooth section over the surface. So for a cut of
a bordered field there is a section over the whole surface that is the chosen one over the boundary
and over the curves of the cut.

## Main results

* `FurtherNotions.exists_section_eq_of_curve`: the extension over a surface.
* `FurtherNotions.exists_section_eq_curveSection`, `FurtherNotions.exists_section_eq_curveSection_two`: the
  section of a cut and of two successive cuts.
-/

open Bundle MulOpposite Set Function Topology FurtherTheory
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [IsTopologicalGroup G] [SimplyConnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [T2Space M] [CompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) S] [IsManifold (𝓡 1) ∞ S] {j : S → M}

/-- **Extension of sections over a surface.** A smooth section of a principal bundle with simply
connected group over closed curves in a compact surface, the boundary among them, extends to a
smooth section over the surface. -/
theorem exists_section_eq_of_curve (hP : P.IsSmooth (𝓡∂ 2) I I') (hj : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ j)
    (hji : Injective j) (hjr : (𝓡∂ 2).boundary M ⊆ range j)
    (hjd : ∀ x, Injective (mfderiv (𝓡 1) (𝓡∂ 2) j x)) {σ : S → P.E} (hσ : ContMDiff (𝓡 1) I' ∞ σ)
    (hσj : ∀ x, P.proj (σ x) = j x) :
    ∃ q : M → P.E, ContMDiff (𝓡∂ 2) I' ∞ q ∧ (∀ b, P.proj (q b) = b) ∧ ∀ x, q (j x) = σ x := by
  classical
  obtain ⟨N, s, hN, hjN, hs, hsp, hsj⟩ : ∃ (N : Set M) (s : M → P.E), IsOpen N ∧ range j ⊆ N ∧
      ContMDiffOn (𝓡∂ 2) I' ∞ s N ∧ (∀ b ∈ N, P.proj (s b) = b) ∧ ∀ x, s (j x) = σ x := by
    rcases isEmpty_or_nonempty S with h | h
    · exact ⟨∅, surjInv P.surjective_proj, isOpen_empty, by simp [range_eq_empty],
        fun b hb => hb.elim, fun b hb => hb.elim, fun x => isEmptyElim x⟩
    · obtain ⟨U, r, hU, hjU, hr, hrj⟩ :=
        Manifold.exists_retraction_of_injective_immersion hj hji hjd
      exact exists_section_boundary hP hj hσ hσj hU (fun x => hjU (mem_range_self x)) hr hrj
  have hjc : IsClosed (range j) := (isCompact_range hj.continuous).isClosed
  obtain ⟨K, hK, hjK, hKN⟩ := exists_compact_between (isCompact_range hj.continuous) hN hjN
  set V : M → Trivialization G P.proj → Set M := fun x e => (extChartAt (𝓡∂ 2) x).source ∩
    extChartAt (𝓡∂ 2) x ⁻¹' interior (range (𝓡∂ 2)) ∩ e.baseSet with hV
  have hVo : ∀ x e, IsOpen (V x e) := fun x e => ((continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) isOpen_interior).inter e.open_baseSet
  have hlocal : ∀ x : M, ∃ (e : Trivialization G P.proj) (C : Set M), IsCompact C ∧
      (x ∉ range j → x ∈ interior C) ∧ C ⊆ V x e ∧ (∀ y, j y ∉ V x e) ∧
      ContMDiffOn I' ((𝓡∂ 2).prod I) ∞ e e.source ∧
      ContMDiffOn ((𝓡∂ 2).prod I) I' ∞ e.toOpenPartialHomeomorph.symm e.target := by
    intro x
    obtain ⟨e₀, hxe, -, he, he'⟩ := hP.exists_trivialization x
    let e : Trivialization G P.proj := e₀.restrOpen (range j)ᶜ hjc.isOpen_compl
    have hes : e.source ⊆ e₀.source := fun p hp =>
      e₀.mem_source.2 (e.mem_source.1 hp).1
    have het : e.target ⊆ e₀.target := fun p hp =>
      e₀.mem_target.2 (e.mem_target.1 hp).1
    have hev : ∀ y, j y ∉ V x e := fun y hy => hy.2.2 (mem_range_self y)
    by_cases hx : x ∈ range j
    · exact ⟨e, ∅, isCompact_empty, fun h => (h hx).elim, empty_subset _, hev, he.mono hes,
        he'.mono het⟩
    · have hxb : x ∉ (𝓡∂ 2).boundary M := fun h => hx (hjr h)
      obtain ⟨C, hC, hxC, hCU⟩ := exists_compact_subset (hVo x e) (⟨⟨mem_extChartAt_source x,
        ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).2 hxb⟩, hxe, hx⟩ : x ∈ V x e)
      exact ⟨e, C, hC, fun _ => hxC, hCU, hev, he.mono hes, he'.mono het⟩
  choose e C hC hxC hCU hVj he he' using hlocal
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
    refine ⟨N', s', hN', ?_, hs', hsp', fun x => (hout _ (hVj a x)).trans (hsj x)⟩
    rw [Finset.set_biUnion_insert, union_comm (C a), ← union_assoc]
    exact hsub

end Surface

open ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [SimplyConnectedSpace G]

/-- Over a simply connected group the section over the boundary and a section over closed curves in
the interior extend together to a smooth section over the surface. -/
theorem exists_section_eq_of_embedding (W : BorderedField I G) {S : Type} [TopologicalSpace S]
    [T2Space S] [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) S] [IsManifold (𝓡 1) ∞ S]
    {j : S → W.carrier} (hj : ContMDiff (𝓡 1) W.IY ∞ j) (hji : Injective j)
    (hjd : ∀ x, Injective (mfderiv (𝓡 1) W.IY j x)) (hjr : range j ⊆ W.IY.interior W.carrier)
    {σ : S → W.bundle.E} (hσ : ContMDiff (𝓡 1) W.IQ ∞ σ) (hσj : ∀ x, W.bundle.proj (σ x) = j x) :
    ∃ q : W.carrier → W.bundle.E, ContMDiff W.IY W.IQ ∞ q ∧ (∀ y, W.bundle.proj (q y) = y) ∧
      (∀ x, q (W.incl x) = W.boundarySection x) ∧ ∀ x, q (j x) = σ x := by
  obtain ⟨cs, hm, o, i, i', -, -, hi, hb, hbd⟩ :=
    W.isBoundary.exists_halfSpaceModel W.contMDiff_incl
  let _ := cs
  have := hm
  have hP : W.bundle.IsSmooth (𝓡∂ 2) I W.IQ :=
    ⟨i'.comp W.isSmooth.contMDiff_proj, fun b => by
      obtain ⟨e, hb, heq, he, he'⟩ := W.isSmooth.exists_trivialization b
      exact ⟨e, hb, heq, (i'.prodMap contMDiff_id).comp_contMDiffOn he,
        he'.comp (i.prodMap contMDiff_id).contMDiffOn fun _ h => h⟩, W.isSmooth.contMDiff_smul⟩
  have hj' : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ j := i'.comp hj
  have hdis : ∀ x y, W.incl x ≠ j y := fun x y h =>
    (W.IY.isInteriorPoint_iff_not_isBoundaryPoint (j y)).1 (hjr ⟨y, rfl⟩)
      (h ▸ (W.range_incl ▸ Set.mem_range_self x : W.incl x ∈ W.IY.boundary W.carrier))
  have hd : ∀ x, Injective (mfderiv (𝓡 1) (𝓡∂ 2) (Sum.elim W.incl j) x) := by
    rintro (x | x)
    · rw [← Manifold.mfderiv_comp_inl]
      exact hb.2.2.2.1 x
    · rw [← Manifold.mfderiv_comp_inr]
      have h := hjd x
      rw [show j = id ∘ j from rfl, mfderiv_comp x
        ((i _).mdifferentiableAt (by simp)) ((hj' x).mdifferentiableAt (by simp))] at h
      exact Injective.of_comp h
  obtain ⟨q, hq, hqp, hqj⟩ := exists_section_eq_of_curve hP (hi.sumElim hj')
    (W.injective_incl.sumElim hji hdis)
    (fun y hy => by
      rw [hbd, ← W.range_incl] at hy
      obtain ⟨x, hx⟩ := hy
      exact ⟨Sum.inl x, hx⟩) hd
    (W.contMDiff_boundarySection.sumElim hσ) (Sum.rec W.proj_boundarySection hσj)
  exact ⟨q, hq.comp i', hqp, fun x => hqj (Sum.inl x), fun x => hqj (Sum.inr x)⟩

/-- For a cut there is a smooth section over the surface that is the given one over the boundary and
the chosen one over the curves of the cut. -/
theorem exists_section_eq_curveSection {W : BorderedField I G} (C : W.Cut) :
    ∃ q : W.carrier → W.bundle.E, ContMDiff W.IY W.IQ ∞ q ∧ (∀ y, W.bundle.proj (q y) = y) ∧
      (∀ x, q (W.incl x) = W.boundarySection x) ∧ ∀ x, q (C.embedding x) = C.curveSection x := by
  obtain ⟨-, ⟨he, hee, hed, hei⟩, -⟩ := C.isCutAlong
  exact exists_section_eq_of_embedding W he hee.injective hed hei C.contMDiff_curveSection
    C.proj_curveSection

/-- For two successive cuts there is a smooth section over the surface that is the given one over
the boundary and the chosen one over the curves of both cuts. -/
theorem exists_section_eq_curveSection_two {W : BorderedField I G} (C : W.Cut) (C' : C.cut.Cut) :
    ∃ q : W.carrier → W.bundle.E, ContMDiff W.IY W.IQ ∞ q ∧ (∀ y, W.bundle.proj (q y) = y) ∧
      (∀ x, q (W.incl x) = W.boundarySection x) ∧ (∀ x, q (C.embedding x) = C.curveSection x) ∧
        ∀ x, q (C.glue (C'.embedding x)) = C.glueMap (C'.curveSection x) := by
  obtain ⟨-, ⟨he, hee, hed, hei⟩, -, -, -, ⟨hg, -, -, hgd⟩, ⟨-, -, hgr, hgi⟩, hgb⟩ := C.isCutAlong
  obtain ⟨-, ⟨he', hee', hed', hei'⟩, -⟩ := C'.isCutAlong
  have hint : ∀ y, C'.embedding y ∉ C.cut.IY.boundary C.cut.carrier := fun y =>
    (C.cut.IY.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hei' ⟨y, rfl⟩)
  have hout : ∀ y, C'.embedding y ∉ C.glue ⁻¹' range C.embedding := fun y h =>
    hint y (hgb ▸ Or.inr (hgr ▸ h))
  obtain ⟨q, hq, hqp, hqi, hqj⟩ := exists_section_eq_of_embedding W
    (j := Sum.elim C.embedding (C.glue ∘ C'.embedding))
    (σ := Sum.elim C.curveSection (C.glueMap ∘ C'.curveSection))
    (he.sumElim (hg.comp he')) (hee.injective.sumElim
      (fun x y h => hee'.injective (hgi (hout x) (hout y) h)) fun x y h => hout y ⟨x, h⟩)
    (by
      rintro (x | x)
      · rw [← Manifold.mfderiv_comp_inl]
        exact hed x
      · rw [← Manifold.mfderiv_comp_inr, Sum.elim_comp_inr, mfderiv_comp x
          ((hg _).mdifferentiableAt (by simp)) ((he' x).mdifferentiableAt (by simp))]
        exact (hgd _).injective.comp (hed' x))
    (by
      rintro _ ⟨x | x, rfl⟩
      · exact hei ⟨x, rfl⟩
      · exact (W.IY.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h =>
          hint x (hgb ▸ Or.inl h))
    (C.contMDiff_curveSection.sumElim (C.glueMap_mem.1.comp C'.contMDiff_curveSection))
    (Sum.rec C.proj_curveSection fun x => (C.proj_glueMap _).trans
      (congrArg C.glue (C'.proj_curveSection x)))
  exact ⟨q, hq, hqp, hqi, fun x => hqj (Sum.inl x), fun x => hqj (Sum.inr x)⟩

end FurtherNotions
