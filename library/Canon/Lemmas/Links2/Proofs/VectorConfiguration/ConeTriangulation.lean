import Canon.Lemmas.Links2.VectorConfiguration.Triangulation
import Canon.Lemmas.SpineCalculus.Filling.ConeTriangulation

/-!
# Triangulations of cones by their maximal cells

A triangulation of a finite vector configuration has cells of all dimensions.  The triangulations of
cones in the filling of spines are recorded by their maximal cells, which span the same space as the
whole configuration.  Both records carry the same information, and they induce the same
triangulations on the faces of the cone.

## Main results

* `Published2.Links.VectorConfiguration.isConeTriangulation_iff`: a family of cells triangulates the
  cone exactly when it consists of the maximal cells of a triangulation of the configuration.
* `Published2.Links.VectorConfiguration.mem_faceTrace_iff`: the triangulations of a face.
-/

noncomputable section

open Filter PointedCone
open scoped Topology

namespace Published2.Links.VectorConfiguration

open Published2.VectorConfiguration SpineCalculus.Filling
open Finsupp (linearCombination)

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V] {w : ι → V} {A : Finset ι}
  {T : Finset (Finset ι)} {T' : Set (Finset ι)} {C D : Finset ι} {c c' : ι →₀ ℝ} {z : V}

/-- A combination with non-negative coefficients lies in the cone over its support. -/
theorem linearCombination_mem_hull {B : Set ι} (hc : ∀ a, 0 ≤ c a) (hB : ↑c.support ⊆ B) :
    linearCombination ℝ w c ∈ hull ℝ (w '' B) := by
  rw [Finsupp.linearCombination_apply]
  exact sum_mem fun a ha => smul_mem _ (hc a) (subset_hull ⟨a, hB ha, rfl⟩)

/-- The cones of the two theories agree. -/
theorem inCone_iff : InCone w A z ↔ z ∈ hull ℝ (w '' A) := by
  refine ⟨fun ⟨c, hc, h⟩ => h ▸ linearCombination_mem_hull hc.nonneg (by
    exact_mod_cast hc.support_subset), fun h => ?_⟩
  obtain ⟨c, hc, rfl⟩ := mem_hull_image_iff.1 h
  exact InCone.sum A fun a ha => (InCone.vertex ha).smul (hc a ha)

/-- Weights on independent vectors are determined by their point. -/
theorem eq_of_isWeights (hC : LinearIndepOn ℝ w (C : Set ι)) (hc : IsWeights C c)
    (hc' : IsWeights C c') (h : linearCombination ℝ w c = linearCombination ℝ w c') : c = c' :=
  sub_eq_zero.1 (linearIndepOn_iff.1 hC _ (Submodule.sub_mem _
    ((Finsupp.mem_supported ℝ c).2 (Finset.coe_subset.2 hc.support_subset))
    ((Finsupp.mem_supported ℝ c').2 (Finset.coe_subset.2 hc'.support_subset)))
    (by rw [map_sub, h, sub_self]))

/-- **Every cell lies in a cell that spans the space of the configuration.** -/
theorem exists_full_cell (h : IsTriangulation ℝ w A T') (hC : C ∈ T') :
    ∃ D ∈ T', C ⊆ D ∧ Submodule.span ℝ (w '' D) = Submodule.span ℝ (w '' A) := by
  classical
  set K := h.finite.toFinset
  have hmem : ∀ {D}, D ∈ K ↔ D ∈ T' := h.finite.mem_toFinset
  obtain ⟨q, hq, hq'⟩ := exists_inCone_forall_notMem (w := w) (A := A)
    (K.filter fun D : Finset ι => Submodule.span ℝ (w '' D) ≠ Submodule.span ℝ (w '' A))
    (fun D => Submodule.span ℝ (w '' D)) fun D hD => by
      by_contra! hall
      refine (Finset.mem_filter.1 hD).2 (le_antisymm (Submodule.span_mono
        (Set.image_mono (h.subset D (hmem.1 (Finset.mem_filter.1 hD).1)))) (Submodule.span_le.2 ?_))
      rintro _ ⟨a, ha, rfl⟩
      exact hall a ha
  have hz : InCone w C (∑ a ∈ C, (1 : ℝ) • w a) :=
    InCone.sum C fun a ha => (InCone.vertex ha).smul zero_le_one
  obtain ⟨D, hD, hfreq⟩ := exists_frequently (K := K)
    (P := fun D r => InCone w D (∑ a ∈ C, (1 : ℝ) • w a + r • q)) fun r hr => by
      obtain ⟨D, hD, hx⟩ := h.cover _ (inCone_iff.1 ((hz.mono
        (by exact_mod_cast h.subset C hC)).add (hq.smul hr.le)))
      exact ⟨D, hmem.2 hD, inCone_iff.2 hx⟩
  have hD' := hmem.1 hD
  have hzD := InCone.of_frequently (h.linearIndepOn D hD') hfreq
  refine ⟨D, hD', fun a ha => ?_, ?_⟩
  · exact_mod_cast (subset_of_pos_mem_hull (h.linearIndepOn C hC) subset_rfl Set.inter_subset_left
      (fun _ _ => one_pos) (h.inter C hC D hD' ⟨inCone_iff.1 hz, inCone_iff.1 hzD⟩) ha).2
  · by_contra hne
    refine hq' D (Finset.mem_filter.2 ⟨hD, hne⟩) ?_
    obtain ⟨r, hr, hr0⟩ := (hfreq.and_eventually self_mem_nhdsWithin).exists
    have := Submodule.sub_mem _ hr.mem_span hzD.mem_span
    rw [add_sub_cancel_left] at this
    simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt (show (0 : ℝ) < r from hr0))] using
      Submodule.smul_mem _ r⁻¹ this

/-- The maximal cells are those that span the space of the configuration. -/
theorem maximal_iff_span_eq (h : IsTriangulation ℝ w A T') : Maximal (· ∈ T') C ↔
    C ∈ T' ∧ Submodule.span ℝ (w '' C) = Submodule.span ℝ (w '' A) := by
  refine ⟨fun hC => ⟨hC.prop, ?_⟩, fun ⟨hC, hs⟩ => ⟨hC, fun D hD hCD a ha => ?_⟩⟩
  · obtain ⟨D, hD, hCD, hs⟩ := exists_full_cell h hC.prop
    rwa [← hC.eq_of_ge hD hCD]
  · by_contra haC
    refine ((linearIndepOn_insert (by exact_mod_cast haC)).1 ((h.linearIndepOn D hD).mono
      (Set.insert_subset (by exact_mod_cast ha) (by exact_mod_cast hCD)))).2 ?_
    rw [hs]
    exact Submodule.subset_span ⟨a, h.subset D hD ha, rfl⟩

/-- The subsets of the members of a triangulation by maximal cells form a triangulation. -/
theorem isTriangulation_closure (h : IsConeTriangulation w A T) :
    IsTriangulation ℝ w A {C | ∃ s ∈ T, C ⊆ s} where
  finite := by
    classical
    refine (T.biUnion Finset.powerset).finite_toSet.subset fun C ⟨s, hs, hC⟩ => ?_
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_powerset.2 hC⟩)
  subset := fun C ⟨s, hs, hC⟩ => by exact_mod_cast hC.trans (h.subset s hs)
  linearIndepOn := fun C ⟨s, hs, hC⟩ => (h.indep s hs).mono (by exact_mod_cast hC)
  mem_of_subset := fun C ⟨s, hs, hC⟩ D hD => ⟨s, hs, hD.trans hC⟩
  cover x hx := by
    obtain ⟨s, hs, hx⟩ := h.cover x (inCone_iff.2 hx)
    exact ⟨s, ⟨s, hs, subset_rfl⟩, inCone_iff.1 hx⟩
  inter := by
    rintro C ⟨s, hs, hC⟩ D ⟨s', hs', hD⟩ x ⟨hxC, hxD⟩
    obtain ⟨c, hc, rfl⟩ := inCone_iff.2 hxC
    obtain ⟨d, hd, e⟩ := inCone_iff.2 hxD
    obtain rfl := h.unique s hs s' hs' c d (hc.mono hC) (hd.mono hD) e.symm
    exact linearCombination_mem_hull hc.nonneg (Set.subset_inter
      (by exact_mod_cast hc.support_subset) (by exact_mod_cast hd.support_subset))

/-- **Triangulations of cones by their maximal cells.**  A finite family of sets of labels
triangulates the cone over a finite vector configuration exactly when its members are the maximal
cells of a triangulation of the configuration, and there is only one such triangulation. -/
theorem isConeTriangulation_iff : IsConeTriangulation w A T ↔
    ∃! T' : Set (Finset ι), IsTriangulation ℝ w A T' ∧ ∀ s, s ∈ T ↔ Maximal (· ∈ T') s := by
  refine ⟨fun h => ⟨{C | ∃ s ∈ T, C ⊆ s}, ⟨isTriangulation_closure h, fun s => ⟨fun hs =>
    ⟨⟨s, hs, subset_rfl⟩, fun D ⟨s', hs', hD⟩ hsD => ?_⟩, fun hs => ?_⟩⟩, fun T' hT' => ?_⟩,
    fun ⟨T', ⟨h, hT⟩, _⟩ => ?_⟩
  · rwa [h.eq_of_subset hs hs' (hsD.trans hD)]
  · obtain ⟨s', hs', hss'⟩ := hs.prop
    rwa [← hs.eq_of_ge (y := s') ⟨s', hs', subset_rfl⟩ hss']
  · ext C
    refine ⟨fun hC => ?_, fun ⟨s, hs, hC⟩ => hT'.1.mem_of_subset s ((hT'.2 s).1 hs).prop C hC⟩
    obtain ⟨D, hD, hCD, hs⟩ := exists_full_cell hT'.1 hC
    exact ⟨D, (hT'.2 D).2 ((maximal_iff_span_eq hT'.1).2 ⟨hD, hs⟩), hCD⟩
  · have hmem : ∀ {s}, s ∈ T → s ∈ T' := fun {s} hs => ((hT s).1 hs).prop
    refine ⟨fun s hs => by exact_mod_cast h.subset s (hmem hs), fun s hs =>
      h.linearIndepOn s (hmem hs), fun s hs => ((maximal_iff_span_eq h).1 ((hT s).1 hs)).2,
      fun z hz => ?_, fun s hs s' hs' c c' hc hc' e => ?_⟩
    · obtain ⟨C, hC, hz⟩ := h.cover z (inCone_iff.1 hz)
      obtain ⟨D, hD, hCD, hs⟩ := exists_full_cell h hC
      exact ⟨D, (hT D).2 ((maximal_iff_span_eq h).2 ⟨hD, hs⟩), (inCone_iff.2 hz).mono hCD⟩
    · classical
      have hx := h.inter s (hmem hs) s' (hmem hs') ⟨inCone_iff.1 ⟨c, hc, rfl⟩,
        inCone_iff.1 ⟨c', hc', e.symm⟩⟩
      rw [← Finset.coe_inter, ← inCone_iff] at hx
      obtain ⟨d, hd, hdc⟩ := hx
      exact (eq_of_isWeights (h.linearIndepOn s (hmem hs)) hc (hd.mono Finset.inter_subset_left)
        hdc.symm).trans (eq_of_isWeights (h.linearIndepOn s' (hmem hs')) hc'
          (hd.mono Finset.inter_subset_right) (e.symm.trans hdc.symm)).symm

open Classical in
/-- **The triangulations of a face.**  Let `T` consist of the maximal cells of the triangulation
`T'` of a finite vector configuration.  For every face of its cone the traces of the cells of `T`
are the maximal cells of the triangulation that `T'` induces on the face. -/
theorem mem_faceTrace_iff (h : IsTriangulation ℝ w A T') (hT : ∀ s, s ∈ T ↔ Maximal (· ∈ T') s)
    {F : PointedCone ℝ V} (hF : F.IsFaceOf (hull ℝ (w '' A))) :
    C ∈ SpineCalculus.Filling.faceTrace w (A.filter (w · ∈ F)) T ↔
      Maximal (· ∈ Published2.VectorConfiguration.faceTrace w T' F) C := by
  have hB : ((A.filter (w · ∈ F) : Finset ι) : Set ι) = {a ∈ (A : Set ι) | w a ∈ F} := by
    ext a
    simp
  have hF' := h.faceTrace hF
  rw [← hB] at hF'
  rw [SpineCalculus.Filling.faceTrace, Finset.mem_filter, Finset.mem_image]
  refine ⟨fun ⟨⟨s, hs, e⟩, hspan⟩ => (maximal_iff_span_eq hF').2 ⟨?_, hspan⟩, fun hC => ?_⟩
  · subst e
    exact ⟨h.mem_of_subset s ((hT s).1 hs).prop _ Finset.inter_subset_left,
      fun a ha => (Finset.mem_filter.1 (Finset.mem_inter.1 ha).2).2⟩
  · refine ⟨?_, ((maximal_iff_span_eq hF').1 hC).2⟩
    obtain ⟨D, hD, hCD, hs⟩ := exists_full_cell h hC.prop.1
    refine ⟨D, (hT D).2 ((maximal_iff_span_eq h).2 ⟨hD, hs⟩), hC.eq_of_ge ⟨h.mem_of_subset D hD _
      Finset.inter_subset_left, fun a ha => (Finset.mem_filter.1 (Finset.mem_inter.1 ha).2).2⟩
      (Finset.subset_inter hCD ?_)⟩
    exact_mod_cast hF'.subset C hC.prop

end Published2.Links.VectorConfiguration

end
