/-
Surfaces without closed components are joined with their ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Connected
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SubmanifoldChart

/-!
# Joining points with the ends of a surface

A surface between two links has no closed components.  So each of its points is joined with an end
in the surface.  The points off the surface are joined with the ends off the surface, since
submanifolds of codimension two do not separate a manifold.

## Main results

* `FurtherProofs.SingularCube.isSlight_of_forall_isSubmanifoldAt`
* `FurtherProofs.SingularCube.exists_isPreconnected_of_isClosed`
-/

open Set Filter Function Manifold Module
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- **Submanifolds of codimension two are slight**: they do not separate the manifold. -/
theorem isSlight_of_forall_isSubmanifoldAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] {Z : Set M} (hE : 2 ≤ finrank ℝ E) (h : ∀ x, IsSubmanifoldAt I Z x) :
    Orbifold.IsSlight I Z := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  refine .of_forall (isClosed_of_forall_isSubmanifoldAt h) hE fun x hx => ?_
  obtain ⟨e, hxe, -, he, heZ⟩ := (h x).exists_chart hx
  have hd : finrank ℝ E = finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E - finrank ℝ ℂ)) × ℂ) := by
    rw [finrank_prod, finrank_euclideanSpace_fin, Complex.finrank_real_complex]
    omega
  let L := ContinuousLinearEquiv.ofFinrankEq hd
  refine ⟨e.source, e.open_source.mem_nhds hxe, L ⁻¹' e.target,
    L ⁻¹' (e.target ∩ {v | v.2 = 0}), e.symm ∘ L, e.open_target.preimage L.continuous,
    preimage_mono inter_subset_left, (he.of_le (by simp)).comp L.contDiff.contMDiff.contMDiffOn
      subset_rfl, ?_, ?_⟩
  · rintro y ⟨hy, hyZ⟩
    exact ⟨L.symm (e y), by simpa using ⟨e.map_source hy, (heZ y hy).1 hyZ⟩,
      by simpa using e.left_inv hy⟩
  · have h1 : L ⁻¹' (e.target ∩ {v | v.2 = 0}) ⊆
        range ((L.symm : _ →L[ℝ] E).comp (.inl ℝ _ ℂ)) := fun v hv =>
      ⟨(L v).1, by
        have h2 : L v = ((L v).1, 0) := Prod.ext rfl hv.2
        exact (congrArg L.symm h2).symm.trans (L.symm_apply_apply v)⟩
    have h2 := (dimH_mono h1).trans ((ContinuousLinearMap.lipschitz _).dimH_range_le)
    rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin] at h2
    have h3 : finrank ℝ E - finrank ℝ ℂ + 2 = finrank ℝ E := by
      rw [Complex.finrank_real_complex, Nat.sub_add_cancel hE]
    exact (add_le_add_left h2 2).trans_eq (by exact_mod_cast h3)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]

/-- **Surfaces without closed components.**  In a slab the points of the surface are joined with an
end in the surface, and the other points off the surface. -/
theorem exists_isPreconnected_of_isClosed {D : Set (ℝ × Y)}
    (hD : ∀ p, IsSubmanifoldAt (𝓘(ℝ, ℝ).prod (𝓡 3)) D p) {a b s s' : ℝ} (hs : s < a) (hab : a < b)
    (hs' : b < s') {L L' : Set Y} (hL : ∀ p : ℝ × Y, p.1 ≤ a → (p ∈ D ↔ p.2 ∈ L))
    (hL' : ∀ p : ℝ × Y, b ≤ p.1 → (p ∈ D ↔ p.2 ∈ L'))
    (h : ∀ A, IsClosed A → IsClosed ((D ∩ Icc a b ×ˢ univ) \ A) → A ⊆ D ∩ Ioo a b ×ˢ univ → A = ∅)
    {x : ℝ × Y} (hx : x.1 ∈ Ioo s s') {ε : ℝ} (hε : 0 < ε) :
    ∃ A ⊆ (Ioo s s' ×ˢ univ : Set (ℝ × Y)), IsPreconnected A ∧ x ∈ A ∧ (∀ y ∈ A, y ∈ D ↔ x ∈ D) ∧
      ((A ∩ {p | p.1 < s + ε}).Nonempty ∨ (A ∩ {p | s' - ε < p.1}).Nonempty) := by
  have hss : s < s' := hs.trans (hab.trans hs')
  by_cases hxD : x ∈ D
  · -- the lines before and after the surface
    have hleft {y : Y} {t : ℝ} (ht : s < t) (hta : t ≤ a) (hy : y ∈ L) :
        ∃ A ⊆ (Ioo s s' ×ˢ univ : Set (ℝ × Y)), IsPreconnected A ∧ (t, y) ∈ A ∧
          (∀ y ∈ A, y ∈ D) ∧ (A ∩ {p | p.1 < s + ε}).Nonempty := by
      refine ⟨(fun u => (u, y)) '' Ioc s t, ?_, isPreconnected_Ioc.image _
        (Continuous.prodMk_left y).continuousOn, ⟨t, ⟨ht, le_rfl⟩, rfl⟩, ?_, ?_⟩
      · rintro _ ⟨u, hu, rfl⟩
        exact ⟨⟨hu.1, hu.2.trans_lt (hta.trans_lt (hab.trans hs'))⟩, trivial⟩
      · rintro _ ⟨u, hu, rfl⟩
        exact (hL (u, y) (hu.2.trans hta)).2 hy
      · obtain ⟨u, hu, hu'⟩ := exists_between (lt_min ht (lt_add_of_pos_right s hε))
        exact ⟨(u, y), ⟨u, ⟨hu, (hu'.trans_le (min_le_left _ _)).le⟩, rfl⟩,
          hu'.trans_le (min_le_right _ _)⟩
    have hright {y : Y} {t : ℝ} (ht : t < s') (htb : b ≤ t) (hy : y ∈ L') :
        ∃ A ⊆ (Ioo s s' ×ˢ univ : Set (ℝ × Y)), IsPreconnected A ∧ (t, y) ∈ A ∧
          (∀ y ∈ A, y ∈ D) ∧ (A ∩ {p | s' - ε < p.1}).Nonempty := by
      refine ⟨(fun u => (u, y)) '' Ico t s', ?_, isPreconnected_Ico.image _
        (Continuous.prodMk_left y).continuousOn, ⟨t, ⟨le_rfl, ht⟩, rfl⟩, ?_, ?_⟩
      · rintro _ ⟨u, hu, rfl⟩
        exact ⟨⟨(hs.trans (hab.trans_le htb)).trans_le hu.1, hu.2⟩, trivial⟩
      · rintro _ ⟨u, hu, rfl⟩
        exact (hL' (u, y) (htb.trans hu.1)).2 hy
      · obtain ⟨u, hu, hu'⟩ := exists_between (max_lt ht (sub_lt_self s' hε))
        exact ⟨(u, y), ⟨u, ⟨((le_max_left _ _).trans_lt hu).le, hu'⟩, rfl⟩,
          (le_max_right _ _).trans_lt hu⟩
    have hall {A : Set (ℝ × Y)} (hA : ∀ y ∈ A, y ∈ D) : ∀ y ∈ A, y ∈ D ↔ x ∈ D := fun y hy =>
      iff_of_true (hA y hy) hxD
    rcases le_total x.1 a with hxa | hxa
    · obtain ⟨A, h1, h2, h3, h4, h5⟩ := hleft hx.1 hxa ((hL x hxa).1 hxD)
      exact ⟨A, h1, h2, h3, hall h4, .inl h5⟩
    rcases le_total b x.1 with hxb | hxb
    · obtain ⟨A, h1, h2, h3, h4, h5⟩ := hright hx.2 hxb ((hL' x hxb).1 hxD)
      exact ⟨A, h1, h2, h3, hall h4, .inr h5⟩
    -- the component of the point in the compact part
    let K : Set (ℝ × Y) := D ∩ Icc a b ×ˢ univ
    have hK : IsCompact K := (isCompact_Icc.prod isCompact_univ).inter_left
      (isClosed_of_forall_isSubmanifoldAt hD)
    have hxK : x ∈ K := ⟨hxD, ⟨hxa, hxb⟩, trivial⟩
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    let C : Set K := connectedComponent ⟨x, hxK⟩
    obtain ⟨y, hyC, hy⟩ : (C ∩ {y | y.1.1 = a ∨ y.1.1 = b}).Nonempty := by
      by_contra! h0
      have hc : IsClosed {y : K | y.1.1 = a ∨ y.1.1 = b} :=
        (isClosed_eq (by fun_prop) continuous_const).union
          (isClosed_eq (by fun_prop) continuous_const)
      rw [inter_comm, show C = _ from connectedComponent_eq_iInter_isClopen _] at h0
      have : Nonempty {s : Set K // IsClopen s ∧ ⟨x, hxK⟩ ∈ s} := ⟨univ, isClopen_univ, trivial⟩
      obtain ⟨⟨U, hU, hxU⟩, hU'⟩ := hc.isCompact.elim_directed_family_closed _ (fun U => U.2.1.1) h0
        fun U V => ⟨⟨U.1 ∩ V.1, U.2.1.inter V.2.1, U.2.2, V.2.2⟩, inter_subset_left,
          inter_subset_right⟩
      refine notMem_empty x ((h (Subtype.val '' U) ?_ ?_ ?_).le ⟨_, hxU, rfl⟩)
      · exact hK.isClosed.isClosedMap_subtype_val _ hU.1
      · convert hK.isClosed.isClosedMap_subtype_val _ hU.compl.1 using 1
        rw [image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_val]
      · rintro _ ⟨z, hz, rfl⟩
        have h2 : ¬ (z.1.1 = a ∨ z.1.1 = b) := fun h2 => hU'.subset ⟨h2, hz⟩
        rw [not_or] at h2
        exact ⟨z.2.1, ⟨z.2.2.1.1.lt_of_ne' h2.1, z.2.2.1.2.lt_of_ne h2.2⟩, trivial⟩
    have hCs : Subtype.val '' C ⊆ Ioo s s' ×ˢ univ := by
      rintro _ ⟨z, -, rfl⟩
      exact ⟨⟨hs.trans_le z.2.2.1.1, z.2.2.1.2.trans_lt hs'⟩, trivial⟩
    have hCc : IsPreconnected (Subtype.val '' C) :=
      isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    have hCD : ∀ z ∈ Subtype.val '' C, z ∈ D := by
      rintro _ ⟨z, -, rfl⟩
      exact z.2.1
    have hxC : x ∈ Subtype.val '' C := ⟨⟨x, hxK⟩, mem_connectedComponent, rfl⟩
    have key {A : Set (ℝ × Y)} (h1 : A ⊆ Ioo s s' ×ˢ univ) (h2 : IsPreconnected A) (h3 : y.1 ∈ A)
        (h4 : ∀ z ∈ A, z ∈ D) : Subtype.val '' C ∪ A ⊆ Ioo s s' ×ˢ univ ∧
          IsPreconnected (Subtype.val '' C ∪ A) ∧ x ∈ Subtype.val '' C ∪ A ∧
            ∀ z ∈ Subtype.val '' C ∪ A, z ∈ D ↔ x ∈ D :=
      ⟨union_subset hCs h1, hCc.union y.1 ⟨y, hyC, rfl⟩ h3 h2, .inl hxC,
        hall fun z hz => hz.elim (hCD z) (h4 z)⟩
    rcases hy with hy | hy
    · obtain ⟨A, h1, h2, h3, h4, h5⟩ := hleft (hs.trans_eq hy.symm) hy.le ((hL y.1 hy.le).1 y.2.1)
      obtain ⟨h6, h7, h8, h9⟩ := key h1 h2 h3 h4
      exact ⟨_, h6, h7, h8, h9, .inl (h5.mono (inter_subset_inter_left _ subset_union_right))⟩
    · obtain ⟨A, h1, h2, h3, h4, h5⟩ := hright (hy.trans_lt hs') hy.ge ((hL' y.1 hy.ge).1 y.2.1)
      obtain ⟨h6, h7, h8, h9⟩ := key h1 h2 h3 h4
      exact ⟨_, h6, h7, h8, h9, .inr (h5.mono (inter_subset_inter_left _ subset_union_right))⟩
  · have hfin : 2 ≤ finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) := by
      rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin]
      norm_num
    have h1 := isSlight_of_forall_isSubmanifoldAt hfin hD
    refine ⟨Ioo s s' ×ˢ univ \ D, sdiff_subset, h1.isPreconnected_diff (isOpen_Ioo.prod isOpen_univ)
      (isPreconnected_Ioo.prod isPreconnected_univ), ⟨⟨hx, trivial⟩, hxD⟩,
        fun y hy => iff_of_false hy.2 hxD, .inl ?_⟩
    obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hss (lt_add_of_pos_right s hε))
    have ho : IsOpen (Ioo s (min s' (s + ε)) ×ˢ univ : Set (ℝ × Y)) := isOpen_Ioo.prod isOpen_univ
    obtain ⟨p, hp, hpD⟩ := h1.dense_compl.inter_open_nonempty _ ho ⟨(t, x.2), ⟨ht, ht'⟩, trivial⟩
    exact ⟨p, ⟨⟨⟨hp.1.1, hp.1.2.trans_le (min_le_left _ _)⟩, trivial⟩, hpD⟩,
      hp.1.2.trans_le (min_le_right _ _)⟩

end FurtherProofs.SingularCube
