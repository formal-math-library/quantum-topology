/-
The system of places of a forest clasper without leaves.
-/
import Canon.Lemmas.Clasper.EdgeIncidence
import Canon.Lemmas.Links2.Proofs.Clasper.PlaceForest

/-!
# The system of places of a forest clasper

Every official forest clasper without leaves has a system of places
(`Clasper.TreeSurgery.PlaceSystem`), which the proofs use for surgery.  The converse is in
`Canon.Lemmas.Links2.Proofs.Clasper.PlaceForest`.

## Main results

* `Published2.Links.PlaceSystem.exists_bridge_forest`: every edge of a forest clasper is a bridge.
* `Published2.Links.PlaceSystem.exists_placeSystem`: the system of places.
-/

open Clasper Clasper.TreeSurgery Set
open scoped Manifold ContDiff

namespace Published2.Links.PlaceSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- Every edge of a tree clasper is a bridge: some function of the constituents changes along it and
along no other edge. -/
theorem exists_bridge [T2Space M] {T : GraphClasper o γ} (hT : T.IsTree)
    {ends : Fin T.numLeaves ⊕ Fin T.numDiskLeaves ⊕ Fin T.numNodes × Fin 3 ≃ Fin T.numEdges × Bool}
    {twist : Fin T.numEdges → Bool}
    {χ : Fin T.numLeaves ⊕ Fin T.numDiskLeaves ⊕ Fin T.numNodes → ℝ × ℂ → M}
    (h : IsAtlas o γ T.leaf T.diskLeaf T.node T.edge ends twist χ) (e : Fin T.numEdges) :
    ∃ f : Fin T.numLeaves ⊕ Fin T.numDiskLeaves ⊕ Fin T.numNodes → ℝ,
      f (endConstituent (ends.symm (e, false))) ≠ f (endConstituent (ends.symm (e, true))) ∧
      ∀ e', e' ≠ e → f (endConstituent (ends.symm (e', false))) =
        f (endConstituent (ends.symm (e', true))) := by
  classical
  have hsc : SimplyConnectedSpace ↥((⋃ v, T.node v) ∪ ⋃ e, T.edge e) := hT.2
  let R := Relation.EqvGen fun i j =>
    (cutPiece χ T.node ends e i ∩ cutPiece χ T.node ends e j).Nonempty
  refine ⟨fun c => if R (cutPieceIndex c) (Sum.inl (ends.symm (e, false))) then 0 else 1, ?_,
    fun e' he' => if_congr ⟨fun h1 => ?_, fun h1 => ?_⟩ rfl rfl⟩
  · have h1 : R (cutPieceIndex (endConstituent (ends.symm (e, false))))
        (Sum.inl (ends.symm (e, false))) := h.eqvGen_cutPieceIndex e _
    have h2 : ¬ R (cutPieceIndex (endConstituent (ends.symm (e, true))))
        (Sum.inl (ends.symm (e, false))) := fun h2 =>
      h.not_eqvGen_cutPiece e (h2.symm.trans _ _ _ (h.eqvGen_cutPieceIndex e _))
    simp [h1, h2]
  · exact ((h.eqvGen_cutPieceIndex e _).trans _ _ _
      (((h.eqvGen_cutPiece_of_ne he').symm).trans _ _ _
        ((h.eqvGen_cutPieceIndex e _).symm))).trans _ _ _ h1
  · exact ((h.eqvGen_cutPieceIndex e _).trans _ _ _ ((h.eqvGen_cutPiece_of_ne he').trans _ _ _
      ((h.eqvGen_cutPieceIndex e _).symm))).trans _ _ _ h1

/-- The constituents of a graph clasper: the leaves, the disk-leaves and the nodes. -/
def piece (G : GraphClasper o γ) : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → Set M :=
  Sum.elim G.leaf (Sum.elim G.diskLeaf G.node)

/-- A constituent has a point. -/
theorem piece_nonempty (G : GraphClasper o γ) (c) : (piece G c).Nonempty := by
  rcases c with c | c | c
  exacts [G.leaf_nonempty c, G.diskLeaf_nonempty c, G.node_nonempty c]

/-- A constituent is part of the surface. -/
theorem piece_subset_carrier (G : GraphClasper o γ) (c) : piece G c ⊆ G.carrier := by
  rcases c with c | c | c
  exacts [G.leaf_subset_carrier c, G.diskLeaf_subset_carrier c, G.node_subset_carrier c]

/-- Different constituents are different sets. -/
theorem piece_injective (G : GraphClasper o γ) : Function.Injective (piece G) := by
  intro c c' hc
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  by_contra hne
  have h1 := h.disjoint_constituent hne
  rw [← h.constituent_eq, ← h.constituent_eq] at h1
  obtain ⟨x, hx⟩ := piece_nonempty G c
  exact disjoint_left.1 h1 hx (hc.subset hx)

/-- Different edges are different sets. -/
theorem edge_injective (G : GraphClasper o γ) : Function.Injective G.edge := by
  intro e e' he
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  by_contra hne
  have h6 := h.2.2.2.2.2.1 (ends.symm (e, false))
  rw [Equiv.apply_symm_apply] at h6
  refine h.band_notMem_edge (ends.symm (e, false)) two_mem_stdBand (e' := e')
    (by rw [Equiv.apply_symm_apply]; exact fun h => hne h.symm) ?_
  rw [← he, h6]
  exact mem_image_of_mem _ (mem_image_of_mem _ two_mem_stdBand)

/-- The constituents of a forest clasper are those of its components. -/
theorem range_piece (F : ForestClasper o γ) :
    range (piece F.toGraphClasper) = ⋃ i, range (piece (F.tree i).toGraphClasper) := by
  simp only [piece, Sum.elim_range, F.range_leaf, F.range_diskLeaf, F.range_node,
    iUnion_union_distrib]

/-- Every edge of a forest clasper is a bridge: some function of the constituents changes along it
and along no other edge. -/
theorem exists_bridge_forest [T2Space M] (F : ForestClasper o γ)
    {ends : Fin F.numLeaves ⊕ Fin F.numDiskLeaves ⊕ Fin F.numNodes × Fin 3 ≃ Fin F.numEdges × Bool}
    {twist : Fin F.numEdges → Bool}
    {χ : Fin F.numLeaves ⊕ Fin F.numDiskLeaves ⊕ Fin F.numNodes → ℝ × ℂ → M}
    (h : IsAtlas o γ F.leaf F.diskLeaf F.node F.edge ends twist χ) (e : Fin F.numEdges) :
    ∃ f : Fin F.numLeaves ⊕ Fin F.numDiskLeaves ⊕ Fin F.numNodes → ℝ,
      f (endConstituent (ends.symm (e, false))) ≠ f (endConstituent (ends.symm (e, true))) ∧
      ∀ e', e' ≠ e → f (endConstituent (ends.symm (e', false))) =
        f (endConstituent (ends.symm (e', true))) := by
  classical
  -- an edge and the constituents at its ends belong to one component
  have hpiece : ∀ e₁ : Fin F.numEdges, ∃ (j : Fin F.numTrees) (e₁' : Fin (F.tree j).numEdges),
      (F.tree j).edge e₁' = F.edge e₁ := fun e₁ => by
    obtain ⟨j, e₁', h1⟩ := mem_iUnion.1 (F.range_edge.subset (mem_range_self e₁))
    exact ⟨j, e₁', h1⟩
  have hend : ∀ (e₁ : Fin F.numEdges) (j : Fin F.numTrees) (e₁' : Fin (F.tree j).numEdges),
      (F.tree j).edge e₁' = F.edge e₁ → ∀ b, ∃ c', piece (F.tree j).toGraphClasper c' =
        piece F.toGraphClasper (endConstituent (ends.symm (e₁, b))) := by
    intro e₁ j e₁' h1 b
    obtain ⟨k, c', hc'⟩ := mem_iUnion.1 ((range_piece F).subset
      (mem_range_self (endConstituent (ends.symm (e₁, b)))))
    obtain ⟨x, hx, hx'⟩ := (h.edge_inter_nonempty_iff_exists e₁ _).2 ⟨b, rfl⟩
    have hkj : k = j := by
      by_contra hne
      refine disjoint_left.1 (F.pairwise_disjoint hne)
        (piece_subset_carrier _ c' (hc'.symm.subset hx')) ?_
      exact Or.inr (mem_iUnion.2 ⟨e₁', h1.symm.subset hx⟩)
    subst hkj
    exact ⟨c', hc'⟩
  obtain ⟨i, e', he'⟩ := hpiece e
  obtain ⟨ends', twist', χ', h'⟩ := (F.tree i).exists_atlas'
  obtain ⟨g, hg, hg'⟩ := exists_bridge (F.tree i).isTree h' e'
  let f : Fin F.numLeaves ⊕ Fin F.numDiskLeaves ⊕ Fin F.numNodes → ℝ := fun c =>
    if hc : ∃ c', piece (F.tree i).toGraphClasper c' = piece F.toGraphClasper c then g hc.choose
    else 0
  have hf : ∀ c c', piece (F.tree i).toGraphClasper c' = piece F.toGraphClasper c → f c = g c' :=
    fun c c' hc => by
      have hex : ∃ c', piece (F.tree i).toGraphClasper c' = piece F.toGraphClasper c := ⟨c', hc⟩
      have h1 : hex.choose = c' := piece_injective _ (hex.choose_spec.trans hc.symm)
      simp only [f, dif_pos hex, h1]
  -- the constituents at the ends of an edge of the component are those of its own atlas
  have hends : ∀ (e₁ : Fin F.numEdges) (e₁' : Fin (F.tree i).numEdges),
      (F.tree i).edge e₁' = F.edge e₁ → ∀ b c', piece (F.tree i).toGraphClasper c' =
        piece F.toGraphClasper (endConstituent (ends.symm (e₁, b))) →
        ∃ b', endConstituent (ends'.symm (e₁', b')) = c' := by
    intro e₁ e₁' h1 b c' hc'
    refine (h'.edge_inter_nonempty_iff_exists e₁' c').1 ?_
    obtain ⟨x, hx, hx'⟩ := (h.edge_inter_nonempty_iff_exists e₁ _).2 ⟨b, rfl⟩
    exact ⟨x, h1.symm.subset hx, hc'.symm.subset hx'⟩
  refine ⟨f, ?_, fun e₁ he₁ => ?_⟩
  · obtain ⟨c₀, hc₀⟩ := hend e i e' he' false
    obtain ⟨c₁, hc₁⟩ := hend e i e' he' true
    rw [hf _ _ hc₀, hf _ _ hc₁]
    obtain ⟨b₀, rfl⟩ := hends e e' he' false c₀ hc₀
    obtain ⟨b₁, rfl⟩ := hends e e' he' true c₁ hc₁
    by_cases hb : b₁ = b₀
    · subst hb
      exfalso
      have hloop := piece_injective _ (hc₀.symm.trans hc₁)
      obtain ⟨d, hd⟩ := (range_piece F).symm.subset
        (mem_iUnion.2 ⟨i, mem_range_self (endConstituent (ends'.symm (e', !b₁)))⟩)
      obtain ⟨x, hx, hx'⟩ := (h'.edge_inter_nonempty_iff_exists e' _).2 ⟨!b₁, rfl⟩
      obtain ⟨b, hb⟩ := (h.edge_inter_nonempty_iff_exists e d).1
        ⟨x, he'.subset hx, hd.symm.subset hx'⟩
      have hd' : endConstituent (ends.symm (e, false)) = d := by
        cases b
        exacts [hb, hloop.trans hb]
      have h3 := piece_injective _ (hc₀.trans ((congrArg _ hd').trans hd))
      revert h3
      cases b₁
      exacts [fun h3 => hg (congrArg g h3), fun h3 => hg (congrArg g h3.symm)]
    · revert hb
      cases b₀ <;> cases b₁
      exacts [fun hb => absurd rfl hb, fun _ => hg, fun _ => hg.symm, fun hb => absurd rfl hb]
  · obtain ⟨j, e₁', he₁'⟩ := hpiece e₁
    obtain ⟨c₀, hc₀⟩ := hend e₁ j e₁' he₁' false
    obtain ⟨c₁, hc₁⟩ := hend e₁ j e₁' he₁' true
    by_cases hij : j = i
    · subst hij
      rw [hf _ _ hc₀, hf _ _ hc₁]
      have hne : e₁' ≠ e' := fun h1 => he₁ (edge_injective _ (he₁'.symm.trans (h1 ▸ he')))
      obtain ⟨b₀, rfl⟩ := hends e₁ e₁' he₁' false c₀ hc₀
      obtain ⟨b₁, rfl⟩ := hends e₁ e₁' he₁' true c₁ hc₁
      have := hg' e₁' hne
      cases b₀ <;> cases b₁
      exacts [rfl, this, this.symm, rfl]
    · have h0 : ∀ b c', piece (F.tree j).toGraphClasper c' =
          piece F.toGraphClasper (endConstituent (ends.symm (e₁, b))) →
          f (endConstituent (ends.symm (e₁, b))) = 0 := fun b c' hc' => by
        refine dif_neg fun ⟨c'', hc''⟩ => ?_
        obtain ⟨x, hx⟩ := piece_nonempty _ c'
        exact disjoint_left.1 (F.pairwise_disjoint hij) (piece_subset_carrier _ _ hx)
          (piece_subset_carrier _ _ ((hc'.trans hc''.symm).subset hx))
      rw [h0 _ _ hc₀, h0 _ _ hc₁]

/-- **The places of a forest clasper.**  A forest clasper without leaves, in a Hausdorff 3-manifold,
has a finite system of places, with one or three places at each constituent. -/
theorem exists_placeSystem [T2Space M] (F : ForestClasper o γ) (hl : F.numLeaves = 0) :
    ∃ (ι V : Type) (_ : Finite ι) (S : PlaceSystem o ι V),
      (∀ x y, S.con x = S.con y → x ≠ y → ∀ k, ∃ z, S.con z = S.con x ∧ S.slot z = k) ∧
        IsClasper S F.toGraphClasper := by
  obtain ⟨ends, twist, χ, h⟩ := F.exists_atlas'
  let par : Fin F.numLeaves ⊕ Fin F.numDiskLeaves ⊕ Fin F.numNodes × Fin 3 →
      Fin F.numLeaves ⊕ Fin F.numDiskLeaves ⊕ Fin F.numNodes × Fin 3 :=
    fun x => ends.symm ((ends x).1, !(ends x).2)
  have hpar : ∀ x, (ends (par x)).1 = (ends x).1 ∧ par x ≠ x := fun x => by
    refine ⟨by simp [par], fun e => ?_⟩
    have := congrArg (fun y => (ends y).2) e
    simp [par] at this
  have hparuniq : ∀ x y, x ≠ y → (ends x).1 = (ends y).1 → y = par x := fun x y hne he =>
    (eq_or_eq_of_ends_fst_eq (hpar x).2.symm (hpar x).1 he.symm).resolve_left fun e => hne e.symm
  have hD : IsOpen diskLeafDomain :=
    isOpen_chartDomain (nl := 0) (nd := 1) (nn := 0) (Sum.inr (Sum.inl 0))
  have hb : ∀ x, (ends.symm ((ends x).1, false) = x ∧ ends.symm ((ends x).1, true) = par x) ∨
      ends.symm ((ends x).1, true) = x ∧ ends.symm ((ends x).1, false) = par x := fun x => by
    have h1 : ends.symm ((ends x).1, (ends x).2) = x := by simp
    rcases hb : (ends x).2 with _ | _
    · exact Or.inl ⟨hb ▸ h1, by simp [par, hb]⟩
    · exact Or.inr ⟨hb ▸ h1, by simp [par, hb]⟩
  let S : PlaceSystem o (Fin F.numLeaves ⊕ Fin F.numDiskLeaves ⊕ Fin F.numNodes × Fin 3)
      (Fin F.numLeaves ⊕ Fin F.numDiskLeaves ⊕ Fin F.numNodes) :=
    { con := endConstituent
      slot := endSlot
      partner := par
      twist := fun x => twist (ends x).1
      chart := fun x p => χ (endConstituent x) (slotRot (endSlot x) p)
      partner_partner := fun x => by simp [par]
      twist_partner := fun x => by simp [par]
      eq_of_slot := fun x y h1 h2 => eq_of_endConstituent_eq_of_endSlot_eq h1 h2
      bridge := fun x => by
        obtain ⟨f, hf, hf'⟩ := exists_bridge_forest F h (ends x).1
        refine ⟨f, ?_, fun y hy hy' => ?_⟩
        · rcases hb x with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rwa [h1, h2] at hf
          · rw [h1, h2] at hf
            exact hf.symm
        · have h3 := hf' (ends y).1 fun e => hy' (hparuniq x y hy.symm e.symm)
          rcases hb y with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rwa [h1, h2] at h3
          · rw [h1, h2] at h3
            exact h3.symm
      contMDiffOn_chart := fun x =>
        (h.1 _).comp (contDiff_slotRot _).contMDiff.contMDiffOn
          fun p hp => slotRot_mem_chartDomain x hl hp
      preservesAt_chart := fun x p hp =>
        Manifold.Orientation.PreservesAt.comp (h.2.1 _ _ (slotRot_mem_chartDomain x hl hp)).2
          (preservesAt_slotRot _ p)
          (((h.1 _).contMDiffAt ((isOpen_chartDomain _).mem_nhds
            (slotRot_mem_chartDomain x hl hp))).mdifferentiableAt (by simp))
          ((contDiff_slotRot _).contMDiff.mdifferentiableAt (by simp))
      chart_mem_interior := fun x p hp => (h.2.1 _ _ (slotRot_mem_chartDomain x hl hp)).1
      chart_eq_iff := fun x y p p' hp hp' => by
        refine (h.2.2.2.2.2.2.1 _ _ _ _ (slotRot_mem_chartDomain x hl hp)
          (slotRot_mem_chartDomain y hl hp')).trans (or_congr Iff.rfl ⟨?_, ?_⟩)
        · rintro ⟨a, b, hab, he, ha, hb, q, hq, e1, e2⟩
          obtain rfl := hparuniq a b hab he
          exact ⟨a, ha, hb, q, hq, e1, e2⟩
        · rintro ⟨z, ha, hb, q, hq, e1, e2⟩
          exact ⟨z, par z, (hpar z).2.symm, (hpar z).1.symm, ha, hb, q, hq, e1, e2⟩ }
  have hdl : ∀ d y, S.con y = Sum.inr (Sum.inl d) → y = Sum.inr (Sum.inl d) := by
    intro d y hy
    rcases y with l | d' | ⟨v, k⟩ <;> simp_all [S, endConstituent]
  have hnode : ∀ v k, ¬ S.IsFree univ (Sum.inr (Sum.inr (v, k))) := fun v k hf => by
    obtain ⟨k', hk'⟩ := exists_ne k
    exact hk' (by simpa using hf.2 (Sum.inr (Sum.inr (v, k'))) (mem_univ _) rfl)
  have hrot : ∀ k, slotRot k '' stdDisc = stdDisc := fun k => by
    refine Subset.antisymm (image_subset_iff.2 fun p hp => slotRot_mem_stdDisc k hp) fun p hp =>
      ⟨slotRot (-k) p, slotRot_mem_stdDisc _ hp, by rw [slotRot_add, add_neg_cancel, slotRot_zero]⟩
  have hdisc : ∀ x, S.chart x '' stdDisc = χ (endConstituent x) '' stdDisc := fun x => by
    conv_rhs => rw [← hrot (endSlot x), image_image]
  have hband : ∀ x, S.chart x '' stdBand = F.edge (ends x).1 := fun x => by
    rw [h.2.2.2.2.2.1 x, image_image]
  refine ⟨_, _, inferInstance, S, fun x y hxy hne k => ?_, hl, ?_, ?_, ?_⟩
  · rcases x with x | x | ⟨v, k'⟩
    · exact (hl ▸ x).elim0
    · exact absurd (hdl x y hxy.symm).symm hne
    · exact ⟨Sum.inr (Sum.inr (v, k)), rfl, rfl⟩
  · refine Subset.antisymm (range_subset_iff.2 fun d => ⟨Sum.inr (Sum.inl d),
      ⟨mem_univ _, fun y _ hy => hdl d y hy⟩, (hdisc _).trans (h.2.2.2.1 d).symm⟩) ?_
    rintro _ ⟨x | x | ⟨v, k⟩, hx, rfl⟩
    exacts [(hl ▸ x).elim0, ⟨x, (h.2.2.2.1 x).trans (hdisc (Sum.inr (Sum.inl x))).symm⟩,
      absurd hx (hnode v k)]
  · refine Subset.antisymm (range_subset_iff.2 fun v => ⟨Sum.inr (Sum.inr (v, 0)), hnode v 0,
      (hdisc _).trans (h.2.2.2.2.1 v).symm⟩) ?_
    rintro _ ⟨x | x | ⟨v, k⟩, hx, rfl⟩
    exacts [(hl ▸ x).elim0, absurd ⟨mem_univ _, fun y _ hy => hdl x y hy⟩ hx,
      ⟨v, (h.2.2.2.2.1 v).trans (hdisc (Sum.inr (Sum.inr (v, k)))).symm⟩]
  · refine Subset.antisymm (range_subset_iff.2 fun e => ⟨ends.symm (e, false), ?_⟩)
      (range_subset_iff.2 fun x => ⟨(ends x).1, ?_⟩)
    · exact (hband _).trans (by rw [Equiv.apply_symm_apply])
    · exact (hband x).symm

end Published2.Links.PlaceSystem
