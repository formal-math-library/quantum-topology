/-
A triangulation whose dual lies near a ribbon graph along the dual.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.ConeMove
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.NearDual
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Centre
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Shape

/-!
# Graphs near a ribbon graph along the dual

A ribbon graph that consists of all lines and points dual to a triangulation covers its dual lines
as far as the coupons.  So the tetrahedra can be moved until the barycentric dual lies near the
graph, and every other graph with ends at barycentres is carried near it.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_dual_near`: a triangulation with its dual near a graph.
* `FurtherTheorems.GeneralisedOrbifolds.exists_bordismEquiv_near`: a graph carried near the dual.
-/

open BordismB CategoryTheory DefectTQFT DefectTQFT.SpecialOrbifoldDatum DGGPR Filter Function
  MonoidalCategory FurtherNotions.DualGraph RibbonGraphB Set
open FieldTheoryResults.Orbifold.Dual hiding eq_of_mem_cellInterior face_injective
open scoped ContDiff Manifold Topology

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}

/-- The ribbons and coupons of `G` are all lines and points dual to `t`, in the coordinates of `t`
itself. -/
private structure IsPlaced (t : BordismTriangulation W τ τ')
    (G : CobordismGraph (S := S) (S' := S') W)
    (line : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
    (point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3) (r : ℝ) : Prop where
  size : r ∈ Ioo (0 : ℝ) (1 / 4)
  legs : ∀ c top, (G.diagram.graph.legs c top).map (fun b => line b.1) =
    (legFaces (t.sign (point c)) top).map (point c).face
  coupon : ∀ h c, ∀ q ∈ unitSquare,
    G.chart h (G.diagram.plaque c q) ∈ t.toTriangulation.simplex (point c).1 ∧
      cellCoord t.toTriangulation (point c) (G.chart h (G.diagram.plaque c q)) =
        rectangle r ((t.sign (point c) : ℤ) : ℝ) q
  strand : ∀ h ρ, ∀ u ∈ Icc (0 : ℝ) 1, G.diagram.strand ρ u ∈ openCube →
    ∃ (s : t.toTriangulation.Simplex 3) (i : Fin 4), s.face i = line ρ ∧
      G.chart h (G.diagram.strand ρ u) ∈ t.toTriangulation.simplex s.1 ∧
      ∃ y ∈ Icc 0 ((1 - 2 * r) / 4),
        cellCoord t.toTriangulation s (G.chart h (G.diagram.strand ρ u)) = dualLine (t.sign s) r i y

variable {t : BordismTriangulation W τ τ'} {G : CobordismGraph (S := S) (S' := S') W}
  {line : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3} {r : ℝ}

/-- The points on the line to a face of a tetrahedron, or beyond this face. -/
private def legOrBeyond (t : BordismTriangulation W τ τ') (r : ℝ) (s : t.toTriangulation.Simplex 3)
    (i : Fin 4) : Set W.carrier :=
  {x | side t s i x ≤ 0} ∪ {x | x ∈ t.toTriangulation.simplex s.1 ∧ side t s i x ≤ (1 - 2 * r) / 4 ∧
    cellCoord t.toTriangulation s x = dualLine (t.sign s) r i (side t s i x)}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
private theorem isClosed_legOrBeyond (s : t.toTriangulation.Simplex 3) (i : Fin 4) :
    IsClosed (legOrBeyond t r s i) :=
  (isClosed_le (continuous_side s i) continuous_const).union
    ((EulerVect.isClosed_simplex s.1).inter ((isClosed_le (continuous_side s i)
      continuous_const).inter (isClosed_eq (continuous_cellCoord s)
        ((contDiff_dualLine _ r i).continuous.comp (continuous_side s i)))))

/-- A ribbon runs on the line of its triangle. -/
private theorem IsPlaced.strand_mem (hG : IsPlaced t G line point r) (h : G.nhd.Nonempty)
    {ρ : Fin G.diagram.graph.ribbons} {s : t.toTriangulation.Simplex 3} {i : Fin 4}
    (hi : s.face i = line ρ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hc : G.diagram.strand ρ u ∈ openCube) :
    G.chart h (G.diagram.strand ρ u) ∈ legOrBeyond t r s i := by
  obtain ⟨s', i', hi', hs', y, hy, e⟩ := hG.strand h ρ u hu hc
  rcases eq_or_ne s s' with rfl | hne
  · obtain rfl := face_injective s (hi.trans hi'.symm)
    have hside : side t s i (G.chart h (G.diagram.strand ρ u)) = y := by
      have h1 := congrFun (bary_cellCoord hs') i
      rw [e, bary_dualLine] at h1
      exact (side_of_mem i hs').trans h1.symm
    exact Or.inr ⟨hs', by rw [hside]; exact hy.2, by rw [hside]; exact e⟩
  · refine Or.inl ?_
    show side t s i _ ≤ 0
    rw [side_of_ne hne (hi.trans hi'.symm) hs', neg_nonpos]
    exact (EulerVect.coords_mem_stdSimplex (T := t.toTriangulation) _).1 _

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A point of the boundary is not on the line to a face, or it is its end. -/
private theorem side_nonpos_of_boundary (hr : r ∈ Ioo (0 : ℝ) (1 / 4))
    {s : t.toTriangulation.Simplex 3} {i : Fin 4} {x : W.carrier} (hx : x ∈ legOrBeyond t r s i)
    (hb : (𝓡∂ (2 + 1)).IsBoundaryPoint x) : side t s i x ≤ 0 := by
  refine hx.elim id fun ⟨hs, hm, e⟩ => not_lt.1 fun h0 => ?_
  refine (𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint x |>.1
    (cellInterior_subset_interior t.isOfClass s fun j => ?_) hb
  have h1 := congrFun (bary_cellCoord hs) j
  rw [e] at h1
  rw [← h1]
  have h2 : IsOnLeg (t.sign s) r i (bary (dualLine (t.sign s) r i (side t s i x))) :=
    ⟨by rw [bary_dualLine]; exact ⟨h0.le, hm⟩, by rw [bary_dualLine]⟩
  rcases eq_or_ne j i with rfl | hj
  · rwa [bary_dualLine]
  · exact h2.pos hr hj

/-- A coupon lies inside its tetrahedron. -/
private theorem rectangle_mem (hr : r ∈ Ioo (0 : ℝ) (1 / 4)) (ε : ℤˣ) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) : rectangle r ((ε : ℤ) : ℝ) q ∈ openCell := fun j => by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  have := mul_nonneg hr.1.le h1
  have := mul_nonneg hr.1.le (sub_nonneg.2 h2)
  have := mul_nonneg hr.1.le h3
  have := mul_nonneg hr.1.le (sub_nonneg.2 h4)
  have := hr.2
  rw [bary_rectangle]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases j <;> simp <;> linarith

private theorem IsPlaced.plaque_mem (hG : IsPlaced t G line point r) (h : G.nhd.Nonempty)
    (c : Fin G.diagram.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    G.chart h (G.diagram.plaque c q) ∈ cellInterior (point c) := fun j => by
  obtain ⟨hs, e⟩ := hG.coupon h c q hq
  have h1 := congrFun (bary_cellCoord hs) j
  rw [e] at h1
  rw [← h1]
  exact rectangle_mem hG.size _ hq j

/-- A ribbon has only one end at a coupon. -/
private theorem IsPlaced.not_leg (hG : IsPlaced t G line point r) {ρ : Fin G.diagram.graph.ribbons}
    {c : Fin G.diagram.graph.coupons} {e top top' : Bool}
    (hl : (ρ, e) ∈ G.diagram.graph.legs c top) : (ρ, !e) ∉ G.diagram.graph.legs c top' := by
  intro hl'
  have hmem : ∀ {b top}, b ∈ G.diagram.graph.legs c top →
      ∃ i ∈ legFaces (t.sign (point c)) top, (point c).face i = line b.1 := fun {b top} hb =>
    List.mem_map.1 (hG.legs c top ▸ List.mem_map.2 ⟨b, hb, rfl⟩)
  obtain ⟨i, hi, hiρ⟩ := hmem hl
  obtain ⟨j, hj, hjρ⟩ := hmem hl'
  obtain rfl := face_injective _ (hiρ.trans hjρ.symm)
  obtain rfl : top = top' := by
    revert hi hj
    rcases Int.units_eq_one_or (t.sign (point c)) with h | h <;> rw [h] <;> fin_cases i <;>
      cases top <;> cases top' <;> simp [legFaces]
  have hnd : ((G.diagram.graph.legs c top).map fun b => line b.1).Nodup := by
    rw [hG.legs]
    refine List.Nodup.map (face_injective _) ?_
    rcases Int.units_eq_one_or (t.sign (point c)) with h | h <;> rw [h] <;> cases top <;>
      simp [legFaces]
  simpa using List.inj_on_of_nodup_map hnd hl hl' rfl

/-- A ribbon that leaves the coupon of a tetrahedron reaches the face. -/
private theorem IsPlaced.exists_side_lt (hG : IsPlaced t G line point r) (h : G.nhd.Nonempty)
    {ρ : Fin G.diagram.graph.ribbons} {s : t.toTriangulation.Simplex 3} {i : Fin 4}
    (hi : s.face i = line ρ) {e top : Bool}
    (hl : (ρ, e) ∈ G.diagram.graph.legs (point.symm s) top) {y : ℝ} (hy : 0 < y) :
    ∃ u ∈ Icc (0 : ℝ) 1, G.diagram.strand ρ u ∈ openCube ∧
      side t s i (G.chart h (G.diagram.strand ρ u)) < y := by
  have hann : G.diagram.graph.annular ρ = false := by
    by_contra hann
    exact G.diagram.graph.annular_not_leg ρ e _ top (by simpa using hann) hl
  have hJ : level (!e) ∈ Icc (0 : ℝ) 1 := level_mem_Icc _
  by_cases hfree : G.diagram.graph.IsFree (ρ, !e)
  · -- the other end is on the boundary
    have : (𝓝[≠] (level !e) ⊓ 𝓟 (Icc (0 : ℝ) 1)).NeBot :=
      uniqueDiffWithinAt_iff_accPt.1 (uniqueDiffOn_Icc zero_lt_one _ hJ)
    set l := Ultrafilter.of (𝓝[≠] (level !e) ⊓ 𝓟 (Icc (0 : ℝ) 1))
    have hl0 : (l : Filter ℝ) ≤ 𝓝[≠] (level !e) ⊓ 𝓟 (Icc (0 : ℝ) 1) := Ultrafilter.of_le _
    have hJl : ∀ᶠ u in (l : Filter ℝ), u ∈ Icc (0 : ℝ) 1 ∧ G.diagram.strand ρ u ∈ openCube := by
      filter_upwards [hl0 (mem_inf_of_right (mem_principal_self _)),
        hl0 (mem_inf_of_left self_mem_nhdsWithin)] with u hu hne
      refine ⟨hu, G.diagram.strand_mem_openCube ρ u hu fun e' he' h' => ?_⟩
      obtain rfl | rfl : e' = e ∨ e' = !e := by cases e <;> cases e' <;> simp
      exacts [he'.2 _ _ hl, hne h']
    obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds'
      (l.map fun u => G.chart h (G.diagram.strand ρ u)) univ_mem
    have hx : Tendsto (fun u => G.chart h (G.diagram.strand ρ u)) l (𝓝 x) := hx
    have hb : x ∈ (𝓡∂ (2 + 1)).boundary W.carrier := by
      rw [← W.range_boundaryMap]
      obtain ⟨top', a, ha, -, -, hend, -⟩ := G.diagram.free_end _ hfree
      have hlq : map (G.diagram.strand ρ) l ≤ 𝓝 (a.1.1, a.1.2, level top') := by
        rw [← hend]
        exact (G.diagram.strand_contDiff ρ).continuous.continuousAt.tendsto.mono_left
          (hl0.trans (inf_le_left.trans nhdsWithin_le_nhds))
      have hlD : map (G.diagram.strand ρ) l ≤ 𝓟 (G.diagram.support ∩ openCube) :=
        le_principal_iff.2 (hJl.mono fun u hu => ⟨Or.inl (mem_iUnion.2 ⟨ρ, u, hu.1, rfl⟩), hu.2⟩)
      cases top'
      · obtain ⟨p, hp, _, hend⟩ := G.bottom_end a ha
        have e : x = W.inEnd p.pt := hend.eq_of_tendsto
          W.isLocalDiffeomorph_inCollar.contMDiff.continuous W.injective_inCollar G.diagram ha hlq
          hlD hx
        exact ⟨Sum.inl p.pt, e.symm⟩
      · obtain ⟨p, hp, _, hend⟩ := G.top_end a ha
        have e : x = W.outEnd p.pt := hend.eq_of_tendsto
          W.isLocalDiffeomorph_outCollar.contMDiff.continuous W.injective_outCollar G.diagram ha hlq
          hlD hx
        exact ⟨Sum.inr p.pt, e.symm⟩
    have h0 : side t s i x ≤ 0 := side_nonpos_of_boundary hG.size
      ((isClosed_legOrBeyond s i).mem_of_tendsto hx
        (hJl.mono fun u hu => hG.strand_mem h hi hu.1 hu.2)) hb
    obtain ⟨u, hu, huy⟩ := (hJl.and ((((continuous_side s i).tendsto x).comp hx).eventually_lt_const
      (h0.trans_lt hy))).exists
    exact ⟨u, hu.1, hu.2, huy⟩
  -- the other end is at another tetrahedron
  obtain ⟨c', top', hl'⟩ : ∃ c top, (ρ, !e) ∈ G.diagram.graph.legs c top := by
    by_contra hn
    push Not at hn
    exact hfree ⟨hann, hn⟩
  obtain ⟨x, hx, hleg⟩ := G.diagram.exists_isLegAt hl'
  have hq : (x, level top') ∈ unitSquare := ⟨Ioo_subset_Icc_self hx, level_mem_Icc top'⟩
  have hep : G.diagram.strand ρ (level !e) = G.diagram.plaque c' (x, level top') := hleg.1
  have hec : G.diagram.strand ρ (level !e) ∈ openCube := hep ▸ G.diagram.plaque_mem_openCube _ _ hq
  refine ⟨_, hJ, hec, (hG.strand_mem h hi hJ hec).elim (fun h0 => lt_of_le_of_lt h0 hy) ?_⟩
  rintro ⟨hs, -⟩
  obtain rfl := eq_of_mem_cellInterior (hG.plaque_mem h c' hq) (hep ▸ hs)
  rw [Equiv.symm_apply_apply] at hl
  exact absurd hl' (hG.not_leg hl)

/-- **The graph covers the lines** from the coupons to the faces. -/
private theorem IsPlaced.dualLine_mem_support (hG : IsPlaced t G line point r)
    (s : t.toTriangulation.Simplex 3) (i : Fin 4) {y : ℝ} (hy : y ∈ Icc 0 ((1 - 2 * r) / 4)) :
    cellPoint t.toTriangulation s (dualLine (t.sign s) r i y) ∈ G.support := by
  have hm : 0 < (1 - 2 * r) / 4 := by linarith [hG.size.2]
  -- the end on the face is a limit
  suffices key : ∀ y ∈ Ioc 0 ((1 - 2 * r) / 4),
      cellPoint t.toTriangulation s (dualLine (t.sign s) r i y) ∈ G.support by
    rw [← closure_Ioc hm.ne] at hy
    have h1 : ContinuousOn (fun y => cellPoint t.toTriangulation s (dualLine (t.sign s) r i y))
        (closure (Ioc 0 ((1 - 2 * r) / 4))) := by
      rw [closure_Ioc hm.ne]
      exact (contMDiffOn_cellPoint t.isOfClass s).1.continuousOn.comp
        (contDiff_dualLine _ r i).continuous.continuousOn
        fun y hy => dualLine_mem_closedCell _ hG.size.1 hG.size.2 i hy
    exact closure_minimal (image_subset_iff.2 key) G.isClosed_support
      (h1.image_closure ⟨y, hy, rfl⟩)
  clear hy y
  intro y hy
  -- a ribbon leaves the coupon to the face
  obtain ⟨top, htop⟩ : ∃ top, i ∈ legFaces (t.sign s) top := by
    rcases Int.units_eq_one_or (t.sign s) with h | h <;> rw [h] <;> fin_cases i <;> decide
  obtain ⟨⟨ρ, e⟩, hl, hi⟩ := List.mem_map.1 (hG.legs (point.symm s) top ▸
    List.mem_map.2 ⟨i, by rwa [Equiv.apply_symm_apply], rfl⟩ :
      (point (point.symm s)).face i ∈
        (G.diagram.graph.legs (point.symm s) top).map fun b => line b.1)
  rw [Equiv.apply_symm_apply] at hi
  obtain ⟨x, hx, hleg⟩ := G.diagram.exists_isLegAt hl
  have hq : (x, level top) ∈ unitSquare := ⟨Ioo_subset_Icc_self hx, level_mem_Icc top⟩
  have hep : G.diagram.strand ρ (level e) = G.diagram.plaque (point.symm s) (x, level top) := hleg.1
  have he : level e ∈ Icc (0 : ℝ) 1 := level_mem_Icc e
  have hec : G.diagram.strand ρ (level e) ∈ openCube := hep ▸ G.diagram.plaque_mem_openCube _ _ hq
  have hnhd : ∀ u ∈ Icc (0 : ℝ) 1, G.diagram.strand ρ u ∈ openCube → G.diagram.strand ρ u ∈ G.nhd :=
    fun u hu hc => G.support_subset_nhd ⟨Or.inl (mem_iUnion.2 ⟨ρ, u, hu, rfl⟩), hc⟩
  have h : G.nhd.Nonempty := ⟨_, hnhd _ he hec⟩
  set f := fun u => side t s i (G.chart h (G.diagram.strand ρ u)) with hf
  -- it starts at the coupon
  have hfe : f (level e) = (1 - 2 * r) / 4 := by
    have h1 := hG.plaque_mem h (point.symm s) hq
    have h2 := (hG.coupon h (point.symm s) _ hq).2
    rw [Equiv.apply_symm_apply, ← hep] at h1 h2
    rcases hG.strand_mem h hi.symm he hec with h0 | ⟨hs, hm', e'⟩
    · rw [mem_ofPred_eq, side_of_mem i (cellInterior_subset s h1)] at h0
      exact absurd (h1 i) h0.not_gt
    · have h3 : IsOnLeg (t.sign s) r i (bary (dualLine (t.sign s) r i (f (level e)))) := by
        refine ⟨?_, by rw [bary_dualLine]⟩
        rw [bary_dualLine]
        exact ⟨((h1 i).trans_eq (side_of_mem i hs).symm).le, hm'⟩
      have h4 := (h3.eq_of_view_eq hG.size (sum_bary _) (sum_bary _)
        (x := 2 * r * (2 * x - 1)) (y := r * (2 * level top - 1)) ?_ ?_ rfl rfl).1
      · rwa [bary_dualLine] at h4
      · cases top <;> norm_num [level, abs_of_pos hG.size.1]
      · exact (congrArg (fun z => inCube (t.sign s) (bary z)) (e'.symm.trans h2)).trans
          (inCube_rectangle _ r _)
  -- and reaches the face
  obtain ⟨u, hu, huc, hfu⟩ := hG.exists_side_lt h hi.symm hl hy.1
  have hJ : ∀ v ∈ uIcc (level e) u, v ∈ Icc (0 : ℝ) 1 ∧ G.diagram.strand ρ v ∈ openCube :=
    fun v hv => by
      have hv' := ordConnected_Icc.uIcc_subset he hu hv
      refine ⟨hv', ?_⟩
      by_cases hvu : v = u
      · rwa [hvu]
      refine G.diagram.strand_mem_openCube ρ v hv' fun e' hfree hve => hvu ?_
      have hne : e' ≠ e := fun h => hfree.2 _ _ (h ▸ hl)
      cases e <;> cases e' <;> first | exact absurd rfl hne |
        (simp only [level, if_true, if_false, Bool.false_eq_true] at hve hv
         rw [mem_uIcc] at hv
         have := hu.1
         have := hu.2
         rcases hv with hv | hv <;> linarith [hv.1, hv.2])
  obtain ⟨v, hv, hfv⟩ := intermediate_value_uIcc (f := f) (fun v hv =>
    ((continuous_side s i).continuousAt.comp ((G.mdifferentiableAt_chart h (hnhd v (hJ v hv).1
      (hJ v hv).2)).continuousAt.comp
        (G.diagram.strand_contDiff ρ).continuous.continuousAt)).continuousWithinAt)
    (mem_uIcc.2 (Or.inr ⟨hfu.le, hy.2.trans_eq hfe.symm⟩))
  obtain ⟨hv, hvc⟩ := hJ v hv
  rcases hG.strand_mem h hi.symm hv hvc with h0 | ⟨hs, -, e'⟩
  · exact absurd (hfv.symm.trans_le h0) hy.1.not_ge
  · rw [← hfv, ← e', cellPoint_cellCoord hs]
    exact Or.inl (Or.inl (mem_iUnion.2 ⟨h, _, ⟨Or.inl (mem_iUnion.2 ⟨ρ, v, hv, rfl⟩), hvc⟩, rfl⟩))

/-- The graph covers the coupons. -/
private theorem IsPlaced.rectangle_mem_support (hG : IsPlaced t G line point r)
    (s : t.toTriangulation.Simplex 3) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    cellPoint t.toTriangulation s (rectangle r ((t.sign s : ℤ) : ℝ) q) ∈ G.support := by
  obtain ⟨c, rfl⟩ := point.surjective s
  have hc : G.diagram.plaque c q ∈ G.diagram.support ∩ openCube :=
    ⟨Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩), G.diagram.plaque_mem_openCube c q hq⟩
  have h : G.nhd.Nonempty := ⟨_, G.support_subset_nhd hc⟩
  obtain ⟨hs, e⟩ := hG.coupon h c q hq
  rw [← e, cellPoint_cellCoord hs]
  exact Or.inl (Or.inl (mem_iUnion.2 ⟨h, _, hc, rfl⟩))

private theorem cellCoord_eq_ofCube {M : Type} [TopologicalSpace M] {T : TriangulationB M}
    {s : T.Simplex 3} {x : M} (hx : x ∈ T.simplex s.1) {ε : ℤˣ} {p : ℝ × ℝ × ℝ}
    (e : inCube ε (fun j => coordinates T x (s.vertex j)) = p) : cellCoord T s x = ofCube ε p := by
  rw [← e, ← bary_cellCoord hx, ofCube_inCube]

variable (line point) in
private theorem exists_isPlaced (h : IsAlongDual t G line point) :
    ∃ (φ : _) (hφ : IsMove t φ) (r : ℝ), IsPlaced (moved t hφ) G line point r := by
  obtain ⟨φ, r, hT, hφ, hr, hlegs, hcoupon, hstrand⟩ := h
  refine ⟨φ, ⟨hT, hφ⟩, r, hr, fun c top => (hlegs c top).1.trans (List.filter_eq_self.2 fun F _ =>
    decide_eq_true (line.surjective F)), fun h c q hq => ?_, fun h ρ u hu hc => ?_⟩
  · obtain ⟨hs, e⟩ := hcoupon h c q hq
    exact ⟨hs, (cellCoord_eq_ofCube hs e).trans ((congrArg (ofCube _)
      (inCube_rectangle (t.sign (point c)) r q).symm).trans (ofCube_inCube _ _))⟩
  · obtain ⟨s, i, hi, hs, ⟨d, hd, e⟩, -⟩ := hstrand h ρ u hu hc
    exact ⟨s, i, hi, hs, (1 - d) / 4, ⟨by linarith [hd.2], by linarith [hd.1]⟩,
      (cellCoord_eq_ofCube hs e).trans (congrArg (fun a => ofCube (t.sign s) (legCurve r _ a))
        (by ring : d = 1 - 4 * ((1 - d) / 4)))⟩

/-- The three greatest coordinates of a point of a tetrahedron are those of a face. -/
private theorem exists_face_of_max {M : Type} [TopologicalSpace M] {T : TriangulationB M} {x : M}
    {σ : Finset (Fin T.numVertices)} (hσ : σ.card = 3)
    (hmax : ∀ v ∈ σ, ∀ w, coordinates T x w ≤ coordinates T x v) {s : T.Simplex 3}
    (hs : x ∈ T.simplex s.1) : ∃ i, bary (cellCoord T s x) i ∈ Icc (0 : ℝ) (1 / 4) ∧
      ∀ j ≠ i, bary (cellCoord T s x) j = (1 - bary (cellCoord T s x) i) / 3 := by
  have h1 := sum_coordinates_eq_one hs
  have h0 : ∀ v, 0 ≤ coordinates T x v := (EulerVect.coords_mem_stdSimplex (T := T) x).1
  have hsub : σ ⊆ s.1 := fun v hv => by
    refine EulerVect.mem_simplex_iff_carrier_subset.1 hs (EulerVect.mem_carrier.2 fun hv0 => ?_)
    have h2 : ∀ w, coordinates T x w = 0 := fun w => le_antisymm ((hmax v hv w).trans hv0.le) (h0 w)
    simp [h2] at h1
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, s.1 \ σ = {v₀} := Finset.card_eq_one.1 (by
    rw [Finset.card_sdiff_of_subset hsub, hσ, s.2.2])
  obtain ⟨i, rfl⟩ : v₀ ∈ Set.range s.vertex := by
    show v₀ ∈ Set.range (s.1.orderEmbOfFin s.2.2)
    rw [Finset.range_orderEmbOfFin]
    exact (Finset.mem_sdiff.1 (hv₀ ▸ Finset.mem_singleton_self v₀)).1
  have hmem : ∀ j ≠ i, s.vertex j ∈ σ := fun j hj => by
    by_contra hn
    have h2 : s.vertex j ∈ s.1 \ σ := Finset.mem_sdiff.2 ⟨Finset.orderEmbOfFin_mem _ _ _, hn⟩
    rw [hv₀, Finset.mem_singleton] at h2
    exact hj (s.vertex.injective h2)
  have h3 : ∀ j ≠ i, coordinates T x (s.vertex j) = (1 - coordinates T x (s.vertex i)) / 3 :=
    fun j hj => by
      rw [Fin.sum_univ_succAbove _ i, Finset.sum_congr rfl fun k _ => le_antisymm
        (hmax _ (hmem j hj) (s.vertex (i.succAbove k)))
        (hmax _ (hmem _ (Fin.succAbove_ne i k)) (s.vertex j))] at h1
      simp at h1
      linarith
  obtain ⟨j, hj⟩ := exists_ne i
  rw [bary_cellCoord hs]
  refine ⟨i, ⟨h0 _, ?_⟩, h3⟩
  have := hmax _ (hmem j hj) (s.vertex i)
  have := h3 j hj
  linarith

variable (line point) in
/-- **A triangulation with its dual near the graph.**  When all lines and points dual to a
triangulation are the ribbons and coupons of a graph, the barycentric dual of another triangulation
lies in a given neighbourhood of the graph. -/
theorem exists_dual_near (h : IsAlongDual t G line point) {U : Set W.carrier} (hU : IsOpen U)
    (hG : G.support ⊆ U) :
    ∃ t' : BordismTriangulation W τ τ', ∀ (x : W.carrier)
      (s : Finset (Fin t'.toTriangulation.numVertices)), s.card = 3 →
      (∀ v ∈ s, ∀ w, coordinates t'.toTriangulation x w ≤ coordinates t'.toTriangulation x v) →
        x ∈ U := by
  obtain ⟨φ, hφ, r, hr⟩ := exists_isPlaced line point h
  choose O hO hOU using fun s =>
    continuousOn_iff'.1 (contMDiffOn_cellPoint hφ.1 s).1.continuousOn U hU
  have hmem : ∀ s z, z ∈ closedCell → (z ∈ O s ↔ cellPoint _ s z ∈ U) := fun s z hz => by
    have h1 := Set.ext_iff.1 (hOU s) z
    simp only [mem_inter_iff, mem_preimage, hz, and_true] at h1
    exact h1.symm
  choose e he heO using fun s : t.toTriangulation.Simplex 3 =>
    exists_isCellMove_cone (t.sign s) hr.size.1 hr.size.2 (hO s)
      (fun q hq => (hmem s _ (openCell_subset (rectangle_mem hr.size _ hq))).2
        (hG (hr.rectangle_mem_support s hq)))
      fun i y hy => (hmem s _ (dualLine_mem_closedCell _ hr.size.1 hr.size.2 i hy)).2
        (hG (hr.dualLine_mem_support s i hy))
  obtain ⟨φ', hφ', hcell⟩ := hφ.exists_cellPoint he
  refine ⟨moved t hφ', fun x σ hσ hmax => ?_⟩
  -- the point is on the segment from the centre of a tetrahedron to that of a face
  obtain ⟨s, hs⟩ := exists_mem_simplex (moved t hφ').toTriangulation x
  obtain ⟨i, hi, hi'⟩ := exists_face_of_max hσ hmax hs
  have hz := cellCoord_mem hs
  rw [← cellPoint_cellCoord hs]
  exact (hcell s _ hz).symm ▸ (hmem s _ ((he s).bijOn.mapsTo hz)).1 (heO s i _ hi hi')

/-- **A graph is carried near the dual of a triangulation**, when its marked points are barycentres
of triangles. -/
theorem exists_bordismEquiv_near (t : BordismTriangulation W τ τ')
    (G : CobordismGraph (S := S) (S' := S') W)
    (hin : ∀ p ∈ S.marks, ∃ s, p.pt = triangleLine (T := τ.toTriangulation) s 0)
    (hout : ∀ p ∈ S'.marks, ∃ s, p.pt = triangleLine (T := τ'.toTriangulation) s 0)
    {U : Set W.carrier} (hU : IsOpen U) (hdual : ∀ (x : W.carrier)
      (s : Finset (Fin t.toTriangulation.numVertices)), s.card = 3 →
      (∀ v ∈ s, ∀ w, coordinates t.toTriangulation x w ≤ coordinates t.toTriangulation x v) →
        x ∈ U) :
    ∃ (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier) (hψ : CGP.IsBordismEquiv W W ψ),
      (G.map ψ hψ).support ⊆ U := by
  obtain ⟨ψ, hψ, h⟩ := exists_bordismEquiv_off_edges t G hin hout
  obtain ⟨ψ', hψ', h'⟩ := exists_isBordismEquiv_near_dual t.isOfClass
    (G.map ψ hψ).isClosed_support.isCompact (fun x hx => (h x hx).1) (fun x hx => (h x hx).2) hU
    hdual
  refine ⟨ψ.trans ψ', hψ.trans hψ', ?_⟩
  rw [G.support_map]
  rintro _ ⟨x, hx, rfl⟩
  refine h' _ ?_
  rw [G.support_map]
  exact ⟨x, hx, rfl⟩

end FurtherTheorems.GeneralisedOrbifolds

end
