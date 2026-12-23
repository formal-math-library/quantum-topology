/-
The place of the ribbons of a graph along the dual of a triangulation.
-/
import Canon.DefectTQFT.Orbifold.DualGraph.Ribbonisation
import Canon.Lemmas.DGGPR.Proofs.UprightCurve
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Shape

/-!
# The place of the ribbons of a graph along the dual of a triangulation

A ribbon along the line dual to a triangle is a framed curve which runs, its ends included, along
this line.  So it ends at a marked point dual to the triangle if the triangle is on the boundary.

## Main results

* `FurtherNotions.DualGraph.IsDrawn.exists_isOnLeg`: the curve is along the line, its ends included.
* `FurtherNotions.DualGraph.IsDrawn.isInPlace`: the curve is where a ribbon of a dual graph may run.
* `FurtherNotions.DualGraph.IsDrawn.runsInto`: the end at a free face.
-/

open BordismB CategoryTheory RibbonGraphB Set DefectTQFT FieldTheoryResults.Orbifold FieldTheoryResults.Orbifold.Dual
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherNotions.DualGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R R' : DGGPR.DecoratedSurface C} {W : BordismB R.surface R'.surface}
  {τ : OrderedTriangulation R.surface} {τ' : OrderedTriangulation R'.surface}
  {t : BordismTriangulation W τ τ'} {G : DGGPR.CobordismGraph (S := R) (S' := R') W}
  {line : Fin G.diagram.graph.ribbons → t.toTriangulation.Simplex 2}
  {point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3} {r : ℝ}
  {h : G.nhd.Nonempty} {ρ : Fin G.diagram.graph.ribbons} {θ : ℝ → ℝ}
  {A : ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier}

/-- **The curve of a ribbon is along the dual line**, its ends included. -/
theorem IsDrawn.exists_isOnLeg (hG : IsDrawn t G line point r) (hA : G.IsUprightCurve h ρ θ A)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : ∃ (s : t.toTriangulation.Simplex 3) (i : Fin 4),
      s.face i = line ρ ∧ (A u).1 ∈ t.toTriangulation.simplex s.1 ∧
        IsOnLeg (t.sign s) r i (tetraCoord t s (A u).1) := by
  -- the points of the line form a closed set
  set L : Set W.carrier := ⋃ (s : t.toTriangulation.Simplex 3) (i : Fin 4),
    {x | s.face i = line ρ ∧ x ∈ t.toTriangulation.simplex s.1 ∧
      IsOnLeg (t.sign s) r i (tetraCoord t s x)} with hL
  have hmem : ∀ x, x ∈ L ↔ ∃ (s : t.toTriangulation.Simplex 3) (i : Fin 4), s.face i = line ρ ∧
      x ∈ t.toTriangulation.simplex s.1 ∧ IsOnLeg (t.sign s) r i (tetraCoord t s x) := fun x => by
    simp only [hL, mem_iUnion, mem_ofPred_eq]
  have hclosed : IsClosed L := by
    refine isClosed_iUnion_of_finite fun s => isClosed_iUnion_of_finite fun i => ?_
    have hc : Continuous (tetraCoord t s) :=
      continuous_pi fun j => (continuous_apply (s.vertex j)).comp continuous_coordinates
    have hb : Continuous fun x => bary (dualLine (t.sign s) r i (tetraCoord t s x i)) :=
      continuous_bary.comp ((contDiff_dualLine _ r i).continuous.comp
        ((continuous_apply i).comp hc))
    have e : {x | s.face i = line ρ ∧ x ∈ t.toTriangulation.simplex s.1 ∧
        IsOnLeg (t.sign s) r i (tetraCoord t s x)} =
        {_x | s.face i = line ρ} ∩ (coordinates t.toTriangulation ⁻¹'
          AbstractSimplicialComplex.closedFace s.1 ∩
            ((fun x => tetraCoord t s x i) ⁻¹' Icc 0 ((1 - 2 * r) / 4) ∩
              {x | tetraCoord t s x = bary (dualLine (t.sign s) r i (tetraCoord t s x i))})) :=
      Set.ext fun x => ⟨fun h => ⟨h.1, mem_simplex_iff.1 h.2.1, h.2.2.1, h.2.2.2⟩,
        fun h => ⟨h.1, mem_simplex_iff.2 h.2.1, h.2.2.1, h.2.2.2⟩⟩
    rw [e]
    exact isClosed_const.inter (((AbstractSimplicialComplex.isClosed_closedFace _).preimage
      continuous_coordinates).inter ((isClosed_Icc.preimage ((continuous_apply i).comp hc)).inter
        (isClosed_eq hc hb)))
  -- it contains the inner points of the curve
  have hin : MapsTo (fun w => (A w).1) (Ioo 0 1) L := fun w hw => by
    obtain ⟨hv, hAw, -⟩ := hA.inside w (Ioo_subset_Icc_self hw) fun e _ he => by
      cases hd : e == G.diagram.graph.dir ρ <;> simp [hd, level, he] at hw
    obtain ⟨s, i, hi, hs, ⟨d, hd, e⟩, -⟩ := hG.strand h ρ (θ w) hv.1 hv.2
    have hx : (A w).1 = G.chart h (G.diagram.strand ρ (θ w)) :=
      congrArg Bundle.TotalSpace.proj hAw
    show (A w).1 ∈ L
    rw [hx]
    exact (hmem _).2 ⟨s, i, hi, hs, isOnLeg_of_inCube (sum_coordinates_eq_one hs) hd e⟩
  have hcont : ContinuousOn (fun w => (A w).1) (closure (Ioo 0 1)) := by
    rw [closure_Ioo zero_ne_one]
    exact (contMDiffOn_proj hA.smooth).continuousOn
  have h1 := hin.closure_of_continuousOn hcont
  rw [closure_Ioo zero_ne_one, hclosed.closure_eq] at h1
  exact (hmem _).1 (h1 hu)

/-- The curve of a ribbon is where a ribbon of a dual graph may run. -/
theorem IsDrawn.isInPlace (hG : IsDrawn t G line point r) (hA : G.IsUprightCurve h ρ θ A)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : IsInPlace t (line ρ) (A u).1 := by
  obtain ⟨s, i, hi, hs, hleg⟩ := hG.exists_isOnLeg hA hu
  refine ⟨s, i, hi, ?_⟩
  by_cases h0 : tetraCoord t s (A u).1 i = 0
  · refine Or.inl (eq_of_coord_eq hs (cellPoint_mem s _) ?_)
    rw [hleg.eq, h0, dualLine_zero _ hG.size.1 hG.size.2.le]
    exact (funext (coordinates_cellPoint s (faceCentre_mem i))).symm
  · refine Or.inr ⟨fun j => ?_, ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · exact lt_of_le_of_ne hleg.mem.1 (Ne.symm h0)
      · exact hleg.pos hG.size hj
    · have h1 := inQuarter_dualLine (t.sign s) hG.size.1 hG.size.2 i hleg.mem
      rw [← hleg.eq] at h1
      rwa [bary_cellCoord hs]

/-- **At a free face the curve ends at the point dual to it.** -/
theorem IsDrawn.runsInto (hG : IsDrawn t G line point r) (hA : G.IsUprightCurve h ρ θ A)
    (hR : ∀ p ∈ R.marks, ∃ F X, p = dualPuncture τ F X)
    (hR' : ∀ p ∈ R'.marks, ∃ F X, p = dualPuncture τ' F X)
    {a : Fin (orbifoldSystem t).card × Fin 4} (ha : arcFace t a = line ρ)
    (hm : (orbifoldSystem t).mate a = none) :
    (∃ q : τ.toTriangulation.Simplex 2,
      ((orbifoldTet t a.1).face a.2.rev).1 = q.1.image t.inVertex ∧
      RunsInto W.inCollar A ((orbifoldSystem t).outgoing a) (triangleLine q 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (triangleLine q) 0 (1 : ℝ))) ∨
    ∃ q : τ'.toTriangulation.Simplex 2,
      ((orbifoldTet t a.1).face a.2.rev).1 = q.1.image t.outVertex ∧
      RunsInto W.outCollar A ((orbifoldSystem t).outgoing a) (triangleLine q 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (triangleLine q) 0 (1 : ℝ)) := by
  obtain ⟨e, top, -, hsign⟩ := hG.exists_end ha
  have hout := tetSign_mul_pow t a
  rw [tetSign] at hout
  -- the end at the face is free
  have hfree : G.diagram.graph.IsFree (ρ, !e) := by
    refine ⟨hG.annular_eq_false ρ, fun c top' hb => ?_⟩
    obtain ⟨i, -, hi⟩ := hG.exists_face hb
    have h1 := hG.outward_eq hb hi
    have hface : (point c).face i = (orbifoldTet t a.1).face a.2.rev := hi.trans ha.symm
    by_cases hs : point c = orbifoldTet t a.1
    · rw [hs] at hface h1
      rw [face_injective _ hface, hsign] at h1
      cases e <;> norm_num [outward] at h1
    · exact Option.some_ne_none _ (((TetraSystem.partner_eq_some_iff t.toTriangulation
        (orbifoldTet t a.1, a.2.rev) (point c, i)).2 ⟨hs, hface⟩).symm.trans
          (partner_of_mate_eq_none t hm))
  have hdir : ((!e) == G.diagram.graph.dir ρ) = (orbifoldSystem t).outgoing a := by
    rw [hout] at hsign
    revert hsign
    generalize (orbifoldSystem t).outgoing a = o
    generalize G.diagram.graph.dir ρ = d
    cases o <;> cases d <;> cases e <;> norm_num [outward]
  -- the curve ends at the centre of its triangle alone
  have key : ∀ b : Fin (orbifoldSystem t).card × Fin 4,
      (A (level ((orbifoldSystem t).outgoing a))).1 =
        facePoint t.toTriangulation (orbifoldTet t b.1) b.2.rev →
      (orbifoldTet t a.1).face a.2.rev = (orbifoldTet t b.1).face b.2.rev := fun b hb =>
    ha.trans ((hG.isInPlace hA (level_mem_Icc _)).eq ⟨_, _, rfl, Or.inl hb⟩)
  rcases hA.free _ hfree with ⟨p, hp, hrun⟩ | ⟨p, hp, hrun⟩
  · obtain ⟨q, X, rfl⟩ := hR p hp
    rw [hdir] at hrun
    obtain ⟨b, -, hq⟩ := exists_free_face t (q := q.1.image t.inVertex)
      (Or.inl ⟨q.1, q.2.1, rfl⟩)
      ((Finset.card_image_of_injective _ t.strictMono_inVertex.injective).trans q.2.2)
    refine Or.inl ⟨q, ?_, hrun⟩
    refine (congrArg Subtype.val (key b (hrun.1.trans ?_))).trans hq
    exact collar_triangleLine_zero t t.strictMono_inVertex
      (fun y y' h => t.inVertex_apply y y' _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl) h) hq
  · obtain ⟨q, X, rfl⟩ := hR' p hp
    rw [hdir] at hrun
    obtain ⟨b, -, hq⟩ := exists_free_face t (q := q.1.image t.outVertex)
      (Or.inr ⟨q.1, q.2.1, rfl⟩)
      ((Finset.card_image_of_injective _ t.strictMono_outVertex.injective).trans q.2.2)
    refine Or.inr ⟨q, ?_, hrun⟩
    refine (congrArg Subtype.val (key b (hrun.1.trans ?_))).trans hq
    exact collar_triangleLine_zero t t.strictMono_outVertex
      (fun y y' h => t.outVertex_apply y y' _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl) h) hq

end FurtherNotions.DualGraph

end
