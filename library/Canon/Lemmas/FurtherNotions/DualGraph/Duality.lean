/-
The ribbon graph dual to a triangulation meets the simplices as a dual should.
-/
import Canon.DefectTQFT.Orbifold.DualGraph
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.RibbonGraph.LegDirection
import Canon.Lemmas.Triangulation.CofaceBound
import Canon.Lemmas.Triangulation.TopSimplices

/-!
# Dual graphs are dual to their triangulations

The coupons of a dual graph of a triangulation lie inside the tetrahedra, one in each, and its
ribbons pass through the triangles: each meets its own triangle and no other one.

## Main results

* `FurtherNotions.DualGraph.exists_dual`: how a dual graph meets the simplices.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set DefectTQFT
open AbstractSimplicialComplex (closedFace)

noncomputable section

universe w v u

namespace FurtherNotions.DualGraph

section Simplices

variable {M : Type} [TopologicalSpace M] {T : TriangulationB M} {x : M}

/-- A point lies in a simplex when its coordinates outside it vanish. -/
theorem mem_simplex_iff {s : Finset (Fin T.numVertices)} :
    x ∈ T.simplex s ↔ ∀ v ∉ s, coordinates T x v = 0 := by
  constructor
  · rintro ⟨y, hy, rfl⟩ v hv
    rw [coordinates, T.toHomeomorph.symm_apply_apply]
    exact hy.2 v hv
  · intro h
    obtain ⟨f, -, hf⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm x).2
    exact ⟨T.toHomeomorph.symm x, ⟨hf.1, h⟩, T.toHomeomorph.apply_symm_apply x⟩

/-- The simplices are closed. -/
theorem isClosed_simplex (s : Finset (Fin T.numVertices)) : IsClosed (T.simplex s) := by
  have h : T.simplex s = ⋂ v, ⋂ (_ : v ∉ s), {x | coordinates T x v = 0} :=
    Set.ext fun x => by simp [mem_simplex_iff]
  rw [h]
  refine isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
  exact (continuous_apply v).comp (continuous_subtype_val.comp T.toHomeomorph.symm.continuous)

/-- A point at which the coordinates of the vertices of a tetrahedron are positive lies in it. -/
theorem mem_simplex_of_pos [ChartedSpace (EuclideanHalfSpace 3) M] (s : T.Simplex 3)
    (h : ∀ i, 0 < coordinates T x (s.vertex i)) : x ∈ T.simplex s.1 := by
  obtain ⟨f, hf, hx⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm x).2
  have hsf : s.1 ⊆ f := fun v hv => by
    obtain ⟨i, rfl⟩ : ∃ i, s.vertex i = v := by
      simpa [← Set.mem_range, TriangulationB.Simplex.vertex] using hv
    by_contra hn
    exact (h i).ne' (hx.2 _ hn)
  have hc : 4 ≤ f.card := s.2.2.symm.trans_le (Finset.card_le_card hsf)
  have hd := TriangulationB.Simplex.le_finrank (𝓡∂ 3) (T := T) (d := f.card - 1)
    ⟨f, hf, by omega⟩
  rw [finrank_euclideanSpace_fin] at hd
  rw [Finset.eq_of_subset_of_card_le hsf (by rw [s.2.2]; omega)]
  exact mem_simplex_iff.2 hx.2

end Simplices

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}
  {G : DGGPR.CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}

/-- **A dual graph is dual to its triangulation.** Its coupons correspond to the tetrahedra and its
ribbons to the triangles so that the ribbons at a coupon are those of the faces of its tetrahedron,
a coupon lies inside its tetrahedron, a ribbon meets no triangle but its own, and a ribbon between
two coupons meets that one. -/
theorem exists_dual (hG : D.IsDualGraph t G) (h : G.nhd.Nonempty) :
    ∃ (ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
      (couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3),
      (∀ r c, (ribbonAt r).1 ⊆ (couponAt c).1 ↔ ∃ e top, (r, e) ∈ G.diagram.graph.legs c top) ∧
      (∀ c, ∀ q ∈ unitSquare,
        G.chart h (G.diagram.plaque c q) ∈ t.toTriangulation.simplex (couponAt c).1 ∧
        ∀ F : t.toTriangulation.Simplex 2,
          G.chart h (G.diagram.plaque c q) ∉ t.toTriangulation.simplex F.1) ∧
      (∀ r, ∀ u ∈ Icc (0 : ℝ) 1, G.diagram.strand r u ∈ openCube →
        ∀ F : t.toTriangulation.Simplex 2,
          G.chart h (G.diagram.strand r u) ∈ t.toTriangulation.simplex F.1 → F = ribbonAt r) ∧
      ∀ r c c' top top', (r, false) ∈ G.diagram.graph.legs c top →
        (r, true) ∈ G.diagram.graph.legs c' top' → ∃ u ∈ Icc (0 : ℝ) 1,
          G.chart h (G.diagram.strand r u) ∈ t.toTriangulation.simplex (ribbonAt r).1 := by
  obtain ⟨ribbonAt, couponAt, -, -, -, -, hlegs, hacross, hstar, -⟩ := hG
  have hface : ∀ {r e c top}, (r, e) ∈ G.diagram.graph.legs c top →
      ∃ i ∈ SpecialOrbifoldDatum.legFaces (t.sign (couponAt c)) top,
        (couponAt c).face i = ribbonAt r := fun {r e c top} hb => by
    have hm := List.mem_map_of_mem (f := fun b => ribbonAt b.1) hb
    rw [(hlegs c top).1] at hm
    exact List.mem_map.1 hm
  have hinc : ∀ r c, (ribbonAt r).1 ⊆ (couponAt c).1 ↔
      ∃ e top, (r, e) ∈ G.diagram.graph.legs c top := fun r c => by
    constructor
    · intro hr
      obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq hr
      obtain ⟨top, htop⟩ : ∃ top, i ∈ SpecialOrbifoldDatum.legFaces (t.sign (couponAt c)) top := by
        rcases Int.units_eq_one_or (t.sign (couponAt c)) with h | h <;> rw [h] <;> fin_cases i <;>
          decide
      have hm := List.mem_map_of_mem (f := (couponAt c).face) htop
      rw [← (hlegs c top).1, hi] at hm
      obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
      exact ⟨b.2, top, ribbonAt.injective he ▸ hb⟩
    · rintro ⟨e, top, hb⟩
      obtain ⟨i, -, hi⟩ := hface hb
      exact hi ▸ Finset.erase_subset _ _
  have hin : ∀ c, ∀ q ∈ unitSquare,
      G.chart h (G.diagram.plaque c q) ∈ t.toTriangulation.simplex (couponAt c).1 := fun c q hq =>
    mem_simplex_of_pos (couponAt c) (hacross h c q hq).1
  refine ⟨ribbonAt, couponAt, hinc, fun c q hq => ⟨hin c q hq, fun F hF => ?_⟩,
    fun r u hu hc F hF => ?_, fun r c c' top top' hb hb' => ?_⟩
  · have hs : (couponAt c).1 ⊆ F.1 := fun v hv => by
      obtain ⟨i, rfl⟩ : ∃ i, (couponAt c).vertex i = v := by
        simpa [← Set.mem_range, TriangulationB.Simplex.vertex] using hv
      by_contra hn
      exact ((hacross h c q hq).1 i).ne' (mem_simplex_iff.1 hF _ hn)
    have := Finset.card_le_card hs
    rw [(couponAt c).2.2, F.2.2] at this
    omega
  · refine (Subtype.ext (Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_)).symm
    · by_contra hn
      exact ((hstar h r u hu hc).1 v hv).ne' (mem_simplex_iff.1 hF v hn)
    · rw [(ribbonAt r).2.2, F.2.2]
  · have hcube : ∀ u ∈ Icc (0 : ℝ) 1, G.diagram.strand r u ∈ openCube := fun u hu =>
      G.diagram.strand_mem_openCube r u hu fun e he => by
        cases e
        exacts [(he.2 _ _ hb).elim, (he.2 _ _ hb').elim]
    have hend : ∀ {e c top}, (r, e) ∈ G.diagram.graph.legs c top →
        G.chart h (G.diagram.strand r (level e)) ∈ t.toTriangulation.simplex (couponAt c).1 :=
      fun {e c top} hb => by
        obtain ⟨x, hx, hleg⟩ := G.diagram.exists_isLegAt hb
        rw [hleg.1]
        exact hin c _ ⟨Ioo_subset_Icc_self hx, by cases top <;> simp [level]⟩
    -- the two ends of the ribbon lie in different tetrahedra
    have hne : couponAt c' ≠ couponAt c := fun e => by
      obtain rfl := couponAt.injective e
      obtain ⟨i, hi, hir⟩ := hface hb
      obtain ⟨j, hj, hjr⟩ := hface hb'
      obtain rfl : i = j := (couponAt c').face_injective (hir.trans hjr.symm)
      have hd : ∀ (i : Fin 4) (top top' : Bool), (i ∈ SpecialOrbifoldDatum.legFaces 1 top →
          i ∈ SpecialOrbifoldDatum.legFaces 1 top' → top = top') ∧
          (i ∈ SpecialOrbifoldDatum.legFaces (-1) top →
            i ∈ SpecialOrbifoldDatum.legFaces (-1) top' → top = top') := by decide
      obtain rfl : top = top' := by
        rcases Int.units_eq_one_or (t.sign (couponAt c')) with hε | hε <;> rw [hε] at hi hj
        exacts [(hd i top top').1 hi hj, (hd i top top').2 hi hj]
      have h1 := (hlegs c' top).2 _ hb
      have h2 := (hlegs c' top).2 _ hb'
      simp_all [upward]
    have hcont : ContinuousOn (fun u => G.chart h (G.diagram.strand r u)) (Icc 0 1) :=
      (G.contMDiffOn_chart h).continuousOn.comp
        (G.diagram.strand_contDiff r).continuous.continuousOn
        fun u hu => G.support_subset_nhd
          ⟨Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hu⟩), hcube u hu⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hx, hx'⟩ := isPreconnected_closed_iff.1
      (isPreconnected_Icc.image _ hcont) (t.toTriangulation.simplex (couponAt c).1)
      (⋃ s ∈ {s : t.toTriangulation.Simplex 3 | s ≠ couponAt c ∧ (ribbonAt r).1 ⊆ s.1},
        t.toTriangulation.simplex s.1)
      (isClosed_simplex _) ((Set.toFinite _).isClosed_biUnion fun s _ => isClosed_simplex _)
      (by
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨s, hs, hm⟩ := (hstar h r u hu (hcube u hu)).2
        by_cases e : s = couponAt c
        · exact Or.inl (e ▸ hm)
        · exact Or.inr (mem_biUnion (show s ∈ {s | _} from ⟨e, hs⟩) hm))
      ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, hend hb⟩
      ⟨_, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, mem_biUnion (show couponAt c' ∈ {s | _} from
        ⟨hne, (hinc r c').2 ⟨_, _, hb'⟩⟩) (hend hb')⟩
    obtain ⟨s, ⟨hs, hF⟩, hm⟩ := mem_iUnion₂.1 hx'
    refine ⟨u, hu, mem_simplex_iff.2 fun v hv => ?_⟩
    -- a further common vertex would make the two tetrahedra equal
    by_contra hv0
    have key : ∀ s' : t.toTriangulation.Simplex 3, (ribbonAt r).1 ⊆ s'.1 →
        G.chart h (G.diagram.strand r u) ∈ t.toTriangulation.simplex s'.1 →
          insert v (ribbonAt r).1 = s'.1 := fun s' h1 h2 => by
      refine Finset.eq_of_subset_of_card_le (Finset.insert_subset (by_contra fun hn =>
        hv0 (mem_simplex_iff.1 h2 v hn)) h1) ?_
      rw [Finset.card_insert_of_notMem hv, (ribbonAt r).2.2, s'.2.2]
    exact hs (Subtype.ext ((key s hF hm).symm.trans (key _ ((hinc r c).2 ⟨_, _, hb⟩) hx)))

end FurtherNotions.DualGraph

end
