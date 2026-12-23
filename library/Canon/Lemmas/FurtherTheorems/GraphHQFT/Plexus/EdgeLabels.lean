/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Closed.EdgeHolonomy
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.EdgePieces
import Canon.Lemmas.Triangulation.OrdSimplex

/-!
# The labels of the faces of a plexus as holonomies

If the map to the space extends over the graph, then the labels of the faces of a plexus are the
inverses of the holonomies of the edges to which they are dual.

## Main results

* `FurtherTheory.GraphHQFT.StateSumPresentation.isLabel_iff`: the labels.
-/

open Set Finset
open scoped unitInterval
open FurtherTheorems.GraphHQFT

universe w' v'

noncomputable section

namespace FurtherTheory.GraphHQFT.StateSumPresentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} {Q : StateSumPresentation P}

/-- A segment between two vertices of a simplex is an edge path. -/
theorem toSingular_seg {M : Type*} [TopologicalSpace M] {T : TriangulationB M} {d : ℕ}
    (s : T.Simplex d) (i j : Fin (d + 1)) (h : {s.vertex i, s.vertex j} ∈ T.complex.faces) (t : I) :
    s.toSingular (seg (stdSimplex.vertex i) (stdSimplex.vertex j) t) = T.edgePath h t := by
  refine congrArg T.toHomeomorph (Subtype.ext ?_)
  change (stdSimplex.map s.vertex _ : Fin T.numVertices → ℝ) =
    (1 - (t : ℝ)) • (T.complex.vertex (s.vertex i) : Fin T.numVertices → ℝ) +
      (t : ℝ) • (T.complex.vertex (s.vertex j) : Fin T.numVertices → ℝ)
  have hs : (seg (stdSimplex.vertex i) (stdSimplex.vertex j) t : Fin (d + 1) → ℝ) =
      (1 - (t : ℝ)) • ⇑(stdSimplex.vertex i : stdSimplex ℝ (Fin (d + 1))) +
        (t : ℝ) • ⇑(stdSimplex.vertex j : stdSimplex ℝ (Fin (d + 1))) :=
    AffineMap.lineMap_apply_module ..
  rw [stdSimplex.map_coe, hs, map_add, map_smul, map_smul,
    AbstractSimplicialComplex.coe_vertex, AbstractSimplicialComplex.coe_vertex,
    ← stdSimplex.map_coe, ← stdSimplex.map_coe, stdSimplex.map_vertex, stdSimplex.map_vertex]
  rfl

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)
  {g : C(P.space.W, X)} (hg : ∀ m, Q.map.1.1 m = g m.1)
  {α : Q.T.complex.toPreAbstractSimplicialComplex.OrdEdge → G} (hα : HQFT.HasEdgeHolonomy Q.T g φ α)

include hg hα in
/-- **The labels** are the inverses of the holonomies of the edges. -/
theorem isLabel_iff (r : Q.Face) (a : G) :
    Q.IsLabel φ r a ↔ a = (α (Q.T.ordEdgeEquiv.symm (Q.edge r)))⁻¹ := by
  suffices h : Q.IsLabel φ r (α (Q.T.ordEdgeEquiv.symm (Q.edge r)))⁻¹ from
    ⟨fun h' => (existsUnique_isLabel φ r).unique h' h, fun h' => h' ▸ h⟩
  obtain ⟨⟨b, j⟩, rfl⟩ := Quot.exists_rep r
  obtain ⟨⟨s, i⟩, hs : Q.side s i = b, -⟩ := existsUnique_side_eq b
  subst hs
  set e := (s.face i).face j
  obtain ⟨p', hp', hpα⟩ := hα (Q.T.ordEdgeEquiv.symm e)
  have he : e.1 ⊆ s.1 := (erase_subset _ _).trans (erase_subset _ _)
  have hv : ∀ m, ∃ l, s.vertex l = e.vertex m := fun m =>
    TriangulationB.Simplex.exists_vertex_eq (he (orderEmbOfFin_mem _ _ m))
  obtain ⟨a, ha⟩ := hv 0
  obtain ⟨b, hb⟩ := hv 1
  obtain ⟨δ, hδ⟩ := exists_through s (he (orderEmbOfFin_mem _ e.2.2 1))
    (he (orderEmbOfFin_mem _ e.2.2 0))
  obtain ⟨p, hp⟩ := exists_loop δ
  refine ⟨s, i, j, rfl, δ, hδ, p, hp, ?_⟩
  obtain ⟨q, hq, -⟩ := s.exists_path_toSingular (fun f hf => Q.card_le hf)
    ((δ.map continuous_subtype_val).cast ((s.toSingular_vertex b).trans (congrArg _ hb))
      ((s.toSingular_vertex a).trans (congrArg _ ha))) hδ
  have := (convex_stdSimplex ℝ (Fin 4)).contractibleSpace ⟨_, (stdSimplex.vertex a).2⟩
  obtain ⟨K⟩ : q.Homotopic (seg (stdSimplex.vertex a) (stdSimplex.vertex b)).symm :=
    SimplyConnectedSpace.paths_homotopic _ _
  have hq' : ∀ t, g (s.toSingular (q t)) = p t := fun t =>
    (congrArg g (hq t)).trans ((hg _).symm.trans (hp t).symm)
  have hf : {s.vertex a, s.vertex b} ∈ Q.T.complex.faces := by
    rw [ha, hb, e.pair_vertex]
    exact e.2.1
  have hseg : ∀ t, g (s.toSingular (seg (stdSimplex.vertex a) (stdSimplex.vertex b) t)) = p' t :=
    fun t => by
      rw [toSingular_seg s a b hf, hp']
      have h : ∀ {u v u' v'} (h : {u, v} ∈ Q.T.complex.faces) (h' : {u', v'} ∈ Q.T.complex.faces),
          u = u' → v = v' → Q.T.edgePath h t = Q.T.edgePath h' t := by
        rintro u v _ _ h h' rfl rfl
        rfl
      exact congrArg g (h _ _ ha hb)
  have h : p.Homotopic p'.symm :=
    ⟨{ toFun := fun z => g (s.toSingular (K z))
       continuous_toFun := g.continuous.comp (s.toSingular.continuous.comp K.continuous)
       map_zero_left := fun t => (congrArg (g ∘ s.toSingular) (K.apply_zero t)).trans (hq' t)
       map_one_left := fun t => (congrArg (g ∘ s.toSingular) (K.apply_one t)).trans (hseg _)
       prop' := fun a t ht => (congrArg (g ∘ s.toSingular) (K.eq_fst a ht)).trans (hq' t) }⟩
  rw [HQFT.StateSum.concatMk_congr h]
  exact (map_inv φ (.mk p')).trans (congrArg _ hpα)

end FurtherTheory.GraphHQFT.StateSumPresentation
