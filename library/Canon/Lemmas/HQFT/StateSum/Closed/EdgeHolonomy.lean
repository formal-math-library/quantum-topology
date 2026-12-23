/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum
import Canon.Lemmas.HQFT.StateSum.Closed.Drag
import Canon.Lemmas.HQFT.StateSum.Degree
import Canon.Lemmas.Triangulation.CoverLift
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Edge holonomies of homotopic maps and degrees of paths at the vertices

A homotopy to a map with edge holonomies `α` gives paths at the vertices whose degrees are the
inverses of `α`, and conversely every family of paths at the vertices comes from such a map.

* `HQFT.StateSum.exists_path_edgeDegree`, `HQFT.StateSum.exists_isEdgeHolonomy`.
-/

universe u w' v'

noncomputable section

namespace HQFT.StateSum

open FundamentalGroup

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G) {M : Type u} [TopologicalSpace M] (T : TriangulationB M)

/-- A homotopy of paths around a square stays one when the far corner is renamed. -/
theorem homotopic_cast_square {a b c d : X} {P : Path a b} {Q : Path b d} {R : Path a c}
    {S : Path c d} (h : (P.trans Q).Homotopic (R.trans S)) (hc : c = x) (hd : d = x) :
    (P.trans (Q.cast rfl hd.symm)).Homotopic
      ((R.cast rfl hc.symm).trans (S.cast hc.symm hd.symm)) := by
  subst hc
  subst hd
  exact h

/-- With the tracks of a homotopy as paths at the ends, the holonomy of a path is the class of
its image under the last map. -/
theorem holonomy_evalAt {g g' : C(M, X)} (H : g.Homotopy g') {a b : M} (ha : g' a = x)
    (hb : g' b = x) (p : Path a b) :
    holonomy φ g ((H.evalAt a).cast rfl ha.symm) ((H.evalAt b).cast rfl hb.symm) p =
      φ (Concat.mk ((p.map g'.continuous).cast ha.symm hb.symm)) := by
  refine congrArg φ (concatMk_congr (Path.Homotopic.Quotient.eq.1 ?_))
  have h := Path.Homotopic.Quotient.eq.2
    (homotopic_cast_square (Path.Homotopic.map_trans_evalAt H p) ha hb)
  simp only [Path.Homotopic.Quotient.mk_trans] at h
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [h, ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- The edge of an edge of the complex, read as a singular simplex along the unit interval. -/
theorem toSingular_edge (e : T.complex.toPreAbstractSimplicialComplex.OrdEdge) (t : unitInterval) :
    TriangulationB.Simplex.toSingular
        (⟨{e.1.1, e.1.2}, e.2.2, Finset.card_pair e.2.1.ne⟩ : T.Simplex 1)
        (stdSimplexHomeomorphUnitInterval.symm t) =
      T.edgePath (v := e.1.1) (w := e.1.2) e.2.2 t := by
  set s : T.Simplex 1 := ⟨{e.1.1, e.1.2}, e.2.2, Finset.card_pair e.2.1.ne⟩ with hs
  have hord : ![e.1.1, e.1.2] = s.vertex :=
    Finset.orderEmbOfFin_unique s.2.2 (fun i => by fin_cases i <;> simp [hs])
      (Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i; simpa using e.2.1)
  have h0 : (s.vertex 0 : Fin T.numVertices) = e.1.1 := by rw [← hord]; rfl
  have h1 : (s.vertex 1 : Fin T.numVertices) = e.1.2 := by rw [← hord]; rfl
  have hcongr : ∀ {u v u' v' : Fin T.numVertices} (h : {u, v} ∈ T.complex.faces)
      (h' : {u', v'} ∈ T.complex.faces), u = u' → v = v' → T.edgePath h t = T.edgePath h' t := by
    rintro u v u' v' h h' rfl rfl; rfl
  rw [s.toSingular_eq_edgePath (by rw [h0, h1]; exact e.2.2) t _ ?_]
  · exact hcongr _ _ h0 h1
  · funext i
    fin_cases i <;> simp [stdSimplexHomeomorphUnitInterval, stdSimplexEquivIcc] <;> rfl

/-- A homotopy from `g` to a map with edge holonomies `α` gives paths at the vertices whose
degrees on the edges are the inverses of `α`. -/
theorem exists_path_edgeDegree {g g' : C(M, X)} (hgg' : g.Homotopic g')
    {α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G} (hα : IsEdgeHolonomy T g' φ α)
    (hv : ∀ v, ∃ w, w ≠ v ∧ {v, w} ∈ T.complex.faces) :
    ∃ path : ∀ v, Path (g (T.vertex v)) x,
      ∀ e, edgeDegree φ T g path e.1.1 e.1.2 = (α e)⁻¹ := by
  obtain ⟨H⟩ := hgg'
  have hend : ∀ e : T.complex.toPreAbstractSimplicialComplex.OrdEdge,
      g' (T.vertex e.1.1) = x ∧ g' (T.vertex e.1.2) = x := fun e => by
    obtain ⟨p, hp, -⟩ := hα e
    have h0 := hp 0
    have h1 := hp 1
    rw [Path.source, toSingular_edge, Path.source] at h0
    rw [Path.target, toSingular_edge, Path.target] at h1
    exact ⟨h0.symm, h1.symm⟩
  have hx : ∀ v, g' (T.vertex v) = x := fun v => by
    obtain ⟨w, hwv, hw⟩ := hv v
    rcases lt_or_gt_of_ne hwv with h | h
    · exact (hend ⟨(w, v), h, by rwa [Finset.pair_comm]⟩).2
    · exact (hend ⟨(v, w), h, hw⟩).1
  refine ⟨fun v => (H.evalAt (T.vertex v)).cast rfl (hx v).symm, fun e => ?_⟩
  obtain ⟨p, hp, hpα⟩ := hα e
  rw [edgeDegree_of_mem φ T g _ (u := e.1.1) (v := e.1.2) e.2.2,
    holonomy_evalAt φ H (hx _) (hx _), ← hpα]
  refine congrArg (fun q => (φ (Concat.mk q))⁻¹) (Path.ext (funext fun t => ?_))
  rw [hp t, toSingular_edge]
  rfl

/-- Every family of paths at the vertices comes from a homotopic map that sends the vertices to
the base point, with the inverses of the degrees as holonomies of the edges. -/
theorem exists_isEdgeHolonomy (g : C(M, X)) (path : ∀ v, Path (g (T.vertex v)) x) :
    ∃ g' : C(M, X), g.Homotopic g' ∧
      IsEdgeHolonomy T g' φ fun e => (edgeDegree φ T g path e.1.1 e.1.2)⁻¹ := by
  obtain ⟨g', H, hH⟩ := T.exists_homotopy_drag g path
  choose hx hpath using hH
  refine ⟨g', ⟨H⟩, fun e => ⟨((T.edgePath (v := e.1.1) (w := e.1.2) e.2.2).map
    g'.continuous).cast (hx _).symm (hx _).symm, fun t => ?_, ?_⟩⟩
  · rw [toSingular_edge]
    rfl
  · show _ = (edgeDegree φ T g path e.1.1 e.1.2)⁻¹
    rw [← holonomy_evalAt φ H (hx _) (hx _),
      edgeDegree_of_mem φ T g path (u := e.1.1) (v := e.1.2) e.2.2, inv_inv]
    exact holonomy_congr φ g (hpath _) (hpath _) (.refl _)

end HQFT.StateSum

end
