/-
The weights of the edges of a triangulated bordism in its system of tetrahedra.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Value
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGluing.WeightFree
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedWeights
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.RelativeNumbering

/-!
# Weights of edges in the system of tetrahedra

Exponents at the edges of the tetrahedra of a triangulated bordism that add up at every edge to the
Euler weight of its dual disc form a weighting of the system of its tetrahedra.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.isCentreWeighting_orbifoldSystem`.
-/

open Function AbstractSimplicialComplex
open scoped Manifold
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.TetraSystem FieldTheoryResults.Orbifold

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} (t : BordismTriangulation W τ τ')

/-- The weight of a simplex is that of each of its inner points. -/
theorem pointWeight_eq_dualWeight {e : Finset (Fin t.toTriangulation.numVertices)}
    (he : e ∈ t.toTriangulation.faces) {z : t.toTriangulation.complex.stdRealization}
    (hz : ∀ v, (z : Fin t.toTriangulation.numVertices → ℝ) v ≠ 0 ↔ v ∈ e) :
    pointWeight ((𝓡∂ (2 + 1)).boundary W.carrier) (t.toTriangulation.toHomeomorph z) =
      dualWeight t e := by
  have hin := fun y y' h =>
    t.inVertex_apply y y' (Manifold.halfLineMk 0) (Manifold.halfLineCoord_mk_of_nonneg le_rfl) h
  have hout := fun y y' h =>
    t.outVertex_apply y y' (Manifold.halfLineMk 0) (Manifold.halfLineCoord_mk_of_nonneg le_rfl) h
  by_cases h : t.toTriangulation.toHomeomorph z ∈ (𝓡∂ (2 + 1)).boundary W.carrier
  · refine (if_pos h).trans (if_pos ?_).symm
    rcases (Set.ext_iff.1 W.boundary_eq _).1 h with ⟨⟨u, p⟩, hu, hp⟩ | ⟨⟨u, p⟩, hu, hp⟩
    · obtain rfl := (BordismB.halfLine_coord_eq_zero_iff u).1 hu
      exact Or.inl (exists_image_eq_of_mem_range t.strictMono_inVertex.injective t.inVertex_mem
        (incl := fun p => W.inCollar (Manifold.halfLineMk 0, p)) hin hz ⟨p, hp⟩)
    · obtain rfl := (BordismB.halfLine_coord_eq_zero_iff u).1 hu
      exact Or.inr (exists_image_eq_of_mem_range t.strictMono_outVertex.injective t.outVertex_mem
        (incl := fun p => W.outCollar (Manifold.halfLineMk 0, p)) hout hz ⟨p, hp⟩)
  · rw [← boundaryWeight_eq_dualWeight t he]
    exact (if_neg h).trans (if_neg fun hall => h (hall z
      ⟨t.toTriangulation.complex.realization_subset_stdSimplex z.2, fun v hv =>
        not_not.1 fun h0 => hv ((hz v).1 h0)⟩)).symm

/-- **Exponents with the dual weights are weightings of the system of tetrahedra.** -/
theorem isCentreWeighting_orbifoldSystem {n : t.toTriangulation.Simplex 3 → Fin 4 → Fin 4 → ℕ}
    (hn : HasDualWeights t n) :
    IsCentreWeighting (orbifoldSystem t) fun a => reversedExponent (n (orbifoldTet t a)) := by
  classical
  intro x hx
  obtain ⟨a₀, i, j, hij, rfl⟩ := (mem_edgeCentres _).1 hx
  let e := (orbifoldTet t a₀).edge j.rev i.rev (Fin.rev_lt_rev.2 hij)
  let σ := (orbifoldTet t).trans reversedSimplex
  have hσ : ∀ a, (σ a).toSingular = (orbifoldSystem t).cell a := fun a => DFunLike.ext _ _ fun y =>
    (reversedSimplex_toSingular _ y).trans (orbifoldSystem_cell t a y).symm
  have hvertex : ∀ a a' b b', (σ a).vertex b = (σ a').vertex b' ↔
      (orbifoldTet t a).vertex b.rev = (orbifoldTet t a').vertex b'.rev := fun a a' b b' =>
    ⟨fun h => Fin.rev_injective ((reversedSimplex_vertex (orbifoldTet t a) b).symm.trans
      (h.trans (reversedSimplex_vertex (orbifoldTet t a') b'))), fun h =>
        (reversedSimplex_vertex (orbifoldTet t a) b).trans ((congrArg Fin.rev h).trans
          (reversedSimplex_vertex (orbifoldTet t a') b').symm)⟩
  refine Eq.trans ?_ ((hn e).trans ?_)
  · refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) ((orbifoldTet t).sum_comp _)
    let ρ : Fin 4 × Fin 4 ≃ Fin 4 × Fin 4 :=
      (Equiv.prodComm _ _).trans (Fin.revPerm.prodCongr Fin.revPerm)
    rw [edgeShare, ← ρ.sum_comp]
    refine Finset.sum_congr rfl fun c _ => if_congr ?_ rfl rfl
    refine Iff.trans ?_ (and_congr_left' (Fin.rev_lt_rev (i := c.2) (j := c.1)).symm)
    refine and_congr_right fun hc => ?_
    rw [SurgeryHQFT.edgeCentre_eq_iff hσ hc hij, hvertex, hvertex]
    have h := (orbifoldTet t a).vertex.strictMono (Fin.rev_lt_rev.2 hc)
    have h' := (orbifoldTet t a₀).vertex.strictMono (Fin.rev_lt_rev.2 hij)
    show _ ↔ ({(orbifoldTet t a).vertex c.2.rev, (orbifoldTet t a).vertex c.1.rev} : Finset _) =
      {(orbifoldTet t a₀).vertex j.rev, (orbifoldTet t a₀).vertex i.rev}
    rw [← Finset.coe_inj, Finset.coe_pair, Finset.coe_pair, Set.pair_eq_pair_iff]
    refine ⟨fun h => Or.inl h.symm, fun h₀ => h₀.elim And.symm fun h₀ => ?_⟩
    exact absurd (h.trans_eq h₀.2) (h₀.1 ▸ h').not_gt
  · have hz : (orbifoldSystem t).edgeCentre a₀ i j = _ := orbifoldSystem_cell t a₀ (edgeMiddle i j)
    rw [hz, map_edgeMiddle]
    refine (pointWeight_eq_dualWeight t e.2.1 fun v => ?_).symm
    show (stdSimplex.map (orbifoldTet t a₀).vertex (edgeMiddle i.rev j.rev) :
      Fin t.toTriangulation.numVertices → ℝ) v ≠ 0 ↔
        v ∈ ({(orbifoldTet t a₀).vertex j.rev, (orbifoldTet t a₀).vertex i.rev} : Finset _)
    rw [map_edgeMiddle, edgeMiddle_apply ((orbifoldTet t a₀).vertex.injective.ne
      (Fin.rev_injective.ne hij.ne)), Finset.pair_comm, Finset.mem_insert, Finset.mem_singleton]
    split_ifs with h <;> simp [h]

end FurtherTheorems.GeneralisedOrbifolds

end
