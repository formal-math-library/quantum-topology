import Canon.Lemmas.LatticeConjectures.CraneYetter.DualGraph
import Canon.Lemmas.LatticeConjectures.PlaquetteCurves.OfSystem

/-!
# When the dual graph cellulates a manifold

At each vertex of the dual graph of glued tetrahedra the chords join every leg to another one,
so the links of the vertices are connected. With one plaquette for each edge, the count that
makes the curves a cellulation says that the edges are as many as the tetrahedra and the pieces
of the cut surface together.

## Main results

* `LatticeConjectures.DualCellulation.Gluing.hasPassage_dualSystem`: connected links.
* `LatticeConjectures.DualCellulation.Gluing.card_triangles`: twice as many triangles as
  tetrahedra.
* `LatticeConjectures.DualCellulation.Gluing.isCellulation_dualSystem_of`: the criterion.
-/

namespace LatticeConjectures.DualCellulation

/-- Some chord joins the middle of a leg to that of another leg. -/
theorem exists_localChord_leg : ∀ pos k, ∃ i : Fin 12, (pointTable i).1 = k ∧
    (pointTable i).2.1 = false ∧ (localChord pos (pointTable i)).2.1 = false ∧
      (localChord pos (pointTable i)).1 ≠ k := by
  decide

namespace Gluing

universe u v w

variable {Tet : Type u} {Tri : Type v} {Q : Type w} (G : Gluing Tet Tri Q) [Finite Tet]

/-- The link of every vertex of the dual graph is connected. -/
theorem hasPassage_dualSystem [DecidableEq Tet] (d : (Tet × Bool) × Fin 3) :
    (ofSystem G.dualSystem).HasPassage d := by
  obtain ⟨⟨σ, s⟩, k⟩ := d
  obtain ⟨i, hk, hc, hc', hk'⟩ := exists_localChord_leg (G.pos σ) k
  let x : G.Point := G.pointEquiv.symm ((σ, s), pointTable i)
  have hx : G.pointEquiv x = ((σ, s), pointTable i) := G.pointEquiv.apply_symm_apply _
  have hd : x.1.1 = (σ, s) := (congrArg Prod.fst hx :)
  have h : G.pointEquiv (G.chordPerm x) = ((σ, s), localChord (G.pos σ) (pointTable i)) := by
    rw [G.pointEquiv_chordPerm, hx, hd]
  refine ⟨x, 0, hc, Prod.ext hd hk, fun j hj => absurd hj (Nat.not_lt_zero j), ?_, ?_⟩
  · exact (congrArg (fun y => y.2.2.1) h).trans hc'
  · exact fun e => hk' ((congrArg (fun y => y.2.1) h).symm.trans (congrArg Prod.snd e))

omit [Finite Tet] in
include G in
/-- Each triangle is two faces of tetrahedra, so there are twice as many triangles as
tetrahedra. -/
theorem card_triangles : Nat.card Tri = 2 * Nat.card Tet := by
  have h := Nat.card_congr (Equiv.ofBijective _ G.bijective_face)
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h
  omega

/-- The dual curves are a cellulation if the plaquettes are the edges and these are as many as
the tetrahedra and the pieces of the cut surface together. -/
theorem isCellulation_dualSystem_of [DecidableEq Tet]
    (hP : Function.Bijective G.plaquetteEdge)
    (h : Nat.card Q = Nat.card Tet + Nat.card (Quot (ofSystem G.dualSystem).AreAdjacent)) :
    (ofSystem G.dualSystem).IsCellulation := by
  refine ⟨G.hasPassage_dualSystem, ?_⟩
  have : Finite Tri := Finite.of_surjective (fun p : Tet × Fin 4 => G.face p.1 p.2) fun t => by
    obtain ⟨p, hp⟩ := G.bijective_face.2 (t, true)
    exact ⟨p, congrArg Prod.fst hp⟩
  rw [Nat.card_congr (Equiv.ofBijective _ hP), Nat.card_prod, Nat.card_sum, G.card_triangles, h,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  omega

end Gluing

end LatticeConjectures.DualCellulation
