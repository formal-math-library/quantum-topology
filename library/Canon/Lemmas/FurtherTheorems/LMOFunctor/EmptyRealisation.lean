/-
The surgery bracket of a topological realisation of the empty diagram.
-/
import Canon.FiniteTypeFoundations.FiniteType.Realisation
import Canon.Lemmas.Clasper.YSurgery
import Canon.Lemmas.FiniteTypeFoundations.Topology.YGraphClassSurgery
import Canon.FurtherTheorems.LMOFunctor.ClasperBracket

/-!
# Realisations of the empty diagram

The topological realisations of the empty diagram are empty, and have the cobordism as their surgery
bracket.

## Main results

* `FurtherTheorems.LMOFunctor.isClasperBracket_iff_eq_single`.
-/

noncomputable section

namespace FurtherTheorems.LMOFunctor

open Clasper FiniteTypeFoundations

variable {g f : ℕ}

/-- The surgery bracket of a topological realisation of the empty diagram is the cobordism. -/
theorem isClasperBracket_iff_eq_single {M₀ : LagrangianClass g f} {c : yGraphClass M₀}
    {M : Cobordism g f} (hM : Quot.mk _ M = c.1.1) {P : M.InteriorPiece}
    {G : GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {D : Jacobi.Diagram (Fin 0) (Fin 0)} {col : Fin 0 → Fin g ⊕ Fin f}
    (hG : IsTopologicalRealisation D col P G) {x : yGraphClass M₀ →₀ ℚ} :
    IsClasperBracket M₀ P G x ↔ x = Finsupp.single c 1 := by
  obtain ⟨node, ends, χ, -, hd, -, leaf, -⟩ := hG
  have h1 : IsEmpty (Fin G.numLeaves) := leaf.symm.isEmpty
  have h2 : IsEmpty (Fin G.numDiskLeaves) := hd ▸ inferInstance
  have h3 : IsEmpty (Fin G.numNodes) := node.symm.isEmpty
  have h4 : IsEmpty (Fin G.numEdges) := ⟨fun e => isEmptyElim (ends.symm (e, true))⟩
  have hG : G.carrier = ∅ := by simp [GraphClasper.carrier]
  constructor
  · rintro ⟨-, C, U, κ, W, hC, -, hW, rfl⟩
    obtain rfl : C = ∅ := Finset.eq_empty_of_forall_notMem fun K hK => by
      obtain ⟨y, hy, -⟩ := (hC K).1 hK
      exact (hG ▸ hy : y ∈ (∅ : Set P.space.carrier))
    obtain ⟨R, hR, h⟩ := hW ∅ subset_rfl
    have he : IsEmpty {e : Fin G.numEdges × Bool //
        ∃ K ∈ (∅ : Finset (Set P.space.carrier)), G.edge e.1 ⊆ K} := ⟨fun e => isEmptyElim e.1.1⟩
    have hc : W ∅ = c := Subtype.ext (Subtype.ext (hR.symm.trans ((Quot.sound
      (h.equivalent_of_isFramedTubes ⟨inferInstance, he.elim, he.elim, he.elim⟩
        (isSurgeryRelBoundary_self_of_isEmpty _ _))).trans hM)))
    simp [hc]
  · rintro rfl
    obtain ⟨ends, twist, χ, hχ⟩ := G.exists_atlas'
    exact ⟨GraphClasper.isAllowable_of_carrier_eq_empty hd hG, ∅, ∅,
      fun e => isEmptyElim e.1, fun _ => c, fun K => by simp [hG],
      ⟨ends, twist, χ, hχ, (Set.iUnion_of_empty _).symm, fun x => isEmptyElim (ends x).1⟩,
      fun p _ => ⟨M, hM, isSurgeryRelBoundary_self_of_isEmpty _ _⟩, by simp⟩

end FurtherTheorems.LMOFunctor

end
