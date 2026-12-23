/-
The complex of a closed braid as a numbered gluing with marked edges.
-/
import Canon.Lemmas.FurtherTheory.BraidTables.Lookup
import Canon.Lemmas.FurtherTheory.MarkedGluing.Comparison

/-!
# The complex of a closed braid as a numbered gluing

A numbered gluing that agrees with the evaluated tables of a closed braid has the space of the
complex of the braid, and its marked edges form the link.

## Main definitions

* `FurtherTheory.BraidTables.Lookup.IsTable`: a numbered gluing agrees with the tables.

## Main results

* `FurtherTheory.BraidTables.Lookup.IsTable.exists_homeomorph`: the pair of the glued space and the
  marked edges is that of the complex and its link.
-/

noncomputable section

open TuraevViro QuantumHyperbolic QuantumHyperbolic.BraidComplex

namespace FurtherTheory.BraidTables

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {N : ℕ}

namespace Lookup

/-- The numbered gluing `G` has the gluings and the link edges of the evaluated tables of a closed
braid, the tetrahedra being numbered by `ν`. -/
def IsTable (D : Lookup w) (ν : Tet w → Fin N) (G : MarkedGluing N) : Prop :=
  (∀ (f : Face w) (s : Bool),
    G.next (ν (D.toSide (f, s)).1) (D.toSide (f, s)).2 = ν (D.toSide (f, !s)).1 ∧
      ∀ c, G.perm (ν (D.toSide (f, s)).1) (D.toSide (f, s)).2 c =
        Equiv.swap (D.toSide (f, s)).2 (D.toSide (f, !s)).2 c) ∧
    ∀ (t : Tet w) (a b : Fin 4), G.mark (ν t) a b = true ↔
      ∃ p : Fin 3 × Bool, (pairEdge p).1 = {a, b} ∧ D.isMarked t p = true

variable {D : Lookup w} {ν : Tet w ≃ Fin N} {G : MarkedGluing N}

/-- The numbered gluing is that of the complex. -/
theorem IsTable.isModel (h : D.IsTable ν G) (hD : D.IsCorrect) :
    G.IsModel (side w) (BraidComplex.perm w) ν := by
  intro f s
  obtain ⟨h1, h2⟩ := h.1 f s
  rw [toSide_eq hD, toSide_eq hD]
  refine ⟨h1, fun c => ?_⟩
  rw [h2, BraidComplex.perm, toSide_eq hD, toSide_eq hD]
  cases s
  · rfl
  · rw [Equiv.swap_comm]
    rfl

/-- **The pair of the glued space and the marked edges** is that of the complex and its link. -/
theorem IsTable.exists_homeomorph (h : D.IsTable ν G) (hD : D.IsCorrect)
    (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k) {M : Type*} [TopologicalSpace M]
    (φ : GluedSpace (side w) (BraidComplex.perm w) (fun _ _ => False) ≃ₜ M) :
    ∃ ψ : G.Space ≃ₜ M, ψ '' G.markedSet = linkSet w φ := by
  set η := (h.isModel hD).homeomorph (perm_apex w)
  refine ⟨η.symm.trans φ, ?_⟩
  ext p
  rw [mem_linkSet_iff hD hgen]
  constructor
  · rintro ⟨_, ⟨k, x, a, b, hm, hx, rfl⟩, rfl⟩
    obtain ⟨t, rfl⟩ := ν.surjective k
    obtain ⟨q, hq, hm⟩ := (h.2 t a b).1 hm
    refine ⟨t, pairEdge q, by rwa [show edgePair (pairEdge q) = q from edgePair.right_inv q],
      ⟨x.1, x.2, fun _ => False.elim⟩, fun i hi => hx i ?_ ?_,
      congrArg φ (η.injective (Eq.trans rfl (η.apply_symm_apply _).symm))⟩
    · rintro rfl
      simp [hq] at hi
    · rintro rfl
      simp [hq] at hi
  · rintro ⟨t, s, hm, x, hx, rfl⟩
    obtain ⟨a, b, -, hs⟩ := Finset.card_eq_two.1 s.2
    refine ⟨η (Quot.mk _ ⟨t, x⟩), ⟨ν t, ⟨x.1, x.2.1⟩, a, b,
      (h.2 t a b).2 ⟨edgePair s, ?_, hm⟩, fun c hc hd => hx c (by simp [hs, hc, hd]), rfl⟩,
      congrArg φ (η.symm_apply_apply _)⟩
    rw [show pairEdge (edgePair s) = s from edgePair.left_inv s, hs]

end Lookup

end FurtherTheory.BraidTables

end
