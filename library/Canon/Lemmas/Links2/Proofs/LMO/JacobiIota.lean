/-
The map `j_n` of Le, Murakami and Ohtsuki on Jacobi diagrams and the official map on chord diagrams.
-/
import Canon.Aarhus.Proofs.FramingLiftPairs
import Canon.Lemmas.Jacobi.Unfuse

/-!
# The map of Le, Murakami and Ohtsuki on Jacobi diagrams

The proofs extend the map `ι_n` of Le, Murakami and Ohtsuki from chord diagrams on circles to all
Jacobi diagrams on intervals and circles.  The extension is the only linear map that takes the
values of the official map `LMO.iota` on the chord diagrams.

## Main results

* `Published2.Links.LMO.eq_jMap_iff`
-/

open Jacobi Aarhus

namespace Published2.Links.LMO

variable {R : Type} [CommRing R] [Algebra ℚ R] {k : ℕ} {κ : Fin k → SiteKind}

/-- The chords of a Jacobi diagram without trivalent vertices can be numbered. -/
theorem exists_isChordNaming (D : TangleDiagram (Fin k)) [IsEmpty D.V] :
    ∃ c : D.L → ℕ, IsChordNaming D c := by
  classical
  have hp : ∀ l, ∃ l', D.graph.pair (Sum.inr l) = Sum.inr l' := fun l => by
    rcases h : D.graph.pair (Sum.inr l) with ⟨v, -⟩ | l'
    · exact isEmptyElim v
    · exact ⟨l', rfl⟩
  choose p hp using hp
  have hpp : ∀ l, p (p l) = l := fun l => Sum.inr_injective (by rw [← hp, ← hp, D.graph.pair_pair])
  obtain ⟨e, he⟩ : ∃ e : D.L → ℕ, e.Injective :=
    ⟨_, Fin.val_injective.comp (Fintype.equivFin D.L).injective⟩
  refine ⟨fun l => min (e l) (e (p l)), fun l l' hne => ?_⟩
  rw [hp, Sum.inr.injEq]
  change min (e l) (e (p l)) = min (e l') (e (p l')) ↔ _
  constructor
  · intro h
    have h1 : e l ≠ e l' := he.ne hne
    have h2 : e (p l) ≠ e (p l') := fun h => hne (by rw [← hpp l, he h, hpp])
    rcases (by omega : e l = e (p l') ∨ e (p l) = e l') with h | h
    · rw [he h, hpp]
    · exact he h
  · rintro rfl
    rw [hpp, min_comm]

/-- **The map `j_n` of the proofs is the official map `ι_n` on chord diagrams.**  Let the skeleton
consist of `k` intervals and circles.  A linear map from the Jacobi diagrams on it to the trivalent
graphs is the map `LMO.jMap` of the proofs, a circle without vertices counting `-2n`, exactly when
it sends each diagram `D` without trivalent vertices to the value of the official `LMO.iota` on the
chord diagram of `D` on `k` circles; the intervals are closed for this.  Here `c` names the ends of
the chords of `D`, and the chord diagram is given by the names along each component. -/
theorem eq_jMap_iff (n : ℕ) (hκ : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle)
    (F : TangleSpace R κ →ₗ[R] Space R Empty) :
    F = _root_.LMO.jMap R κ (-2 * n) n hκ ↔
      ∀ (D : TangleDiagram (Fin k)) (c : D.L → ℕ), IsEmpty D.V → IsChordNaming D c →
        F (TangleSpace.of R κ D) =
          _root_.LMO.iota R n k (ChordDiagram.Space.ofWords R fun i => (D.legs i).map c) := by
  have key (D : TangleDiagram (Fin k)) (c : D.L → ℕ) (hD : IsEmpty D.V) (hc : IsChordNaming D c) :
      _root_.LMO.jMap R κ (-2 * n) n hκ (TangleSpace.of R κ D) =
        _root_.LMO.iota R n k (ChordDiagram.Space.ofWords R fun i => (D.legs i).map c) := by
    rw [_root_.LMO.jMap_of, ChordDiagram.Space.ofWords_of_isCode R (isCode_map_legs D hc),
      _root_.LMO.jValue_eq_withLoop _ n D c hc]
    rfl
  refine ⟨fun h => h ▸ key, fun h => TangleSpace.hom_ext fun D => ?_⟩
  refine LinearMap.eqOn_span (fun x hx => ?_) (TangleSpace.of_mem_span_isEmpty hκ D)
  obtain ⟨E, hE, rfl⟩ := hx
  obtain ⟨c, hc⟩ := exists_isChordNaming E
  exact (h E c hE hc).trans (key E c hE hc).symm

end Published2.Links.LMO
