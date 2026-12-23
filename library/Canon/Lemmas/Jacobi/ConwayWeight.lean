import Canon.Jacobi.TangleLift
import Canon.Jacobi.WheelDiagram
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.ConwayState.Iso
import Canon.Lemmas.Jacobi.ConwayState.Ihx
import Canon.Lemmas.Jacobi.ConwayState.Fuse
import Canon.Lemmas.Jacobi.ConwayState.Chord
import Canon.Lemmas.Jacobi.ConwayState.Wheel
import Canon.Lemmas.Jacobi.ConwayState.Vanish
import Canon.Lemmas.Jacobi.LegFreeVertex
import Canon.Lemmas.Jacobi.OfChordDiagram

/-!
# The Alexander–Conway weight system on the space of closed diagrams

The state sum `Jacobi.TangleDiagram.conwayState` respects the relations of the space of closed
diagrams and gives the linear functional `Jacobi.conwayWeight`. On a chord diagram it is `1` if
smoothing all the chords leaves one circle and `0` otherwise. It vanishes on the connected
diagrams of degree `n` with fewer than `n` legs and is `-2` on the wheels with an even number of
spokes.

## Main results

* `Jacobi.conwayWeight`: the functional.
* `Jacobi.conwayWeight_ofChordDiagram`: its values on chord diagrams.
* `Jacobi.conwayWeight_eq_zero_of_mem_primitiveFiltration`: it vanishes on `P_n^(n-1)`.
* `Jacobi.conwayWeight_closedWheel`: its value `-2` on the wheel `w_(2m)`.
-/

noncomputable section

namespace Jacobi

open TangleDiagram

/-- The Alexander–Conway weight system as a linear functional on the space of closed diagrams:
the class of a diagram goes to its state sum. -/
def conwayWeight (k : Type*) [CommRing k] : ClosedSpace k →ₗ[k] k :=
  TangleSpace.lift (fun D => (D.conwayState : k))
    (fun D E h => by rw [conwayState_iso h])
    (fun D v i j hij => by rw [conwayState_swapSlots D v hij, Int.cast_neg])
    (fun D v w hD hvw => by rw [conwayState_ihx D v w hD hvw, Int.cast_add])
    (fun D s l₁ l₂ p q hpq _ hl => by
      rw [conwayState_fuse D l₁ l₂ p q hpq hl, Int.cast_sub])
    (fun D s ℓ hs _ => by simp at hs)

/-- The value of the weight system on the class of a diagram is the state sum of the
diagram. -/
theorem conwayWeight_of (k : Type*) [CommRing k] (D : TangleDiagram Unit) :
    conwayWeight k (TangleSpace.of k _ D) = (D.conwayState : k) :=
  TangleSpace.lift_of _ _ _ _ _ _ D

/-- The weight system is `1` on a diagram without vertices and without legs. -/
theorem conwayWeight_of_card_eq_zero (k : Type*) [CommRing k] (D : TangleDiagram Unit)
    (h : Fintype.card D.V + Fintype.card D.L = 0) :
    conwayWeight k (TangleSpace.of k _ D) = 1 := by
  rw [conwayWeight_of, conwayState_eq_one_of_card_eq_zero D h, Int.cast_one]

/-- The weight system on a chord diagram: `1` if smoothing all the chords of a Gauss word of the
diagram leaves one circle, and `0` otherwise. -/
theorem conwayWeight_ofChordDiagram (k : Type*) [CommRing k] {w : Fin 1 → List ℕ}
    (hw : ChordDiagram.IsCode w) :
    conwayWeight k (TangleSpace.of k _ (ofChordDiagram (ChordDiagram.OnCircles.mk w hw))) =
      if ∀ x y, (smoothingPerm (w 0) (count_eq_two_of_isCode hw)).SameCycle x y then 1 else 0 := by
  rw [ofChordDiagram_eq_of_chordTangle, conwayWeight_of, conwayState_chordTangle]
  split_ifs <;> simp

/-- The weight system vanishes on the connected closed diagrams of degree `n ≥ 1` with at most
`n - 1` legs. -/
theorem conwayWeight_eq_zero_of_mem_primitiveFiltration (k : Type*) [CommRing k] (n : ℕ)
    (hn : 1 ≤ n) (p : ClosedSpace k) (hp : p ∈ primitiveFiltration k n (n - 1)) :
    conwayWeight k p = 0 := by
  refine Submodule.span_induction ?_ (map_zero _) ?_ ?_ hp
  · rintro _ ⟨D, -, hdeg, hlegs, rfl⟩
    obtain ⟨v, hv⟩ := D.exists_forall_pair_inl hn hdeg hlegs
    rw [conwayWeight_of, conwayState_eq_zero_of_forall_pair_inl D v hv, Int.cast_zero]
  · intro x y _ _ hx hy
    rw [map_add, hx, hy, add_zero]
  · intro c x _ hx
    rw [map_smul, hx, smul_zero]

/-- The weight system is `-2` on the wheel with `2 m` spokes, `m ≥ 1`. -/
theorem conwayWeight_closedWheel (k : Type*) [CommRing k] (m : ℕ) (hm : 1 ≤ m) :
    conwayWeight k (closedWheel k (2 * m)) = -2 := by
  rw [closedWheel, conwayWeight_of, conwayState_wheelDiagram m hm]
  norm_num

end Jacobi
