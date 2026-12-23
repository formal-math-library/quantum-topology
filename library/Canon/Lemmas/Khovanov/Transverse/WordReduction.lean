/-
Positively Markov equivalent braids and elementary moves on closed braid words.
-/
import Canon.Braid.PositiveStabilisation
import Canon.Lemmas.Braid.ClosureDiagram.Moves
import Canon.Lemmas.Braid.WordInvariant

/-!
# Elementary moves between words of positively Markov equivalent braids

Plamenevskaya's reduction: a function on braid words that is unchanged by cyclic rotation, by the
cancellation of a letter against its inverse, by the exchange of two far generators, by the
relation `σ i σ j (σ i)⁻¹ = (σ j)⁻¹ σ i σ j` and by positive stabilisation, each at the end of a
word, takes the same value on words of positively Markov equivalent braids.  The relation with
three positive letters follows from the one with a negative letter and cancellations.

## Main results

* `Braid.BraidGroup.wordInvariant_braid_of_negative`: the positive braid relation.
* `Braid.eq_of_positiveMarkovEquiv`: the criterion.
-/

namespace Braid

namespace BraidGroup

/-- A function on words that is unchanged by rotation, by cancellation and by the relation
`σ i σ j (σ i)⁻¹ = (σ j)⁻¹ σ i σ j` at the end of a word is unchanged by the braid relation with
three positive letters. -/
theorem wordInvariant_braid_of_negative {m : ℕ} {X : Type*} (cl : List (Fin m × Bool) → X)
    (rot : ∀ x w, cl (x :: w) = cl (w ++ [x]))
    (red : ∀ w i b, cl (w ++ [(i, b), (i, !b)]) = cl w) {i j : Fin m}
    (neg : ∀ w, cl (w ++ [(i, true), (j, true), (i, false)]) =
      cl (w ++ [(j, false), (i, true), (j, true)]))
    (w : List (Fin m × Bool)) :
    cl (w ++ [(i, true), (j, true), (i, true)]) = cl (w ++ [(j, true), (i, true), (j, true)]) := by
  set L := wordInvariantLift cl rot red
  have hL : ∀ v, L (FreeGroup.mk v) = cl v := fun _ => rfl
  set a := FreeGroup.of i with ha
  set b := FreeGroup.of j with hb
  have hneg : ∀ g, L (g * (a * b * a⁻¹)) = L (g * (b⁻¹ * a * b)) := by
    intro g
    induction g using Quot.inductionOn with
    | _ u =>
      have h1 : FreeGroup.mk u * (a * b * a⁻¹) =
          FreeGroup.mk (u ++ [(i, true), (j, true), (i, false)]) := by
        simp [ha, hb, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev, FreeGroup.mul_mk]
      have h2 : FreeGroup.mk u * (b⁻¹ * a * b) =
          FreeGroup.mk (u ++ [(j, false), (i, true), (j, true)]) := by
        simp [ha, hb, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev, FreeGroup.mul_mk]
      simp only [FreeGroup.quot_mk_eq_mk]
      rw [h1, h2, hL, hL]
      exact neg u
  have hw : ∀ x y z : Fin m, FreeGroup.mk (w ++ [(x, true), (y, true), (z, true)]) =
      FreeGroup.mk w * (FreeGroup.of x * FreeGroup.of y * FreeGroup.of z) := fun x y z => by
    simp [FreeGroup.of, FreeGroup.mul_mk]
  rw [← hL, ← hL, hw, hw]
  calc L (FreeGroup.mk w * (a * b * a))
      = L (FreeGroup.mk w * b * (b⁻¹ * a * b) * a) := by congr 1; group
    _ = L (a * (FreeGroup.mk w * b) * (b⁻¹ * a * b)) := by
      rw [mul_assoc a]
      exact wordInvariantLift_mul_comm cl rot red _ a
    _ = L (a * (FreeGroup.mk w * b) * (a * b * a⁻¹)) := (hneg _).symm
    _ = L (FreeGroup.mk w * b * (a * b * a⁻¹) * a) := by
      rw [mul_assoc a]
      exact wordInvariantLift_mul_comm cl rot red a _
    _ = L (FreeGroup.mk w * (b * a * b)) := by congr 1; group

end BraidGroup

variable {X : Type*} (cl : ∀ n, List (Fin (n - 1) × Bool) → X)
  (rot : ∀ n x w, cl n (x :: w) = cl n (w ++ [x]))
  (red : ∀ n w i b, cl n (w ++ [(i, b), (i, !b)]) = cl n w)
  (comm : ∀ n w (i j : Fin (n - 1)), i.val + 2 ≤ j.val →
    cl n (w ++ [(i, true), (j, true)]) = cl n (w ++ [(j, true), (i, true)]))
  (tri : ∀ n w (i j : Fin (n - 1)), i.val + 1 = j.val →
    cl n (w ++ [(i, true), (j, true), (i, false)]) = cl n (w ++ [(j, false), (i, true), (j, true)]))
  (stab : ∀ n w (i : Fin (n + 1 - 1)), i.val + 1 = n →
    cl (n + 1) (succWord w ++ [(i, true)]) = cl n w)

include rot red comm tri in
/-- Such a function takes the same value on two words of one braid. -/
theorem eq_of_mk_eq {n : ℕ} {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    cl n w = cl n w' :=
  BraidGroup.wordInvariant (cl n) (rot n) (red n) (comm n)
    (fun v i j hij => BraidGroup.wordInvariant_braid_of_negative (cl n) (rot n) (red n)
      (fun u => tri n u i j hij) v) h

include rot red comm tri in
/-- Such a function takes the same value on words of conjugate braids. -/
theorem eq_of_mk_eq_conj {n : ℕ} {w w' u : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w') = (BraidGroup.mk n (FreeGroup.mk u))⁻¹ *
      BraidGroup.mk n (FreeGroup.mk w) * BraidGroup.mk n (FreeGroup.mk u)) :
    cl n w = cl n w' := by
  have e1 : FreeGroup.mk (u ++ (FreeGroup.invRev u ++ w)) = FreeGroup.mk w := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_inv_cancel_left]
  have e2 : BraidGroup.mk n (FreeGroup.mk ((FreeGroup.invRev u ++ w) ++ u)) =
      BraidGroup.mk n (FreeGroup.mk w') := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, map_mul, map_mul, map_inv, h]
  exact ((eq_of_mk_eq cl rot red comm tri (congrArg (BraidGroup.mk n) e1)).symm.trans
    (BraidGroup.wordInvariant_rotate (cl n) (rot n) u _)).trans
      (eq_of_mk_eq cl rot red comm tri e2)

include rot red comm tri stab in
/-- Such a function takes the same value on words of a braid and of its positive
stabilisation. -/
theorem eq_of_isPositiveStabilisation {x y : Σ n, BraidGroup n}
    (h : PositiveMarkovMove x y) (w : List (Fin (x.1 - 1) × Bool))
    (w' : List (Fin (y.1 - 1) × Bool)) (hw : BraidGroup.mk x.1 (FreeGroup.mk w) = x.2)
    (hw' : BraidGroup.mk y.1 (FreeGroup.mk w') = y.2) : cl x.1 w = cl y.1 w' := by
  obtain ⟨n, β⟩ := x
  obtain ⟨i, hi, rfl⟩ := h
  refine (stab n w i hi).symm.trans (eq_of_mk_eq cl rot red comm tri ?_)
  rw [mk_succWord_append, if_pos rfl]
  exact (congrArg (fun γ => BraidGroup.inclSucc n γ * BraidGroup.σ (n := n + 1) i) hw).trans
    hw'.symm

include rot red comm tri stab in
/-- **Plamenevskaya's reduction.**  A function on braid words unchanged by the elementary moves
takes the same value on any words of two braids related by conjugations, positive stabilisations
and positive destabilisations. -/
theorem eq_of_positiveMarkovEquiv {x y : Σ n, BraidGroup n} (h : PositiveMarkovEquiv x y) :
    ∀ (w : List (Fin (x.1 - 1) × Bool)) (w' : List (Fin (y.1 - 1) × Bool)),
      BraidGroup.mk x.1 (FreeGroup.mk w) = x.2 → BraidGroup.mk y.1 (FreeGroup.mk w') = y.2 →
        cl x.1 w = cl y.1 w' := by
  induction h with
  | rel x y hxy =>
    intro w w' hw hw'
    rcases hxy with ⟨α, rfl⟩ | hst | hst
    · obtain ⟨u, rfl⟩ := exists_mk_eq α
      exact eq_of_mk_eq_conj cl rot red comm tri (u := u) (hw'.trans (by rw [hw]))
    · exact eq_of_isPositiveStabilisation cl rot red comm tri stab hst w w' hw hw'
    · exact (eq_of_isPositiveStabilisation cl rot red comm tri stab hst w' w hw' hw).symm
  | refl x =>
    intro w w' hw hw'
    exact eq_of_mk_eq cl rot red comm tri (hw.trans hw'.symm)
  | symm x y _ ih =>
    intro w w' hw hw'
    exact (ih w' w hw' hw).symm
  | trans x y z _ _ ihxy ihyz =>
    intro w w' hw hw'
    obtain ⟨v, hv⟩ := exists_mk_eq y.2
    exact (ihxy w v hw hv).trans (ihyz v w' hv hw')

end Braid
