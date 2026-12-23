/-
A diagram with an isolated chord has a chord: functionals that see only the diagram without chords.
-/
import Canon.Lemmas.ChordDiagram.OrderFunctional

/-!
# The one-term relations and the diagram without chords

A chord diagram with an isolated chord has at least one chord.  So the linear functional that is `1`
on the diagrams without chords and `0` on all others vanishes on the one-term relations; it vanishes
on the four-term relations because these are homogeneous.

## Main results

* `Published3.order_ne_zero_of_hasIsolatedChord`: a diagram with an isolated chord has a chord.
* `Published3.fourTerm_sup_oneTerm_le_ker_order`: the functional vanishes on all the relations.
-/

namespace Published3

open ChordDiagram

variable {k : ℕ}

/-- A chord diagram with an isolated chord has at least one chord. -/
theorem order_ne_zero_of_hasIsolatedChord {D : OnCircles k} (h : D.HasIsolatedChord) :
    D.order ≠ 0 := by
  obtain ⟨w, hw, c, a, -, u, -, v, -, hc, -⟩ := h
  have hlen : 2 ≤ ∑ c', (w c').length := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun c' => (w c').length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ c))
    rw [hc, List.length_cons, List.length_append, List.length_cons]
    omega
  have hle : (∑ c', (w c').length) / 2 ≤ D.order :=
    Finset.le_sup (f := fun w : Fin k → List ℕ => (∑ c', (w c').length) / 2) hw
  omega

/-- The linear functional on the free module on the chord diagrams that is `1` on the diagrams
without chords and `0` on the others vanishes on the four-term and the one-term relations. -/
theorem fourTerm_sup_oneTerm_le_ker_order (R : Type*) [CommRing R] (k : ℕ) :
    fourTerm R k ⊔ oneTerm R k ≤ LinearMap.ker
      (Finsupp.linearCombination R fun D : OnCircles k => if D.order = 0 then (1 : R) else 0) := by
  refine sup_le (fourTerm_le_ker_linearCombination_order R k fun n => if n = 0 then 1 else 0)
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨D, hD, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single,
    if_neg (order_ne_zero_of_hasIsolatedChord hD), smul_zero]

end Published3
