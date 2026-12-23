import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Diagram
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Bending
import Canon.Published3.TemperleyLieb.Bending

/-!
# Bending all top strands down

The proofs bend the top strands of a planar matching down to the right by stacking nested caps on
it. The official bending moves the boundary points around the right side of the strip, for any
numbers of points before and after.

## Main results

* `matchingEquiv_bend`: bending down all top strands is the official bending.
-/

namespace Published2.Links.TemperleyLieb

open Canon

variable {n m : ℕ}

/-- Bending all top strands of a planar matching down to the right is the official bending on the
right to no top points, for all numbers of points. -/
theorem matchingEquiv_bend (D : PlanarMatching n m) :
    matchingEquiv (n + m) 0 D.bend =
      Published3.TemperleyLieb.bend (Nat.add_zero (n + m)).symm (matchingEquiv n m D) := by
  let e (n m : ℕ) : Fin n ⊕ Fin m ≃ Fin (n + m) :=
    (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv
  have he (y : Fin n ⊕ Fin m) : e (n + m) 0 (.inl (PlanarMatching.bentPoint y)) = e n m y := by
    refine Fin.ext ?_
    rcases y with i | j
    · simp [e, PlanarMatching.bentPoint]
    · simp [e, PlanarMatching.bentPoint]
      omega
  refine Subtype.ext (funext fun x => ?_)
  rcases x with i | j
  · obtain ⟨y, rfl⟩ := PlanarMatching.bentPoint_surjective i
    rw [matchingEquiv_val, PlanarMatching.bend_partner]
    change _ = (e (n + m) 0).symm (e n m (D.partner ((e n m).symm (e (n + m) 0 _))))
    rw [he, Equiv.symm_apply_apply, ← he, Equiv.symm_apply_apply]
  · exact j.elim0

end Published2.Links.TemperleyLieb
