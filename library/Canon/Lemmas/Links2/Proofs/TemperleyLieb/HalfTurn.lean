import Canon.Lemmas.Links2.Proofs.TemperleyLieb.CapRelations
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Diagram
import Canon.Published2.TemperleyLieb.HalfTurn

/-!
# Half turns of diagrams

A planar matching turned in the plane by 180 degrees, in the sense of the proofs, is the official
half turn of its diagram. A cap turns to the cup at the same place counted from the right.

## Main results

* `matchingEquiv_rotate`: the half turn of a planar matching is the official one.
* `capAt_rotate`, `cupAt_rotate`: the half turns of caps and cups.
-/

namespace Published2.Links.TemperleyLieb

open Canon Sum

variable {n m : ℕ}

/-- A planar matching turned by a half turn is the official half turn of its diagram, for all
numbers of points. -/
theorem matchingEquiv_rotate (D : PlanarMatching n m) :
    matchingEquiv m n D.rotate = Published2.TemperleyLieb.halfTurn (matchingEquiv n m D) := by
  refine Subtype.ext (funext fun x => ?_)
  have hx : x.swap.map Fin.rev Fin.rev = TemperleyLiebB.rotEquiv m n x := by cases x <;> rfl
  have hy (y : Fin n ⊕ Fin m) :
      (y.map Fin.rev Fin.rev).swap = TemperleyLiebB.rotEquiv n m y := by cases y <;> rfl
  exact (hy _).trans (congrArg (fun z => TemperleyLiebB.rotEquiv n m (D.partner z)) hx)

/-- Turned by a half turn, a cup is the cap at the same place counted from the right. -/
theorem cupAt_rotate (i : Fin (n + 1)) :
    (PlanarMatching.cupAt i).rotate = PlanarMatching.capAt i.rev := by
  refine eq_capAt fun j => ?_
  have h : PlanarMatching.skipEquiv i.rev (inr j) =
      (PlanarMatching.skipEquiv i (inr j.rev)).rev := Fin.ext <| by
    simp only [PlanarMatching.skipEquiv_inr, Fin.val_rev]
    split_ifs <;> omega
  rw [h]
  simp [PlanarMatching.rotate, PlanarMatching.cupAt_partner_inl]

/-- Turned by a half turn, a cap is the cup at the same place counted from the right. -/
theorem capAt_rotate (i : Fin (n + 1)) :
    (PlanarMatching.capAt i).rotate = PlanarMatching.cupAt i.rev := by
  rw [← PlanarMatching.rotate_rotate (PlanarMatching.cupAt i.rev), cupAt_rotate, Fin.rev_rev]

/-- Vertical strands stay the same when they are turned by a half turn. -/
theorem id_rotate (n : ℕ) : (PlanarMatching.id n).rotate = PlanarMatching.id n := by
  refine PlanarMatching.ext (funext fun x => ?_)
  cases x <;> simp [PlanarMatching.rotate]

end Published2.Links.TemperleyLieb
