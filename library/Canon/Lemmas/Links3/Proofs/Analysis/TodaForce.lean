import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Toda
import Canon.Published3.Analysis.TodaLattice

/-!
# The force of a Toda lattice

The equations of the model solutions for the Nahm pole at a knot are written with the force
`-∑ (c a * exp (-2 ⟪h a, q⟫)) • h a`.  This is the official force of a generalised Toda lattice for
the vectors `-2 h a` and the constants `-c a / 2`.

## Main results

* `Published3.Links.kapustinWitten_todaForce_eq`: the two forces agree.
-/

open scoped RealInnerProductSpace

namespace Published3.Links

/-- **The two forces agree** for the vectors `-2 h a` and the constants `-c a / 2`. -/
theorem kapustinWitten_todaForce_eq {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (c : ι → ℝ) (h : ι → V) (q : V) :
    KapustinWitten.todaForce c h q =
      todaForce (fun a => -c a / 2) (fun a => (-2 : ℝ) • h a) q := by
  unfold KapustinWitten.todaForce todaForce
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [real_inner_smul_left, smul_smul]
  congr 1
  ring

end Published3.Links
