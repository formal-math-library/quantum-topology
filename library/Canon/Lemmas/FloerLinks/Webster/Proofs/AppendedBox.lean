/-
Crossed cups at the left end of a row, from crossed boxes.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.CrossedBeside
import Canon.Lemmas.FloerLinks.Webster.Moves.CrossedCupBlocks

/-!
# A crossed box with strands appended

If the crossing of the ends of every box exchanges them up to a shift, then in every block the
crossed cup at the left end of a row is the reversed cup, with the shift of the box of the label
of its left end (Webster, Proposition 7.11).

## Main results

* `FloerLinks.Webster.hasCrossedCupBlocks_of_isCrossedBox`
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} [NeZero D]
  {w : List I}

/-- **Crossed boxes with strands appended give crossed cups in every block.** -/
theorem hasCrossedCupBlocks_of_isCrossedBox (hw : C.IsLongestWord w)
    (hres : ∀ {m : ℕ} (ls : Fin m → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    {a t : (I → ℕ) → ℤ} (hbox : ∀ μ, IsCrossedBox C Q D w μ (a μ) (t μ)) :
    HasCrossedCupBlocks C k Q w D (fun x => a (labels C w (fun _ : Fin 1 => x) 0))
      fun x => t (labels C w (fun _ : Fin 1 => x) 0) := by
  intro n r i j hi hj h e hg ν K₁ K₂ K₃ hK₁ hK₂ hK₃
  obtain rfl : j = 0 := Fin.ext hj
  exact CupFirst.nonempty_cup_comp_crossing_iso hw hres (labels C w r) hi ν (labels_arc hw h)
    (hbox _) e hg hK₁ hK₂ hK₃

end FloerLinks.Webster

end
