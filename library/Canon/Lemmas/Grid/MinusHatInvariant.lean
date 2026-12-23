/-
The relation `Grid.Diagram.MinusHatEquiv` between marked grid diagrams is invariant under the
grid moves.
-/
import Canon.Lemmas.Grid.CommutationMinusHat
import Canon.Lemmas.Grid.MoveInvariantGlue
import Canon.Lemmas.Grid.RemarkMinusHat
import Canon.Lemmas.Grid.StabilizationXMinusHat

/-!
# The grid moves and the minus and hat grid homology

The relation `Grid.Diagram.MinusHatEquiv` between marked grid diagrams is invariant under the
grid moves (`Grid.Diagram.isMoveInvariant_minusHatEquiv`): it holds between a validly marked
diagram and itself with other signs or another marking, its transpose, a cyclic permutation, a
commutation of two adjacent columns and a stabilization next to an `X`.  Hence it holds between
two validly labelled diagrams joined by labelled grid moves
(`Grid.Diagram.IsMoveInvariant.of_lMove`, `Grid.Diagram.IsMoveInvariant.of_lMoveEquiv`).
-/

namespace Grid

namespace Diagram

variable {l : ℕ}

/-- **The relation `MinusHatEquiv` is invariant under the grid moves.** -/
theorem isMoveInvariant_minusHatEquiv (k : Type*) [CommRing k] :
    IsMoveInvariant (l := l) k (fun G G' m m' e e' S S' => G.MinusHatEquiv k G' m m' e e' S S')
    where
  symm h := h.symm
  trans h h' _ _ := h.trans h'
  of_isSignFunction G m e _ _ _ hS₁ hS₂ := minusHatEquiv_of_isSignFunction G m e hS₁ hS₂
  of_comp_eq G _ _ e hme hme₂ _ hS :=
    minusHatEquiv_of_comp_eq G
      (fun a b hab => by
        have h := congrArg e hab
        simp only [Function.comp_apply] at h
        rwa [hme, hme] at h)
      (fun i => e.injective (by rw [hme, hme₂])) e hS
  of_transpose e e' eT eT' heT heT' _ _ _ _ _ _ hS hS' hT hT' h :=
    ((minusHatEquiv_transpose _ _ e eT heT hS hT).trans h).trans
      (minusHatEquiv_transpose _ _ e' eT' heT' hS' hT').symm
  of_finCycle a b hO hX m e e' hee' _ _ _ hS hS' :=
    minusHatEquiv_of_finCycle a b hO hX m e e' hee' hS hS'
  of_swap hij harc hO hX _ e e' hee' hme _ _ hS hS' :=
    minusHatEquiv_of_swap hij harc hO hX (fun a b hab => by rw [← hme a, ← hme b, hab]) e e'
      hee' hS hS'
  of_stabilizationX hr hc hO hX hOp hXp _ e e' hee' hme _ _ hS hS' :=
    minusHatEquiv_of_stabilizationX hr hc hO hX hOp hXp
      (fun a b hab => by rw [← hme a, ← hme b, hab]) e e' hee' hS hS'

end Diagram

end Grid
