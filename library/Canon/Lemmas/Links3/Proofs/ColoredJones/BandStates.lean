/-
The states of a band of strands label the standard basis of a tensor product of irreducible modules.
-/
import Canon.Lemmas.ColoredJones.Tail.BandKernel
import Canon.Published3.QuantumSl2.BandState

/-!
# The states of a band of coloured strands

In the state sums for the coloured Jones polynomial a state of a band of strands is a nested pair of
numbers, one for each colour of a list; officially it is a family of such numbers, and labels a
basis vector of a tensor product of irreducible modules of quantum `sl₂`.  A number counts from the
vector of lowest weight in the one case, and from the vector of highest weight in the other.

## Main results

* `Published3.Links.BandStates.equiv`: the states correspond one to one.
* `Published3.Links.BandStates.bandWeight_equiv`: they have the same weight.
-/

namespace Published3.Links.BandStates

open Diagram.PD

/-- **The states of a band agree**: a state of a band, as a nested pair of numbers, is an official
state of it.  The numbers are replaced by their complements, since `0` stands for the vector of
lowest weight in the one case and for the vector of highest weight in the other. -/
def equiv : ∀ L : List ℕ, BandState L ≃ QuantumSl2.BandState L.get
  | [] => Equiv.ofUnique Unit ((i : Fin 0) → Fin (([] : List ℕ).get i + 1))
  | j :: L => (Fin.revPerm.prodCongr (equiv L)).trans
      (Fin.consEquiv fun i : Fin (L.length + 1) => Fin ((j :: L).get i + 1))

/-- The number of the first strand is replaced by its complement. -/
theorem equiv_cons_zero (j : ℕ) (L : List ℕ) (s : BandState (j :: L)) :
    equiv (j :: L) s (0 : Fin (L.length + 1)) = s.1.rev :=
  rfl

/-- The numbers of the other strands are those of the rest of the band. -/
theorem equiv_cons_succ (j : ℕ) (L : List ℕ) (s : BandState (j :: L)) (i : Fin L.length) :
    equiv (j :: L) s i.succ = equiv L s.2 i :=
  rfl

/-- **The weights of the states agree**: the weight of a state of a band is the weight of the basis
vector with this label. -/
theorem bandWeight_equiv : ∀ (L : List ℕ) (s : BandState L),
    QuantumSl2.bandWeight (equiv L s) = bandCharge L s
  | [], _ => rfl
  | j :: L, s => by
    have h : QuantumSl2.bandWeight (equiv (j :: L) s) =
        ((j : ℤ) - 2 * (s.1.rev : ℕ)) + QuantumSl2.bandWeight (equiv L s.2) :=
      Fin.sum_univ_succ fun i : Fin (L.length + 1) =>
        (((j :: L).get i : ℕ) : ℤ) - 2 * (equiv (j :: L) s i : ℕ)
    have hs := s.1.isLt
    rw [h, bandWeight_equiv L s.2, bandCharge, Fin.val_rev]
    omega

end Published3.Links.BandStates
