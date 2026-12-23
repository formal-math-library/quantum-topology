/-
The state sum of a partially read sliced diagram, as a sum over the indices of its crossings.
-/
import Canon.Lemmas.Hopf.ArcWeight
import Canon.Lemmas.Hopf.EventWord
import Canon.Lemmas.Hopf.TangleScan

/-!
# The state sum of a scan state

Let the two-tensor `R` be written as `∑ j, aP j ⊗ bP j` and its inverse as `∑ j, aN j ⊗ bN j`.
The state sum of the part of a sliced diagram read by the scan (`Diagram.Sliced.scan`) is then a
sum over the choices `f` of an index for every crossing read so far, of the products of the
weights of the arcs and of the closed components.

## Main definitions

* `Hopf.litOf k κ aP bP aN bN f`: the element carried by an event, for the choice `f` of indices.
* `Hopf.scanSum ρ κ aP bP aN bN st`: the state sum of the scan state `st`, as a function of the
  states of the places of the boundary.
-/

namespace Hopf

open Diagram Diagram.Sliced

variable (k : Type*) {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {n : ℕ} {J : Type*}

/-- The element carried by an event when the crossing number `c` is given the index `f c`: see
`Hopf.evLit`. -/
def litOf (κ : A) (aP bP aN bN : J → A) {cnt : ℕ} (f : Fin cnt → J) : Event → A :=
  evLit k κ (legAt aP f) (legAt bP f) (legAt aN f) (legAt bN f)

variable {k}

/-- The state sum of a state of the scan: the sum, over the choices of an index for each of the
crossings read so far, of the product of the weights of the closed components and of the arcs. -/
def scanSum [Fintype J] (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (κ : A) (aP bP aN bN : J → A)
    (st : ScanState) (l : ℕ → Bool × Fin n) : k :=
  ∑ f : Fin st.2.2 → J,
    (st.2.1.map (loopWeight ρ (litOf k κ aP bP aN bN f))).prod *
      arcsWeight ρ (litOf k κ aP bP aN bN f) st.1 l

/-- The state sum of the state of the scan before anything is read is `1`. -/
theorem scanSum_nil [Fintype J] (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (κ : A)
    (aP bP aN bN : J → A) (l : ℕ → Bool × Fin n) :
    scanSum ρ κ aP bP aN bN ([], [], 0) l = 1 := by
  simp [scanSum]

end Hopf
