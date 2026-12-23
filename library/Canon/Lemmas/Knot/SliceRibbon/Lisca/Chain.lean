/-
Linear chains of weights, their lattices and their continued fractions.
-/
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Linear chains and the pairs of Lisca

A string of integers `a₁, …, aₙ` gives the Gram matrix of a linear chain, with `aᵢ` on the diagonal
and `-1` beside it, and a continued fraction `p / q = a₁ - 1 / (a₂ - ⋯ - 1 / aₙ)`.  This file holds
the vocabulary of the proof that slice two-bridge knots are ribbon: the string embeds when the
chain is the Gram matrix of `n` vectors of `ℤⁿ`, and a pair `(p, q)` is a ribbon pair when it comes
from the three families of fractions `m² / q` by inverting `q` modulo `p` and by `q ↦ p - q`.

## Main definitions

* `Knot.SliceRibbon.Lisca.chainGram`: the Gram matrix of a linear chain.
* `Knot.SliceRibbon.Lisca.Embeds`: the chain is realised by as many vectors of `ℤⁿ` as it has
  entries.
* `Knot.SliceRibbon.Lisca.ncfPair`: numerator and denominator of the continued fraction.
* `Knot.SliceRibbon.Lisca.IsRibbonPair`: the pairs of the ribbon families.
-/

open Matrix

namespace Knot.SliceRibbon.Lisca

/-- The Gram matrix of the linear chain with weights `a`: the weights on the diagonal, `-1` beside
it and `0` elsewhere. -/
def chainGram (a : List ℤ) : Matrix (Fin a.length) (Fin a.length) ℤ := fun i j =>
  if i = j then a.get i else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0

/-- The linear chain with weights `a` is the Gram matrix of as many vectors of the standard
lattice as it has entries. -/
def Embeds (a : List ℤ) : Prop :=
  ∃ M : Matrix (Fin a.length) (Fin a.length) ℤ, M * Mᵀ = chainGram a

/-- Numerator and denominator of the continued fraction `a₁ - 1 / (a₂ - ⋯ - 1 / aₙ)`. -/
def ncfPair : List ℤ → ℤ × ℤ
  | [] => (1, 0)
  | a :: l => (a * (ncfPair l).1 - (ncfPair l).2, (ncfPair l).1)

@[simp] theorem ncfPair_nil : ncfPair [] = (1, 0) := rfl

/-- One step of the continued fraction. -/
@[simp] theorem ncfPair_cons (a : ℤ) (l : List ℤ) :
    ncfPair (a :: l) = (a * (ncfPair l).1 - (ncfPair l).2, (ncfPair l).1) := rfl

/-- The pairs `(p, q)` of the ribbon families: `p = m²` with `q` of one of three shapes, closed
under inverting `q` modulo `p` and under `q ↦ p - q`. -/
inductive IsRibbonPair : ℕ → ℕ → Prop
  | succ {m k : ℕ} (hk : 0 < k) (hkm : k < m) (hc : Nat.Coprime m k) :
      IsRibbonPair (m ^ 2) (m * k + 1)
  | pred {m k : ℕ} (hk : 0 < k) (hkm : k < m) (hc : Nat.Coprime m k) :
      IsRibbonPair (m ^ 2) (m * k - 1)
  | sub_dvd {m d : ℕ} (hd : 1 < d) (hdm : d ∣ 2 * m + 1) (hlt : d * (m - 1) < m ^ 2) :
      IsRibbonPair (m ^ 2) (d * (m - 1))
  | add_dvd {m d : ℕ} (hd : 1 < d) (hdm : d ∣ 2 * m - 1) (hlt : d * (m + 1) < m ^ 2) :
      IsRibbonPair (m ^ 2) (d * (m + 1))
  | sub_odd {m d : ℕ} (hd : 1 < d) (ho : Odd d) (hdm : d ∣ m - 1) (hlt : d * (m - 1) < m ^ 2) :
      IsRibbonPair (m ^ 2) (d * (m - 1))
  | add_odd {m d : ℕ} (hd : 1 < d) (ho : Odd d) (hdm : d ∣ m + 1) (hlt : d * (m + 1) < m ^ 2) :
      IsRibbonPair (m ^ 2) (d * (m + 1))
  | compl {p q : ℕ} (h : IsRibbonPair p q) : IsRibbonPair p (p - q)
  | inv {p q q' : ℕ} (h : IsRibbonPair p q) (h0 : 0 < q') (hlt : q' < p)
      (hmod : q * q' ≡ 1 [MOD p]) : IsRibbonPair p q'

end Knot.SliceRibbon.Lisca
