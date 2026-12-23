/-
Linear problems with punctures that hang at each other in a chain.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Building

/-!
# Chains of linear problems

When discs with two positive punctures break, each disc may hang at the last puncture of the one
before it.  The linear problem of a disc near such a chain is near those of the discs of the chain,
each in its own coordinate.

## Main definitions

* `KnotContact.DiscProblem.Chain P`: the punctures that remain when each of the problems `P i` hangs
  at the last puncture of the one before it.
* `KnotContact.DiscProblem.Chain.problem`, `KnotContact.DiscProblem.Chain.IsChained`: the problems
  that are near all of them.
-/

noncomputable section

namespace KnotContact.DiscProblem

variable {m : ℕ}

/-- The problem `P (i + 1)` hangs at the last puncture of the problem `P i`; the other punctures
remain, in the order of the problems. -/
structure Chain (P : Fin (m + 1) → DiscProblem) where
  /-- The number of punctures. -/
  arity : ℕ
  /-- Where they come from. -/
  source : Fin arity → Σ i, Fin (P i).arity
  lt_of_lt : ∀ l l', l < l' → (source l).1 < (source l').1 ∨
    (source l).1 = (source l').1 ∧ ((source l).2 : ℕ) < (source l').2
  range_source : Set.range source = {x | x.1 = Fin.last m ∨ (x.2 : ℕ) + 1 < (P x.1).arity}

namespace Chain

variable {P : Fin (m + 1) → DiscProblem} (G : Chain P)

/-- The problem with the punctures `a`, the boundary condition `F` and the term of order zero `B`,
and with added unknowns for all problems, whose images are `φ`. -/
def problem (a : Fin G.arity → ℝ) (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (B : ℂ → Vec →L[ℝ] Vec)
    (φ : ∀ i, Fin (P i).unknowns → ℂ → Vec) : DiscProblem where
  arity := G.arity
  puncture := a
  frame := F
  potential := B
  radial := (P 0).radial
  unknowns := ∑ i, (P i).unknowns
  image j := φ (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2

/-- In the coordinate `(z - y i) / lam i` the data of the problem are within `η` of those of `P i`,
inside the half circle about `y i` and outside that about `y (i + 1)`; the radii of the half circles
are `ρ`.  The places of the punctures of `P i` are `b i`, and `X i` is a marking of `P i`. -/
structure IsChained (X : Fin (m + 1) → Finset ℂ) (t η : ℝ) (y lam : Fin (m + 1) → ℝ) (ρ : Fin m → ℝ)
    (b : ∀ i, Fin (P i).arity → ℝ) (a : Fin G.arity → ℝ) (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec)
    (B : ℂ → Vec →L[ℝ] Vec) (φ : ∀ i, Fin (P i).unknowns → ℂ → Vec) : Prop where
  strictMono : StrictMono a
  pos : ∀ i, 0 < lam i
  zero : y 0 = 0 ∧ lam 0 = 1
  lam_le : ∀ i : Fin m, lam i.succ ≤ η * ρ i
  radius_le : ∀ i : Fin m, ρ i ≤ η * lam i.castSucc
  eq_puncture : ∀ l, b (G.source l).1 (G.source l).2 = a l
  eq_centre : ∀ (i : Fin m) (l : Fin (P i.castSucc).arity), (l : ℕ) + 1 = (P i.castSucc).arity →
    b i.castSucc l = y i.succ
  isNearOn : ∀ i, (P i).IsNearOn (X i) {z | (∀ j, Fin.succ j = i → lam i * ‖z‖ ≤ ρ j) ∧
    ∀ j, Fin.castSucc j = i → ρ j ≤ ‖y i + lam i * z - y j.succ‖} t η
    (fun l => (b i l - y i) / lam i) (fun s => F (y i + lam i * s))
    fun z => lam i • B (y i + lam i * z)
  image : ∀ i l, IsNearImage η ((P i).image l) fun z => φ i l (y i + lam i * z)

end Chain

end KnotContact.DiscProblem

end
