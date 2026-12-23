import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel

/-!
# The phase of a chain of plaquettes

In the pointed case a chain `σ` of plaquettes moves a chain `z` of edge labels by its boundary and
multiplies it by a phase. The phase is built from a bilinear map `c` on the labels and three
integer matrices: the incidences `bd`, a form `ω` for each plaquette from the intersections on the
ribbon surface, and a form `τ` for each plaquette from the crossings in the upper sheet. Here only
the algebra is done: when the intersections of two boundaries are the antisymmetric part of their
crossings, the phases make a representation of the group of plaquette chains.

## Main definitions

* `LatticeConjectures.PhaseForm.boundary`: the boundary of a chain of plaquettes.
* `LatticeConjectures.PhaseForm.evalForm`: the value of an integer form on a chain of labels.
* `LatticeConjectures.PhaseForm.phase`: the phase, written additively.

## Main statements

* `LatticeConjectures.PhaseForm.phase_add`: the law of a representation.
* `LatticeConjectures.PhaseForm.phase_add_chain`: the dependence on the labels is linear.
* `LatticeConjectures.PhaseForm.phase_of_boundary_eq_zero`: a chain without boundary fixes the
  vacuum.
-/

namespace LatticeConjectures

namespace PhaseForm

variable {P E A L : Type*} [AddCommGroup A] [AddCommGroup L]

/-- The value of an integer form on a chain of labels. -/
def evalForm [Fintype E] (w : E → ℤ) (z : E → A) : A :=
  ∑ e, w e • z e

/-- An integer form is additive in the chain. -/
theorem evalForm_add [Fintype E] (w : E → ℤ) (z z' : E → A) :
    evalForm w (z + z') = evalForm w z + evalForm w z' := by
  simp [evalForm, smul_add, Finset.sum_add_distrib]

/-- An integer form vanishes on the zero chain. -/
theorem evalForm_zero [Fintype E] (w : E → ℤ) : evalForm w (0 : E → A) = 0 := by
  simp [evalForm]

/-- The boundary of a chain of plaquettes, from their integer incidences. -/
def boundary [Fintype P] (bd : P → E → ℤ) (σ : P → A) : E → A :=
  fun e => ∑ p, bd p e • σ p

/-- The boundary is additive. -/
theorem boundary_add [Fintype P] (bd : P → E → ℤ) (σ ρ : P → A) :
    boundary bd (σ + ρ) = boundary bd σ + boundary bd ρ := by
  ext e
  simp [boundary, smul_add, Finset.sum_add_distrib]

/-- The boundary of one plaquette. -/
theorem boundary_single [Fintype P] [DecidableEq P] (bd : P → E → ℤ) (p : P) (s : A) :
    boundary bd (Pi.single p s) = fun e => bd p e • s := by
  ext e
  simp [boundary, Pi.single_apply, Finset.sum_ite_eq']

/-- The value of the form of one plaquette on the boundary of another. -/
def pairing [Fintype E] (bd w : P → E → ℤ) (p q : P) : ℤ :=
  ∑ e, w p e * bd q e

/-- An integer form on a boundary, by the pairings with the plaquettes. -/
theorem evalForm_boundary [Fintype P] [Fintype E] (bd w : P → E → ℤ) (p : P) (σ : P → A) :
    evalForm (w p) (boundary bd σ) = ∑ q, pairing bd w p q • σ q := by
  simp only [evalForm, boundary, pairing, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

variable [Fintype P] [Fintype E] (c : A →+ A →+ L) (bd ω τ : P → E → ℤ)

/-- The phase, written additively, with which the chain `σ` moves the labels `z`: a plaquette `p`
with label `s` contributes `c` of `ω p` on `z` with `s`, less the two orders of `c` for `τ p` on
`z` and `s`, and the crossings of the chain with itself are subtracted once. -/
def phase (σ : P → A) (z : E → A) : L :=
  (∑ p, (c (evalForm (ω p) z) (σ p)
      - (c (evalForm (τ p) z) (σ p) + c (σ p) (evalForm (τ p) z))))
    - ∑ p, ∑ q, pairing bd τ p q • c (σ p) (σ q)

/-- The phase of one plaquette. -/
theorem phase_single [DecidableEq P] (p : P) (s : A) (z : E → A) :
    phase c bd ω τ (Pi.single p s) z =
      c (evalForm (ω p) z) s - (c (evalForm (τ p) z) s + c s (evalForm (τ p) z))
        - pairing bd τ p p • c s s := by
  rw [phase, Finset.sum_eq_single p, Finset.sum_eq_single p, Finset.sum_eq_single p] <;>
    simp +contextual

/-- The phases make a representation of the group of plaquette chains when the intersection of
two boundaries is the antisymmetric part of their crossings. -/
theorem phase_add (h : ∀ p q, pairing bd ω p q = pairing bd τ p q - pairing bd τ q p)
    (σ ρ : P → A) (z : E → A) :
    phase c bd ω τ (σ + ρ) z =
      phase c bd ω τ σ (z + boundary bd ρ) + phase c bd ω τ ρ z := by
  simp only [phase, evalForm_add, evalForm_boundary, h, Pi.add_apply, map_add, map_sub,
    AddMonoidHom.sub_apply,
    AddMonoidHom.add_apply, map_sum, AddMonoidHom.finsetSum_apply, map_zsmul,
    AddMonoidHom.zsmul_apply, smul_add, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hswap : ∑ p, ∑ q, pairing bd τ q p • c (ρ q) (σ p) =
      ∑ p, ∑ q, pairing bd τ p q • c (ρ p) (σ q) := Finset.sum_comm
  rw [hswap]
  abel

/-- The phase changes linearly with the labels. -/
theorem phase_add_chain (σ : P → A) (z w : E → A) :
    phase c bd ω τ σ (z + w) = phase c bd ω τ σ z + ∑ p, (c (evalForm (ω p) w) (σ p)
      - (c (evalForm (τ p) w) (σ p) + c (σ p) (evalForm (τ p) w))) := by
  simp only [phase, evalForm_add, map_add, AddMonoidHom.add_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  abel

/-- The crossings of a chain with itself, as its crossings with its boundary. -/
theorem sum_pairing (σ : P → A) :
    ∑ p, ∑ q, pairing bd τ p q • c (σ p) (σ q) =
      ∑ p, c (σ p) (evalForm (τ p) (boundary bd σ)) := by
  simp only [evalForm_boundary, map_sum, map_zsmul]

/-- A chain whose boundary vanishes fixes the vacuum. -/
theorem phase_of_boundary_eq_zero {σ : P → A} (hσ : boundary bd σ = 0) :
    phase c bd ω τ σ 0 = 0 := by
  simp [phase, sum_pairing, hσ, evalForm_zero]

/-- When the form of each plaquette is an integer bilinear form of the graph with the boundary
of the plaquette in the first place, the linear part from `ω` sees a chain of plaquettes only
through its boundary. -/
theorem sum_eval_eq_of_bilinear (Ω : E → E → ℤ) (hω : ∀ p e, ω p e = ∑ f, bd p f * Ω f e)
    (σ : P → A) (z : E → A) :
    ∑ p, c (evalForm (ω p) z) (σ p) = ∑ f, ∑ e, Ω f e • c (z e) (boundary bd σ f) := by
  simp only [evalForm, hω, boundary, map_sum, map_zsmul, AddMonoidHom.finsetSum_apply,
    AddMonoidHom.zsmul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun e _ => ?_).trans Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm]

end PhaseForm

end LatticeConjectures
