/-
Examples of lattices of the half space for the Walker–Wang model.
-/
import Canon.HigherFusion.WalkerWang.HalfSpace
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.QuadNumber
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Generic lattices of the half space

For integers `a`, `b` that are not zero the normal `(a √2, b √3, -1)` is orthogonal to no integer
vector. With an integer direction of splitting every sign that matters for the lattice is the sign
of a number `u √2 + v √3 + w`, which rational bounds decide.

## Main definitions

* `HigherFusion.WalkerWang.latticeAlong`: the lattice split along an integer vector and seen
  along `(a √2, b √3, -1)`, with all edges directed along the splitting.
* `HigherFusion.WalkerWang.exampleLattice`: the one split along `(1, 2, 3)`, seen along
  `(√2, √3, -1)`.
-/

namespace HigherFusion.WalkerWang

/-- The determinant of two integer vectors and the direction `(-a √2, -b √3, 1)` to the viewer,
in the form `u √2 + v √3 + w`. -/
def viewDet (a b : ℤ) (x y : Fin 3 → ℤ) : ℤ × ℤ × ℤ :=
  (-a * (x 1 * y 2 - x 2 * y 1), -b * (x 2 * y 0 - x 0 * y 2), x 0 * y 1 - x 1 * y 0)

/-- It is that determinant. -/
theorem quadValue_viewDet (a b : ℤ) (x y : Fin 3 → ℤ) :
    quadValue (viewDet a b x y) = det3 (fun i => (x i : ℝ)) (fun i => (y i : ℝ))
      (-![(a : ℝ) * Real.sqrt 2, (b : ℝ) * Real.sqrt 3, -1]) := by
  simp [quadValue, viewDet, det3]
  ring

/-- The conditions on an integer direction of splitting, decided by rational bounds. -/
def IsGoodDirection (f : Fin 3 → ℤ) (a b : ℤ) : Prop :=
  (∀ i, f i ≠ 0) ∧ Function.Injective (fun i => |f i|) ∧ a ≠ 0 ∧ b ≠ 0 ∧
    (∀ d : Fin 3 × Bool, quadSign (viewDet a b f (axisVec d)) ≠ 0) ∧
    ∀ d d' : Fin 3 × Bool, d.1 ≠ d'.1 →
      quadSign (viewDet a b f fun i => axisVec d i + axisVec d' i) ≠ 0

instance instDecidableIsGoodDirection (f : Fin 3 → ℤ) (a b : ℤ) :
    Decidable (IsGoodDirection f a b) := by
  unfold IsGoodDirection Function.Injective
  infer_instance

/-- A good direction is transverse. -/
theorem det3_ne_zero_of_quadSign {f v : Fin 3 → ℤ} {a b : ℤ}
    (h : quadSign (viewDet a b f v) ≠ 0) :
    det3 ![(a : ℝ) * Real.sqrt 2, (b : ℝ) * Real.sqrt 3, -1] (fun i => (f i : ℝ))
      (fun i => (v i : ℝ)) ≠ 0 := by
  intro h0
  have h1 : quadValue (viewDet a b f v) = 0 := by
    rw [quadValue_viewDet, ← neg_eq_zero.2 h0]
    simp [det3]
    ring
  rcases quadSign_spec (Or.inl h) with ⟨-, hv⟩ | ⟨-, hv⟩ | ⟨hs, -⟩
  exacts [hv.ne' h1, hv.ne h1, h hs]

/-- The half space lattice split along the integer vector `f` and seen along
`(a √2, b √3, -1)`, with every edge directed along `f`. -/
noncomputable def latticeAlong (f : Fin 3 → ℤ) (a b : ℤ) (h : IsGoodDirection f a b) :
    HalfSpaceLattice where
  f i := f i
  n := ![(a : ℝ) * Real.sqrt 2, (b : ℝ) * Real.sqrt 3, -1]
  n_neg := by simp
  n_generic v hv h0 := by
    have := quadValue_eq_zero_aux (v 0 * a) (v 1 * b) (v 2) (by
      simp [Fin.sum_univ_three] at h0
      push_cast
      linarith)
    exact hv (funext fun i => by fin_cases i <;> simp_all [h.2.2.1, h.2.2.2.1])
  f_ne_zero i := by simpa using h.1 i
  f_abs_injective i j hij := h.2.1 (by
    have : ((|f i| : ℤ) : ℝ) = ((|f j| : ℤ) : ℝ) := by simpa using hij
    exact_mod_cast this)
  f_transverse d := det3_ne_zero_of_quadSign (h.2.2.2.2.1 d)
  f_transverse_diagonal d d' hd := by
    simpa using det3_ne_zero_of_quadSign (h.2.2.2.2.2 d d' hd)
  forward _ := true

/-- The direction `(1, 2, 3)` seen along `(√2, √3, -1)` is good. -/
theorem isGoodDirection_example : IsGoodDirection ![1, 2, 3] 1 1 := by decide +kernel

/-- The half space lattice split along `(1, 2, 3)` and seen along `(√2, √3, -1)`, every edge
directed along `f`. -/
noncomputable def exampleLattice : HalfSpaceLattice :=
  latticeAlong ![1, 2, 3] 1 1 isGoodDirection_example

end HigherFusion.WalkerWang
