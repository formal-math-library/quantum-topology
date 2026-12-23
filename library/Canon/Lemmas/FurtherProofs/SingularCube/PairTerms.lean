/-
Perturbations of the pairs of vertices of a cube.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.FamilyFunctions

/-!
# Perturbations of pairs of vertices

The perturbation of a pair of vertices acts at both vertices, before the first piece between them
and after the last one.  There it is a function of the time before or after the pieces.  The factors
of the perturbations of the vertices are such functions, too.

## Main definitions

* `FurtherProofs.SingularCube.PairTerm N`: perturbations of a pair.
* `FurtherProofs.SingularCube.PairTerm.IsFor d R v u`: those which may belong to a given pair.
* `FurtherProofs.SingularCube.collarTerm d`: the perturbations at the times of the cobordisms.
* `FurtherProofs.SingularCube.vertexOnset`: the factors of the perturbations of the vertices.
* `FurtherProofs.SingularCube.pairSum`: the perturbations of all pairs at a vertex.

## Main results

* `FurtherProofs.SingularCube.vertexFactor_eq_vertexOnset`: the factors at the times of the
  cobordisms.
-/

open SingularInstanton Finset
open scoped ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

variable {N : ℕ}

/-- The sequences of real numbers whose series converge absolutely. -/
abbrev SumSpace : Type := lp (fun _ : ℕ => ℝ) 1

/-- **The perturbation of a pair of vertices**: for the times `τ` of the pieces between them, the
path `before` of perturbations at the first vertex, at the times before the first piece, and the
path `after` at the second vertex, at the times after the last piece, with the factor
`coefficient τ`. -/
structure PairTerm (N : ℕ) where
  /-- The common factor. -/
  coefficient : (Fin N → ℝ) → ℝ
  /-- The perturbations at the first vertex. -/
  before : ℝ → SumSpace
  /-- The perturbations at the second vertex. -/
  after : ℝ → SumSpace

/-- **Perturbations which may belong to the pair** of `v` and `u`.  They live near the pieces, when
these have no larger distances than `R`. -/
structure PairTerm.IsFor (d : PairTerm N) (R : ℝ) (v u : Fin N → Fin 2) : Prop where
  contDiff_coefficient : ContDiff ℝ ∞ d.coefficient
  contDiff_before : ContDiff ℝ ∞ d.before
  contDiff_after : ContDiff ℝ ∞ d.after
  coefficient_congr {τ τ' : Fin N → ℝ} {c : ℝ} : (∀ i ∈ differing v u, τ' i = τ i + c) →
    d.coefficient τ' = d.coefficient τ
  le_add {τ : Fin N → ℝ} : d.coefficient τ ≠ 0 → ∀ i ∈ differing v u, ∀ j ∈ differing v u,
    τ j ≤ τ i + R
  before_ne_zero {a : ℝ} : d.before a ≠ 0 → 1 / 4 ≤ a ∧ a ≤ 3 / 4 ∧
    (a ≤ 7 / 16 ∨ ∃ i, differing v u = {i})
  after_ne_zero {a : ℝ} : d.after a ≠ 0 → 1 / 4 ≤ a ∧ a ≤ 3 / 4 ∧
    (a ≤ 7 / 16 ∨ ∃ i, differing v u = {i})

variable (d : (Fin N → Fin 2) → (Fin N → Fin 2) → PairTerm N)

open Classical in
/-- The perturbation of the pair of `s` and `r` at the vertex `s`, at the time `a` after the last
piece or at the time `a'` before the first one. -/
def pairPath (s r : Fin N → Fin 2) (τ : Fin N → ℝ) (a a' : ℝ) : SumSpace :=
  if r < s then (d s r).coefficient τ • (d s r).before a' else
    if s < r then (d r s).coefficient τ • (d r s).after a else 0

/-- **The perturbations of the pairs** at the times of the cobordisms. -/
def collarTerm (s r : Fin N → Fin 2) (z : (Fin N → ℝ) × ℝ) : SumSpace :=
  pairPath d s r z.1 (z.2 - lastTime (differing r s) z.1 - 1)
    (-lastTime (differing s r) (-z.1) - z.2)

/-- **The factor of the perturbation of the vertex `s`** between `v` and `u`, at the time `a` after
the pieces before `s` and `a'` before those after `s`. -/
def vertexOnset (T : ℝ) (v s u : Fin N → Fin 2) (τ : Fin N → ℝ) (a a' : ℝ) : ℝ :=
  cylinderWeight T v s u τ * (onset (differing v s) τ a * onset (differing s u) (-τ) a')

/-- **The perturbations of all pairs** which act at the vertex `s` between `v` and `u`. -/
def pairSum (T : ℝ) (v s u : Fin N → Fin 2) (τ : Fin N → ℝ) (a a' : ℝ) : SumSpace :=
  ∑ r ∈ Finset.Icc u v,
    (cylinderWeight T v s u τ * cylinderWeight T v r u τ) • pairPath d s r τ a a'

variable {d} {v s u : Fin N → Fin 2} {τ : Fin N → ℝ} {t T : ℝ}

/-- **The factors at the times of the cobordisms.** -/
theorem vertexFactor_eq_vertexOnset : vertexFactor T v s u (τ, t) = vertexOnset T v s u τ
    (t - lastTime (differing v s) τ - 1) (-lastTime (differing s u) (-τ) - t) := by
  have h : 1 - t - lastTime (differing s u) (-τ) - 1 = -lastTime (differing s u) (-τ) - t := by ring
  rw [vertexFactor, switch, switch, h, vertexOnset]

end FurtherProofs.SingularCube
