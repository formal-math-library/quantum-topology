import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-!
# Idempotent matrices of rank one

A line in a free module together with a complement is an idempotent matrix of rank one. These
matrices are described by equations: the minors of size two vanish and the trace is one. Isomorphic
lines, in sums of two free modules, can be deformed into each other.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis

open Matrix Polynomial

variable {m n p : Type*} {R S : Type*} [CommRing R] [CommRing S]

/-- The minors of size two of a matrix vanish. -/
def HasRankLEOne (f : Matrix m n R) : Prop :=
  ∀ a a' b b', f a b * f a' b' = f a b' * f a' b

/-- The product with a matrix on the left has rank at most one again. -/
theorem HasRankLEOne.mul_left [Fintype m] {f : Matrix m n R} (hf : HasRankLEOne f)
    (g : Matrix p m R) : HasRankLEOne (g * f) := by
  intro a a' b b'
  simp only [Matrix.mul_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  linear_combination g a i * g a' j * hf i j b b'

/-- The product with a matrix on the right has rank at most one again. -/
theorem HasRankLEOne.mul_right [Fintype n] {f : Matrix m n R} (hf : HasRankLEOne f)
    (g : Matrix n p R) : HasRankLEOne (f * g) := by
  intro a a' b b'
  rw [mul_comm]
  simp only [Matrix.mul_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  linear_combination g j b * g i b' * hf a a' j i

/-- The values of the straight path of polynomials between two matrices. -/
theorem map_smul_add_smul_map_C (a b : Matrix m n R) (x : R) :
    ((1 - X : R[X]) • a.map C + (X : R[X]) • b.map C).map (evalRingHom x) =
      (1 - x) • a + x • b := by
  ext i j
  simp [mul_comm x]

variable [Fintype m] [Fintype n] [Fintype p]

/-- A matrix of rank one with trace one, so an idempotent matrix whose image is a line. -/
structure IsLine (f : Matrix m m R) : Prop where
  hasRankLEOne : HasRankLEOne f
  trace_eq : f.trace = 1

namespace IsLine

variable {f : Matrix m m R} {f' : Matrix n n R}

/-- The matrix of a line is idempotent. -/
theorem mul_self (hf : IsLine f) : f * f = f := by
  ext a b
  rw [Matrix.mul_apply]
  calc ∑ c, f a c * f c b = ∑ c, f a b * f c c :=
        Finset.sum_congr rfl fun c _ => hf.hasRankLEOne a c c b
    _ = f a b := by
        rw [← Finset.mul_sum]
        exact (congrArg (f a b * ·) hf.trace_eq).trans (mul_one _)

/-- Ring homomorphisms take lines to lines. -/
theorem map (hf : IsLine f) (φ : R →+* S) : IsLine (f.map φ) where
  hasRankLEOne a a' b b' := by simpa using congrArg φ (hf.hasRankLEOne a a' b b')
  trace_eq := (AddMonoidHom.map_trace φ f).symm.trans ((congrArg φ hf.trace_eq).trans (map_one φ))

/-- The image of a line under an injection with a left inverse. -/
theorem of_mul_eq [DecidableEq m] (hf : IsLine f) {g : Matrix p m R} {h : Matrix m p R}
    (e : f * h * g = f) : IsLine (g * f * h) where
  hasRankLEOne := (hf.hasRankLEOne.mul_left g).mul_right h
  trace_eq := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm, e, hf.trace_eq]

end IsLine

/-- Two lines are deformed into each other by a matrix of polynomials. -/
def IsDeformation (e e' : Matrix p p R) : Prop :=
  ∃ E : Matrix p p R[X], IsLine E ∧ E.map (evalRingHom 0) = e ∧ E.map (evalRingHom 1) = e'

/-- Two isomorphisms of a line with a line in another module whose inverses agree give lines that
are deformed into each other. -/
theorem IsLine.isDeformation_left [DecidableEq m] {f : Matrix m m R} (hf : IsLine f)
    {g g' : Matrix p m R} {h : Matrix m p R} (e : f * h * g = f) (e' : f * h * g' = f) :
    IsDeformation (g * f * h) (g' * f * h) := by
  have key (x : R) : (((1 - X : R[X]) • g.map C + (X : R[X]) • g'.map C) * f.map C * h.map C).map
      (evalRingHom x) = ((1 - x) • g + x • g') * f * h := by
    rw [Matrix.map_mul, Matrix.map_mul, map_smul_add_smul_map_C]
    congr 2 <;> ext a b <;> simp
  refine ⟨_, (hf.map C).of_mul_eq ?_, (key 0).trans (by simp), (key 1).trans (by simp)⟩
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.map_mul,
    ← Matrix.map_mul, e, e', ← add_smul, sub_add_cancel, one_smul]

/-- Two isomorphisms of a line with a line in another module that have a common inverse give lines
that are deformed into each other. -/
theorem IsLine.isDeformation_right [DecidableEq m] {f : Matrix m m R} (hf : IsLine f)
    {g : Matrix p m R} {h h' : Matrix m p R} (e : f * h * g = f) (e' : f * h' * g = f) :
    IsDeformation (g * f * h) (g * f * h') := by
  have key (x : R) : (g.map C * f.map C * ((1 - X : R[X]) • h.map C + (X : R[X]) • h'.map C)).map
      (evalRingHom x) = g * f * ((1 - x) • h + x • h') := by
    rw [Matrix.map_mul, Matrix.map_mul, map_smul_add_smul_map_C]
    congr 2 <;> ext a b <;> simp
  refine ⟨_, (hf.map C).of_mul_eq ?_, (key 0).trans (by simp), (key 1).trans (by simp)⟩
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, e, e',
    ← add_smul, sub_add_cancel, one_smul]

/-- A line `f` and an isomorphic line `g f h` can be deformed into each other in the sum of the two
free modules. -/
theorem IsLine.transGen_isDeformation [DecidableEq m] {f : Matrix m m R} (hf : IsLine f)
    {g : Matrix n m R} {h : Matrix m n R} (e : f * h * g = f) :
    Relation.TransGen IsDeformation (fromBlocks f 0 0 0) (fromBlocks 0 0 0 (g * f * h)) := by
  have h₁ := hf.isDeformation_left (p := m ⊕ n) (g := fromRows 1 0) (g' := fromRows 1 g)
    (h := fromCols 1 0) (by simp [fromCols_mul_fromRows])
    (by simp [fromCols_mul_fromRows])
  have h₂ := hf.isDeformation_right (p := m ⊕ n) (g := fromRows 1 g) (h := fromCols 1 0)
    (h' := fromCols 0 h) (by simp [fromCols_mul_fromRows])
    (by simpa [Matrix.mul_assoc, fromCols_mul_fromRows] using e)
  have h₃ := hf.isDeformation_left (p := m ⊕ n) (g := fromRows 1 g) (g' := fromRows 0 g)
    (h := fromCols 0 h) (by simpa [Matrix.mul_assoc, fromCols_mul_fromRows] using e)
    (by simpa [Matrix.mul_assoc, fromCols_mul_fromRows] using e)
  have h₄ := ((Relation.TransGen.single h₁).tail h₂).tail h₃
  rw [fromRows_mul, fromRows_mul_fromCols, fromRows_mul, fromRows_mul_fromCols] at h₄
  simpa only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero] using h₄

end ComparisonTheorems.GeometricCanonicalBasis
