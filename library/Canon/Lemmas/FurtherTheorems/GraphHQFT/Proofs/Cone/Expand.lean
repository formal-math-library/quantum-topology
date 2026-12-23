/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Labels

/-!
# The sum over the state of one face of a tetrahedron

The weight of a tetrahedron is the trace of a composite of four vectors, one for each face.
Summed over the state of one face, with the vector dual to that of the face, it is the composite
of the other three.  This is written out for the faces opposite the vertices `1` and `2`, which
are those of the longest edge.
-/

open CategoryTheory MonoidalCategory TensorCat TensorNetwork

universe w w' v₁ u₁

namespace HQFT.StateSum.Reps

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ)

/-- A vector is the sum of the chosen vectors with its pairings as coefficients. -/
theorem sum_trace_smul_B (a b c : R.Label) (x : R.obj b ⟶ R.obj a ⊗ R.obj c) :
    ∑ r ∈ Finset.range (R.rank a b c),
      _root_.StateSum.sphericalTrace k (R.obj b) (x ≫ R.B' a b c r) • R.B a b c r = x := by
  rw [Finset.sum_range]
  exact (R.isDualPair a b c).1 x

/-- A covector is the sum of the chosen covectors with its pairings as coefficients. -/
theorem sum_trace_smul_B' (a b c : R.Label) (y : R.obj a ⊗ R.obj c ⟶ R.obj b) :
    ∑ r ∈ Finset.range (R.rank a b c),
      _root_.StateSum.sphericalTrace k (R.obj b) (R.B a b c r ≫ y) • R.B' a b c r = y := by
  rw [Finset.sum_range]
  exact (R.isDualPair a b c).2 y

variable (a b c d e f : R.Label) (i j m : ℕ)

/-- The sum over the states opposite the vertex `2` of a positive tetrahedron. -/
theorem sum_gp_smul_B : ∑ r ∈ Finset.range (R.rank e f a), R.gp a b c d e f i j r m • R.B e f a r =
    R.B d f b j ≫ R.obj d ◁ R.B c b a m ≫ (α_ (R.obj d) (R.obj c) (R.obj a)).inv ≫
      R.B' d e c i ▷ R.obj a := by
  refine (Finset.sum_congr rfl fun r _ => congrArg (· • R.B e f a r) ?_).trans
    (R.sum_trace_smul_B e f a _)
  simp only [gp, obj, Category.assoc]
  rfl

/-- The sum over the states opposite the vertex `1` of a positive tetrahedron. -/
theorem sum_gp_smul_B' :
    ∑ r ∈ Finset.range (R.rank d f b), R.gp a b c d e f i r j m • R.B' d f b r =
    R.obj d ◁ R.B c b a m ≫ (α_ (R.obj d) (R.obj c) (R.obj a)).inv ≫ R.B' d e c i ▷ R.obj a ≫
      R.B' e f a j :=
  R.sum_trace_smul_B' d f b _

/-- The sum over the states opposite the vertex `2` of a negative tetrahedron. -/
theorem sum_gn_smul_B' :
    ∑ r ∈ Finset.range (R.rank e f a), R.gn a b c d e f i j r m • R.B' e f a r =
    R.B d e c i ▷ R.obj a ≫ (α_ (R.obj d) (R.obj c) (R.obj a)).hom ≫ R.obj d ◁ R.B' c b a m ≫
      R.B' d f b j :=
  R.sum_trace_smul_B' e f a _

/-- The sum over the states opposite the vertex `1` of a negative tetrahedron. -/
theorem sum_gn_smul_B : ∑ r ∈ Finset.range (R.rank d f b), R.gn a b c d e f i r j m • R.B d f b r =
    R.B e f a j ≫ R.B d e c i ▷ R.obj a ≫ (α_ (R.obj d) (R.obj c) (R.obj a)).hom ≫
      R.obj d ◁ R.B' c b a m := by
  refine (Finset.sum_congr rfl fun r _ => congrArg (· • R.B d f b r) ?_).trans
    (R.sum_trace_smul_B d f b _)
  simp only [gn, obj, Category.assoc]
  rfl

end HQFT.StateSum.Reps
