/-
The supertrace form metrizes the matrix model of `osp(m|2n)`.
-/
import Canon.LieSuper.Metrized
import Canon.Lemmas.LieSuper.Casimir
import Canon.Lemmas.LieSuper.Ladder.OrthosymplecticSeparating

/-!
# The supertrace form metrizes `osp(m|2n)`

The Lie superalgebra of the matrices that preserve the standard form of `osp(m|2n)`, over a field
in which `2 ≠ 0`, is metrized by its supertrace form `(X, Y) ↦ sTr (X Y)`.  No simplicity is
asked, so this gives the invariant form of the model wherever the model is compared with another
Lie superalgebra.

## Main results

* `LieSuperalgebraB.IsMetrized.of_separatingLeft`: an even, supersymmetric, invariant form
  without left kernel metrizes.
* `LieSuperalgebraB.ofSubmodule_ospSubmodule_isMetrized`: the supertrace form metrizes the model
  of `osp(m|2n)`.
-/

namespace LieSuperalgebraB

open Matrix

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- An even, supersymmetric and invariant form on a Lie superalgebra metrizes it as soon as no
nonzero vector is orthogonal on the left to all vectors: by supersymmetry the same holds on the
right. -/
theorem IsMetrized.of_separatingLeft (hsep : ∀ x : L, (∀ y : L, B x y = 0) → x = 0)
    (he : g.IsEvenForm B) (hss : g.IsSupersymmetricForm B) (hinv : g.IsInvariantForm B) :
    g.IsMetrized B := by
  refine ⟨⟨hsep, fun y hy => hsep y fun x => ?_⟩, he, hss, hinv⟩
  obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := LieSuper.exists_add_part g 0 y
  obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := LieSuper.exists_add_part g 0 x
  rw [zero_add] at hy₁ hx₁
  have h0 := hy x₀
  have h1 := hy x₁
  rw [map_add, (he x₀ hx₀ y₁ hy₁).1, add_zero] at h0
  rw [map_add, (he y₀ hy₀ x₁ hx₁).2, zero_add] at h1
  have e0 := hss 0 0 y₀ x₀ hy₀ hx₀
  have e1 := hss 1 1 y₁ x₁ hy₁ hx₁
  rw [h0, mul_zero] at e0
  rw [h1, mul_zero] at e1
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, e0, e1, (he y₀ hy₀ x₁ hx₁).1,
    (he x₀ hx₀ y₁ hy₁).2, add_zero, add_zero]

/-- **The supertrace form metrizes `osp(m|2n)`.** Over a field in which `2 ≠ 0`, the Lie
superalgebra of the matrices that preserve the standard form of `osp(m|2n)` is metrized by the
form `(X, Y) ↦ sTr (X Y)`. -/
theorem ofSubmodule_ospSubmodule_isMetrized [NeZero (2 : K)] (m n : ℕ) :
    (ofSubmodule (parityPart (R := K) (blockParity (Fin m) (Fin n ⊕ Fin n)))
      (ospSubmodule K m n) (ospSubmodule_closed K m n) (ospSubmodule_graded K m n)).IsMetrized
        (supertraceFormOn (blockParity (Fin m) (Fin n ⊕ Fin n)) (ospSubmodule K m n)) :=
  IsMetrized.of_separatingLeft (supertraceFormOn_ospSubmodule_separating m n)
    (ofSubmodule_isEvenForm_supertraceFormOn _ _ _ _)
    (ofSubmodule_isSupersymmetricForm_supertraceFormOn _ _ _ _)
    (ofSubmodule_isInvariantForm_supertraceFormOn _ _ _ _)

end LieSuperalgebraB
