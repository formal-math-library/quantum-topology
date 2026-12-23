/-
Stable tuples of matrices and inner product spaces of tuples.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Stable tuples of matrices

Let `S` be a set of matrices that contains the adjoints of its members.  A tuple of matrices is
stable when no subspace but the trivial ones is invariant under the tuple and under `S`.  We study
the stable tuples in inner product spaces of tuples on which the matrices that commute with `S`
act by multiplication from both sides.

## Main definitions

* `LaszloCone.IsStable`: stable tuples.
* `LaszloCone.IsBimodel`: the inner product spaces of tuples.
* `LaszloCone.act`: the multiplications.
* `LaszloCone.lowerPart`, `LaszloCone.preserving`: the matrices that map the range of a projection
  to its complement, and the vectors that preserve this range.
-/

open Matrix
open scoped InnerProductSpace

noncomputable section

namespace LaszloCone

variable {n : ℕ} {κ : Type*}

/-- The tuple `x` and the matrices of `S` have no common invariant subspace. -/
def IsStable (S : Set (Matrix (Fin n) (Fin n) ℂ)) (x : κ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ F : Submodule ℂ (Fin n → ℂ), (∀ s ∈ S, ∀ y ∈ F, s *ᵥ y ∈ F) → (∀ i, ∀ y ∈ F, x i *ᵥ y ∈ F) →
    F = ⊥ ∨ F = ⊤

/-- A matrix that commutes with a stable tuple and with the matrices of `S` is a scalar. -/
theorem IsStable.exists_eq_smul_one {S : Set (Matrix (Fin n) (Fin n) ℂ)}
    {x : κ → Matrix (Fin n) (Fin n) ℂ} (hx : IsStable S x) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A ∈ Subalgebra.centralizer ℂ S) (hAx : ∀ i, Commute (x i) A) : ∃ c : ℂ, A = c • 1 := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨0, Matrix.ext fun i => hn.elim i⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A)
  have hinv : ∀ B : Matrix (Fin n) (Fin n) ℂ, Commute B A →
      ∀ y ∈ Module.End.eigenspace (Matrix.toLin' A) μ,
        B *ᵥ y ∈ Module.End.eigenspace (Matrix.toLin' A) μ := fun B hB y hy => by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hy ⊢
    rw [Matrix.mulVec_mulVec, ← hB.eq, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_smul]
  rcases hx _ (fun s hs => hinv s (hA s hs)) fun i => hinv _ (hAx i) with h0 | h0
  · exact absurd h0 hμ
  · exact ⟨μ, Matrix.toLin'.injective (LinearMap.ext fun v => by
      have hv : v ∈ Module.End.eigenspace (Matrix.toLin' A) μ := h0 ▸ Submodule.mem_top
      simpa [Module.End.mem_eigenspace_iff] using hv)⟩

/-- The tuple `A x B`. -/
def sandwich (A B : Matrix (Fin n) (Fin n) ℂ) :
    (κ → Matrix (Fin n) (Fin n) ℂ) →ₗ[ℂ] κ → Matrix (Fin n) (Fin n) ℂ where
  toFun x i := A * x i * B
  map_add' x y := funext fun i => by simp [mul_add, add_mul]
  map_smul' c x := funext fun i => by simp

/-- The matrices of the tuple `A x B`. -/
@[simp] theorem sandwich_apply (A B : Matrix (Fin n) (Fin n) ℂ) (x : κ → Matrix (Fin n) (Fin n) ℂ)
    (i : κ) : sandwich A B x i = A * x i * B := rfl

variable {𝕍 : Type*} [NormedAddCommGroup 𝕍] [InnerProductSpace ℂ 𝕍]

/-- An inner product space of tuples of matrices on which the matrices that commute with `S` act
from both sides, such that the adjoints of matrices act by the adjoint maps. -/
structure IsBimodel (S : Set (Matrix (Fin n) (Fin n) ℂ))
    (j : 𝕍 →ₗ[ℂ] κ → Matrix (Fin n) (Fin n) ℂ) : Prop where
  star_mem : ∀ s ∈ S, star s ∈ S
  injective : Function.Injective j
  exists_sandwich : ∀ A ∈ Subalgebra.centralizer ℂ S, ∀ B ∈ Subalgebra.centralizer ℂ S, ∀ v,
    ∃ v', j v' = sandwich A B (j v)
  inner_sandwich : ∀ A ∈ Subalgebra.centralizer ℂ S, ∀ B ∈ Subalgebra.centralizer ℂ S,
    ∀ v w v' w', j v' = sandwich A B (j v) → j w' = sandwich (star A) (star B) (j w) →
      ⟪v', w⟫_ℂ = ⟪v, w'⟫_ℂ

/-- The multiplication `v ↦ A v B`. -/
def act (j : 𝕍 →ₗ[ℂ] κ → Matrix (Fin n) (Fin n) ℂ) (A B : Matrix (Fin n) (Fin n) ℂ) : 𝕍 →ₗ[ℂ] 𝕍 :=
  j.leftInverse ∘ₗ sandwich A B ∘ₗ j

namespace IsBimodel

variable {S : Set (Matrix (Fin n) (Fin n) ℂ)} {j : 𝕍 →ₗ[ℂ] κ → Matrix (Fin n) (Fin n) ℂ}
  {A B A' B' : Matrix (Fin n) (Fin n) ℂ}

/-- Adjoints of matrices that commute with `S`. -/
theorem star_mem_centralizer (hj : IsBimodel S j) (hA : A ∈ Subalgebra.centralizer ℂ S) :
    star A ∈ Subalgebra.centralizer ℂ S := fun s hs => by
  have h := congrArg star (hA (star s) (hj.star_mem s hs))
  rw [star_mul, star_mul, star_star] at h
  exact h.symm

/-- The matrices of the multiplication. -/
theorem apply_act (hj : IsBimodel S j) (hA : A ∈ Subalgebra.centralizer ℂ S)
    (hB : B ∈ Subalgebra.centralizer ℂ S) (v : 𝕍) (i : κ) : j (act j A B v) i = A * j v i * B := by
  obtain ⟨v', hv'⟩ := hj.exists_sandwich A hA B hB v
  rw [act, LinearMap.comp_apply, LinearMap.comp_apply, ← hv',
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.2 hj.injective), hv', sandwich_apply]

/-- Multiplications compose. -/
theorem act_act (hj : IsBimodel S j) (hA : A ∈ Subalgebra.centralizer ℂ S)
    (hB : B ∈ Subalgebra.centralizer ℂ S) (hA' : A' ∈ Subalgebra.centralizer ℂ S)
    (hB' : B' ∈ Subalgebra.centralizer ℂ S) (v : 𝕍) :
    act j A B (act j A' B' v) = act j (A * A') (B' * B) v := hj.injective (funext fun i => by
  rw [hj.apply_act hA hB, hj.apply_act hA' hB', hj.apply_act (mul_mem hA hA') (mul_mem hB' hB)]
  simp only [mul_assoc])

/-- The multiplication by the identity. -/
theorem act_one (hj : IsBimodel S j) (v : 𝕍) : act j 1 1 v = v := hj.injective (funext fun i => by
  rw [hj.apply_act (one_mem _) (one_mem _), one_mul, mul_one])

/-- The adjoint of a multiplication. -/
theorem inner_act (hj : IsBimodel S j) (hA : A ∈ Subalgebra.centralizer ℂ S)
    (hB : B ∈ Subalgebra.centralizer ℂ S) (v w : 𝕍) :
    ⟪act j A B v, w⟫_ℂ = ⟪v, act j (star A) (star B) w⟫_ℂ :=
  hj.inner_sandwich A hA B hB v w _ _ (funext (hj.apply_act hA hB v))
    (funext (hj.apply_act (hj.star_mem_centralizer hA) (hj.star_mem_centralizer hB) w))

/-- A stable vector stays stable when it is conjugated. -/
theorem isStable_act (hj : IsBimodel S j) (hA : A ∈ Subalgebra.centralizer ℂ S)
    (hB : B ∈ Subalgebra.centralizer ℂ S) (hAB : A * B = 1) {v : 𝕍} (hv : IsStable S (j v)) :
    IsStable S (j (act j A B v)) := by
  have hBA : B * A = 1 := mul_eq_one_comm.1 hAB
  intro F hF hvF
  have h1 := hv (F.comap (Matrix.toLin' A)) (fun s hs y hy => ?_) fun i y hy => ?_
  · have hs : Function.Surjective (Matrix.toLin' A) := fun y => ⟨B *ᵥ y, by simp [hAB]⟩
    rcases h1 with h1 | h1
    · left
      have h2 := congrArg (Submodule.map (Matrix.toLin' A)) h1
      rwa [Submodule.map_comap_eq_of_surjective hs, Submodule.map_bot] at h2
    · right
      have h2 := congrArg (Submodule.map (Matrix.toLin' A)) h1
      rwa [Submodule.map_comap_eq_of_surjective hs, Submodule.map_top,
        LinearMap.range_eq_top.2 hs] at h2
  · rw [Submodule.mem_comap, Matrix.toLin'_apply] at hy ⊢
    rw [Matrix.mulVec_mulVec, ← hA s hs, ← Matrix.mulVec_mulVec]
    exact hF s hs _ hy
  · rw [Submodule.mem_comap, Matrix.toLin'_apply] at hy ⊢
    have h2 := hvF i _ hy
    rwa [hj.apply_act hA hB, Matrix.mulVec_mulVec, mul_assoc, hBA, mul_one,
      ← Matrix.mulVec_mulVec] at h2

end IsBimodel

/-- The matrices that commute with `S` and map the range of the projection `P` to its complement
and this to zero. -/
def lowerPart (S : Set (Matrix (Fin n) (Fin n) ℂ)) (P : Matrix (Fin n) (Fin n) ℂ) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {T | T ∈ Subalgebra.centralizer ℂ S ∧ (1 - P) * T * P = T}
  add_mem' hT hT' := ⟨add_mem hT.1 hT'.1, by rw [mul_add, add_mul, hT.2, hT'.2]⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  smul_mem' c T hT := ⟨Subalgebra.smul_mem _ hT.1 c, by
    rw [mul_smul_comm, smul_mul_assoc, hT.2]⟩

/-- The vectors whose matrices preserve the range of the projection `P`. -/
def preserving (j : 𝕍 →ₗ[ℂ] κ → Matrix (Fin n) (Fin n) ℂ) (P : Matrix (Fin n) (Fin n) ℂ) :
    Submodule ℂ 𝕍 :=
  LinearMap.ker (sandwich (1 - P) P ∘ₗ j)

end LaszloCone

end
