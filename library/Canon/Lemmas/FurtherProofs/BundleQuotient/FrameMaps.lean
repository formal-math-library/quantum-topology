/-
Maps of spaces of sections that are given by maps of bundles.
-/
import Canon.ClassicalLanglands.AdjointComodule
import Canon.Lemmas.ClassicalLanglands.BunG.Family

/-!
# Maps of bundles on sections

Maps of bundles act on spaces of sections that generate them.  Over the function field a bundle is
the space that is spanned by the sections, for instance by the columns of their Gram matrix.

## Main definitions

* `BundleQuotient.compatibleMaps`: maps of spaces of sections that extend over a larger field.
* `BundleQuotient.columnMap`: the columns of a matrix of functions over the function field.
* `BundleQuotient.orthogonalMaps`: the endomorphisms of a bundle that are orthogonal to the Lie
  algebra of its group.
-/

noncomputable section

open HopfAlgebra (AffineTorsor PointDerivation)

universe u

namespace BundleQuotient

section Compatible

variable {k X Y Y' : Type*} (K : Type*) [Field k] [Field K] [Algebra k K] [AddCommGroup X]
  [Module k X] [AddCommGroup Y] [Module k Y] [Module K Y] [AddCommGroup Y'] [Module k Y']
  [Module K Y'] [IsScalarTower k K Y']

/-- The maps `N` with `N p = N` that a map over the larger field carries from `φ` to `φ'`. -/
def compatibleMaps (φ : X →ₗ[k] Y) (φ' : X →ₗ[k] Y') (p : Module.End k X) :
    Submodule k (Module.End k X) where
  carrier := {N | N * p = N ∧ ∃ Φ : Y →ₗ[K] Y', ∀ u, Φ (φ u) = φ' (N u)}
  add_mem' := by
    rintro N N' ⟨h, Φ, hΦ⟩ ⟨h', Φ', hΦ'⟩
    exact ⟨by rw [add_mul, h, h'], Φ + Φ', fun u => by simp [hΦ, hΦ']⟩
  zero_mem' := ⟨zero_mul p, 0, fun u => by simp⟩
  smul_mem' := by
    rintro c N ⟨h, Φ, hΦ⟩
    exact ⟨by rw [smul_mul_assoc, h], algebraMap k K c • Φ, fun u => by simp [hΦ]⟩

end Compatible

variable {k H B : Type u} [Field k] [CommRing B] [Algebra k B] {n a : ℕ}

/-- The combinations of the columns of a matrix of functions, over a field. -/
def columnMap {F : Type*} [Field F] [Algebra k F] (φ : B →ₐ[k] F) (G : Matrix (Fin a) (Fin a) B) :
    (Fin a → k) →ₗ[k] Fin a → F :=
  Fintype.linearCombination k fun j i => φ (G i j)

variable [CommRing H] [HopfAlgebra k H] {c : Fin n → Fin n → H} (P : AffineTorsor k H B)

/-- The endomorphisms of a space of sections that come from endomorphisms of the bundle which are
orthogonal to the Lie algebra for the trace form. -/
def orthogonalMaps (v : Fin a → P.rows c) : Submodule k (Module.End k (Fin a → k)) where
  carrier := {N | ∃ A : Matrix (Fin n) (Fin n) P,
    (∀ u, ((Fintype.linearCombination k v (N u) : P.rows c) : Fin n → P) =
      A.vecMul (Fintype.linearCombination k v u : P.rows c).1) ∧
    ∀ ξ : PointDerivation k H, (A * Matrix.of fun i j =>
      algebraMap k P (PointDerivation.toForm k H ξ (c i j))).trace = 0}
  add_mem' := by
    rintro N N' ⟨A, hA, hA'⟩ ⟨B, hB, hB'⟩
    refine ⟨A + B, fun u => ?_, fun ξ => ?_⟩
    · rw [LinearMap.add_apply, map_add, Submodule.coe_add, hA, hB, Matrix.vecMul_add]
    · rw [add_mul, Matrix.trace_add, hA', hB', add_zero]
  zero_mem' := ⟨0, fun u => by simp, by simp⟩
  smul_mem' := by
    rintro r N ⟨A, hA, hA'⟩
    refine ⟨r • A, fun u => ?_, fun ξ => ?_⟩
    · rw [LinearMap.smul_apply, map_smul, Matrix.vecMul_smul, ← hA]
      rfl
    · rw [smul_mul_assoc, Matrix.trace_smul, hA', smul_zero]

end BundleQuotient
