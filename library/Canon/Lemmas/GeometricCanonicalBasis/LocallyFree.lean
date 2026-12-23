import Canon.FurtherNotions.GeometricCanonicalBasis.Perverse
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-!
# Lisse sheaves are locally free

A sheaf of `ℚ̄_ℓ`-modules is lisse if and only if it is locally free of finite rank in the sense of
`SheafOfModules.LocalGeneratorsData`: it has finite bases on the members of a covering.
-/

universe w u v₁ u₁

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

section

open SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A sheaf of modules has finite bases on the members of a covering if and only if it is isomorphic
to free sheaves of finite rank there. -/
theorem exists_isLocallyFreeData_iff (M : SheafOfModules.{u} R) :
    (∃ q : LocalGeneratorsData.{w} M, q.IsLocallyFreeData ∧ q.IsFiniteType) ↔
      ∃ (I : Type w) (V : I → C), J.CoversTop V ∧ ∀ i, ∃ (K : Type u) (_ : Finite K),
        Nonempty (M.over (V i) ≅ free K) := by
  refine ⟨fun ⟨q, _, hq⟩ ↦ ⟨q.I, q.X, q.coversTop, fun i ↦ ⟨(q.generators i).I,
    (hq.isFiniteType i).finite, ⟨(asIso (q.generators i).π).symm⟩⟩⟩, fun ⟨I, V, hV, h⟩ ↦ ?_⟩
  choose K hK e using h
  let σ (i) : (M.over (V i)).GeneratingSections :=
    (free.generatingSections (K i)).ofEpi (e i).some.inv
  have hσ (i) : IsIso (σ i).π := by
    rw [GeneratingSections.ofEpi_π]
    exact IsIso.comp_isIso' (inferInstanceAs (IsIso (free.generatingSections (K i)).π))
      inferInstance
  exact ⟨⟨I, V, hV, σ⟩, ⟨hσ⟩, ⟨fun i ↦ ⟨hK i⟩⟩⟩

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {F : AdicSheaf ℓ X}

/-- A sheaf is lisse if and only if it is locally free of finite rank. -/
theorem isLisse_iff_exists_isLocallyFreeData : F.IsLisse ↔
    ∃ q : SheafOfModules.LocalGeneratorsData.{u + 1} F, q.IsLocallyFreeData ∧ q.IsFiniteType :=
  (exists_isLocallyFreeData_iff F).symm

end ComparisonTheorems.GeometricCanonicalBasis
