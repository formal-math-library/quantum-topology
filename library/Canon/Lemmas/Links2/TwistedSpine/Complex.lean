/-
The twisted chain complex of the dual spine in elements.
-/
import Canon.Published2.TwistedSpine.Complex
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The twisted chain complex of the dual spine

The differentials of the complex are the two boundary maps of the spine, and it is exact in each
degree exactly if the boundary maps are.

* `Published2.TwistedSpine.chainComplex_d_one`, `Published2.TwistedSpine.chainComplex_d_two`: the
  differentials.
* `Published2.TwistedSpine.acyclic_iff`: the complex is exact if and only if the boundary map from
  the discs is injective, the sequence of the two boundary maps is exact, and the other one is
  surjective. -/

universe u v w

open CategoryTheory TuraevViro

namespace Published2.TwistedSpine

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M} {R : Type v} [Ring R]
  {V : T.Tet → Type w} [∀ t, AddCommGroup (V t)] [∀ t, Module R (V t)] (A : Coefficients T R V)

theorem chainComplex_d_one : (chainComplex A).d 1 0 = ModuleCat.ofHom (faceBoundary A) :=
  ChainComplex.of_d (chains A) (boundary A) 0

theorem chainComplex_d_two : (chainComplex A).d 2 1 = ModuleCat.ofHom (edgeBoundary A) :=
  ChainComplex.of_d (chains A) (boundary A) 1

/-- Exactness of the complex in the positive degrees. -/
theorem exactAt_succ_iff (n : ℕ) : (chainComplex A).ExactAt (n + 1) ↔
    ∀ x, (boundary A n).hom x = 0 → ∃ y, (boundary A (n + 1)).hom y = x := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  have h1 : ((chainComplex A).sc' (n + 2) (n + 1) n).g = boundary A n :=
    ChainComplex.of_d (chains A) (boundary A) n
  have h2 : ((chainComplex A).sc' (n + 2) (n + 1) n).f = boundary A (n + 1) :=
    ChainComplex.of_d (chains A) (boundary A) (n + 1)
  rw [h1, h2]
  rfl

/-- Exactness of the complex in degree `0`. -/
theorem exactAt_zero_iff :
    (chainComplex A).ExactAt 0 ↔ Function.Surjective (faceBoundary A) := by
  rw [HomologicalComplex.exactAt_iff' _ 1 0 0 (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  have h1 : ((chainComplex A).sc' 1 0 0).g = 0 := (chainComplex A).shape _ _ (by simp)
  have h2 : ((chainComplex A).sc' 1 0 0).f = boundary A 0 :=
    ChainComplex.of_d (chains A) (boundary A) 0
  rw [h1, h2]
  exact ⟨fun h x => h x rfl, fun h x _ => h x⟩

/-- The complex is exact if and only if the boundary maps are injective, exact and surjective. -/
theorem acyclic_iff : (chainComplex A).Acyclic ↔ Function.Injective (edgeBoundary A) ∧
    Function.Exact (edgeBoundary A) (faceBoundary A) ∧ Function.Surjective (faceBoundary A) := by
  refine ⟨fun h => ⟨(injective_iff_map_eq_zero _).2 fun Y hY => ?_, fun X => ⟨fun hX => ?_, ?_⟩,
    (exactAt_zero_iff A).1 (h 0)⟩, fun ⟨h2, h1, h0⟩ n => ?_⟩
  · obtain ⟨y, rfl⟩ := (exactAt_succ_iff A 1).1 (h 2) Y hY
    rfl
  · exact (exactAt_succ_iff A 0).1 (h 1) X hX
  · rintro ⟨Y, rfl⟩
    exact faceBoundary_edgeBoundary A Y
  · match n with
    | 0 => exact (exactAt_zero_iff A).2 h0
    | 1 => exact (exactAt_succ_iff A 0).2 fun X hX => (h1 X).1 hX
    | 2 =>
      exact (exactAt_succ_iff A 1).2 fun Y hY =>
        ⟨0, ((injective_iff_map_eq_zero _).1 h2 Y hY).symm⟩
    | n + 3 => exact (exactAt_succ_iff A (n + 2)).2 fun x _ => ⟨0, rfl⟩

end Published2.TwistedSpine
