/-
The least level with a class that is not a boundary under filtered homotopy equivalences.
-/
import Canon.Lemmas.Filtration.HomotopyEquiv
import Canon.Lemmas.Filtration.NonzeroLevel

/-!
# The least level under filtered homotopy equivalences

An invariant like `τ` is the least index of a level whose map to the homology is not zero.  It is
unchanged by filtered homotopy equivalences.

## Main results

* `GridConcordance.inducedFiltration_ne_bot_iff_of_filteredHomotopyEquiv`
* `GridConcordance.isLeast_iff_of_filteredHomotopyEquiv`
* `GridConcordance.isLeast_iff_restrictScalars`: the least level does not depend on the scalars.
-/

open FilteredComplex

namespace GridConcordance

variable {R M M' : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  {d : M →ₗ[R] M} {F : ℤ → Submodule R M} {d' : M' →ₗ[R] M'} {F' : ℤ → Submodule R M'}

/-- Filtered homotopy equivalent modules have non-zero classes in the same levels. -/
theorem inducedFiltration_ne_bot_iff_of_filteredHomotopyEquiv
    (h : FilteredHomotopyEquiv d F d' F') (n : ℤ) :
    inducedFiltration d F n ≠ ⊥ ↔ inducedFiltration d' F' n ≠ ⊥ := by
  obtain ⟨Φ, hΦ⟩ := h.filteredEquiv
  simp only [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨x, hx, h0⟩
    exact ⟨Φ x, (hΦ n x).1 hx, fun h1 => h0 (Φ.map_eq_zero_iff.1 h1)⟩
  · rintro ⟨y, hy, h0⟩
    exact ⟨Φ.symm y, (hΦ n _).2 (by simpa using hy), fun h1 => h0 (Φ.symm.map_eq_zero_iff.1 h1)⟩

/-- Filtered homotopy equivalent modules have the same least level with a non-zero class. -/
theorem isLeast_iff_of_filteredHomotopyEquiv (h : FilteredHomotopyEquiv d F d' F') (n : ℤ) :
    IsLeast {k : ℤ | inducedFiltration d F k ≠ ⊥} n ↔
      IsLeast {k : ℤ | inducedFiltration d' F' k ≠ ⊥} n := by
  simp only [inducedFiltration_ne_bot_iff_of_filteredHomotopyEquiv h]

variable (k : Type*) [Ring k] [Module k M] [LinearMap.CompatibleSMul M M k R] [SMul k R]
  [IsScalarTower k R M]

/-- The levels with a non-zero class do not depend on the scalars over which the module, the
differential and the levels are read. -/
theorem inducedFiltration_ne_bot_iff_restrictScalars (d : M →ₗ[R] M) (F : ℤ → Submodule R M)
    (n : ℤ) :
    inducedFiltration d F n ≠ ⊥ ↔
      inducedFiltration (d.restrictScalars k) (fun j => (F j).restrictScalars k) n ≠ ⊥ := by
  rw [inducedFiltration_ne_bot_iff, inducedFiltration_ne_bot_iff]
  exact Iff.rfl

/-- The least level with a non-zero class does not depend on the scalars. -/
theorem isLeast_iff_restrictScalars (d : M →ₗ[R] M) (F : ℤ → Submodule R M) (n : ℤ) :
    IsLeast {j : ℤ | inducedFiltration d F j ≠ ⊥} n ↔
      IsLeast {j : ℤ | inducedFiltration (d.restrictScalars k)
        (fun j => (F j).restrictScalars k) j ≠ ⊥} n := by
  simp only [← inducedFiltration_ne_bot_iff_restrictScalars k d F]

end GridConcordance
