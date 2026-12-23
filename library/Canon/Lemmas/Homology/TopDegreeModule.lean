/-
The homology of a chain complex of modules in a degree above which the next term vanishes.
-/
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Homology of a complex of modules below a zero term

Let `K` be a chain complex of modules, indexed by the natural numbers, whose term in degree
`n + 2` is zero.  Then the homology of `K` in degree `n + 1` is the kernel of the differential
`K_(n+1) ⟶ K_n`: it vanishes when this differential is injective
(`ChainComplex.isZero_homology_succ_of_injective`), and it does not vanish when the differential
kills a non-zero element (`ChainComplex.not_isZero_homology_succ_of_cycle`).
-/

open CategoryTheory Limits

universe v u

namespace ChainComplex

variable {R : Type u} [Ring R] (K : ChainComplex (ModuleCat.{v} R) ℕ) (n : ℕ)

/-- If the term of degree `n + 2` of a chain complex of modules is zero and the differential
from degree `n + 1` to degree `n` is injective, the homology in degree `n + 1` vanishes. -/
theorem isZero_homology_succ_of_injective (_h₀ : IsZero (K.X (n + 2)))
    (hinj : Function.Injective (K.d (n + 1) n).hom) : IsZero (K.homology (n + 1)) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' K (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  exact ⟨0, (map_zero _).trans (hinj (hx.trans (map_zero _).symm)).symm⟩

/-- If the term of degree `n + 2` of a chain complex of modules is zero and the differential
from degree `n + 1` to degree `n` sends a non-zero element to zero, the homology in degree
`n + 1` does not vanish. -/
theorem not_isZero_homology_succ_of_cycle (h₀ : IsZero (K.X (n + 2))) (z : K.X (n + 1))
    (hz : (K.d (n + 1) n).hom z = 0) (hz0 : z ≠ 0) : ¬ IsZero (K.homology (n + 1)) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' K (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro h
  obtain ⟨x, hx⟩ := h z hz
  have hsub : Subsingleton (K.X (n + 2)) := ModuleCat.subsingleton_of_isZero h₀
  have hx0 : x = 0 := hsub.elim _ _
  rw [hx0] at hx
  exact hz0 (hx.symm.trans (map_zero _))

end ChainComplex
