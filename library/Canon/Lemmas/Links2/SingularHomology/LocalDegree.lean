/-
The local degree read off from any chain which represents the standard orientation.
-/
import Canon.Published2.SingularHomology.LocalDegree

/-!
# The local degree and chains which represent the orientation

The simplex in the definition of the local degree can be replaced by any chain of Euclidean space
which represents the standard orientation at the point.

## Main results

* `Published2.SingularHomology.localDegree_eq_iff`: the integer is determined by its property.
* `Published2.SingularHomology.localDegree_eq_iff_homologousRel`: the same for every chain which
  represents the orientation.
-/

noncomputable section

namespace Published2.SingularHomology

open CategoryTheory Simplicial Opposite AlgebraicTopology

variable {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}

/-- The local degree is the integer given by its defining property. -/
theorem localDegree_eq_iff {a : EuclideanSpace ℝ (Fin n)}
    {z : relativeCycles ℤ ({a}ᶜ : Set (EuclideanSpace ℝ (Fin n))) n} {d : ℤ} :
    localDegree a z = d ↔ z.1 - d • simplexAround a ∈
      relativeBoundaries ℤ ({a}ᶜ : Set (EuclideanSpace ℝ (Fin n))) n := by
  have h := (existsUnique_sub_zsmul_simplexAround_mem a z).choose_spec
  exact ⟨fun hd => hd ▸ h.1, fun hd => (h.2 d hd).symm⟩

/-- The local degree at `a` of `z` is `d` exactly when `z` is homologous, relative to the complement
of `a`, to the `d`-fold of a chain which represents the standard orientation at `a`. -/
theorem localDegree_eq_iff_homologousRel {σ : singularChain (EuclideanSpace ℝ (Fin n)) n}
    (hσ : IsOrientationCycleAt id σ a)
    {z : relativeCycles ℤ ({a}ᶜ : Set (EuclideanSpace ℝ (Fin n))) n} {d : ℤ} :
    localDegree a z = d ↔
      HomologousRel {a}ᶜ (z.1 : singularChain (EuclideanSpace ℝ (Fin n)) n) (d • σ) := by
  have h := ((isOrientationCycleAt_simplexAround a).homologousRel hσ).zsmul d
  rw [localDegree_eq_iff]
  exact sub_mem_relativeBoundaries_int.trans ⟨fun hz => hz.trans h, fun hz => hz.trans h.symm⟩

end Published2.SingularHomology

end
