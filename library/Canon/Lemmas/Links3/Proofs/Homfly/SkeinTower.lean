import Canon.Lemmas.Homfly.SkeinLimit

/-!
# Adding strands in the skein algebras and in the Hecke algebras

For invertible `t` the HOMFLY skein algebra on `k` strands is the Hecke algebra with quadratic
relation `T * T = (x / t) • T + 1 / t ^ 2`, the class of the Artin generator `σ i` being `T i`.
These isomorphisms carry the map `Homfly.SkeinAlgebra.incl` that adds strands to the standard map
`HeckeAlgebraB.incl`.

## Main results

* `Published3.Links.SkeinTower.heckeIso`: the isomorphism.
* `Published3.Links.SkeinTower.heckeIso_incl`: it carries the one map to the other.
* `Published3.Links.SkeinTower.incl_unique`: so each of the two maps determines the other.
-/

open Homfly Homfly.SkeinAlgebra

namespace Published3.Links.SkeinTower

variable {K : Type*} [Field K] {t : K} (ht : t ≠ 0) (x : K) {m n : ℕ}

/-- The skein algebra as a Hecke algebra. -/
noncomputable def heckeIso (k : ℕ) :
    SkeinAlgebra K t x k ≃ₐ[K] HeckeAlgebraB K (x / t) (1 / t ^ 2) k :=
  (heckeEquiv t x ht 1 one_ne_zero _ _ (by field_simp) (by field_simp) k).symm

/-- The class of an Artin generator is a generator of the Hecke algebra. -/
theorem heckeIso_σ {k : ℕ} (i : Fin (k - 1)) :
    heckeIso ht x k (ofBraid t x (Braid.BraidGroup.σ i)) = HeckeAlgebraB.T _ _ i := by
  rw [heckeIso, heckeEquiv_symm_ofBraid_σ, inv_one, one_smul]

/-- **Adding strands agrees.** The identification of skein algebras with Hecke algebras carries the
map of skein algebras that adds strands to the standard map of Hecke algebras. -/
theorem heckeIso_incl (h : m ≤ n) (y : SkeinAlgebra K t x m) :
    heckeIso ht x n (incl t x h y) = HeckeAlgebraB.incl _ _ h (heckeIso ht x m y) :=
  heckeEquiv_symm_incl t x ht 1 one_ne_zero _ _ _ _ h y

/-- The map of skein algebras that adds strands is the only map that the identification carries to
the standard map of Hecke algebras. -/
theorem incl_unique (h : m ≤ n) (f : SkeinAlgebra K t x m →ₐ[K] SkeinAlgebra K t x n) :
    f = incl t x h ↔
      ∀ y, heckeIso ht x n (f y) = HeckeAlgebraB.incl _ _ h (heckeIso ht x m y) := by
  refine ⟨fun e y => e ▸ heckeIso_incl ht x h y, fun e => AlgHom.ext fun y => ?_⟩
  exact (heckeIso ht x n).injective ((e y).trans (heckeIso_incl ht x h y).symm)

end Published3.Links.SkeinTower
