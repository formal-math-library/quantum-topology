import Canon.Lemmas.GarsideBaxter.Garside.AffineGlued
import Canon.Lemmas.GarsideBaxter.Garside.EllipticMeet

/-!
# A graded image of the interval of an affine Coxeter element

* `GarsideBaxter.exists_isGradedMap_coxeter`: the interval of an affine Coxeter element has an
  injective graded image in a group, remembering products, whose flag complex is finitely null.
-/

open GarsideBaxter.Polyhedron

namespace GarsideBaxter

universe u

variable {B : Type u} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {l : List B}
  (hM : M.IsIrreducibleAffine) (hl : l.Nodup) (hmem : ∀ b, b ∈ l)

include hM hl hmem in
/-- The interval of an affine Coxeter element has a graded image, injective and remembering
products, whose flag complex is finitely null. -/
theorem exists_isGradedMap_coxeter :
    ∃ (G : Type u) (_ : Group G) (φ : M.Group → G) (deg : G → ℤ),
      IsGradedMap M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) φ deg ∧
      (∀ a ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l),
        ∀ b ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l),
        ∀ c ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l),
          φ a * φ b = φ c → a * b = c) ∧
      IsFinitelyNull
        (flag (φ '' reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l))) :=
  exists_isGradedMap_of_meets hM hl hmem (HorizontalSystem.exists_pre_meet hM hl hmem)

end GarsideBaxter
