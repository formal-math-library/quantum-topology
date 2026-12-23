import Canon.Lemmas.GarsideBaxter.Garside.GluedAspherical
import Canon.Lemmas.GarsideBaxter.Garside.GluedMeet
import Canon.Lemmas.GarsideBaxter.Garside.GradedTransport
import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Greatest
import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.System

/-!
# The completed germ of an affine Coxeter element

The horizontal splitting of the interval of an affine Coxeter element, with the meets of the
completed germ, gives a graded image of the interval with a finitely null flag complex.

* `GarsideBaxter.affineSplitting`: the splitting.
* `GarsideBaxter.exists_isGradedMap_of_meets`: the graded image, from the meets of the elements
  with a non-horizontal complement.
-/

open GarsideBaxter.Polyhedron GarsideBaxter.PreGerm

namespace GarsideBaxter

universe u

variable {B : Type u} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {l : List B}
  (hM : M.IsIrreducibleAffine) (hl : l.Nodup) (hmem : ∀ b, b ∈ l)

/-- The splitting of the interval of the Coxeter element of an ordering into its horizontal
components. -/
noncomputable abbrev affineSplitting :
    (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm.Horizontal
      (Option (horizontalSystem hM hl hmem).Orbit) :=
  (horizontalSystem hM hl hmem).splitting hl hmem hM

/-- With meets for the elements whose complement is not horizontal, the interval has a graded
image with a finitely null flag complex. -/
theorem exists_isGradedMap_of_meets
    (hA : ∀ a, (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm.rc a ∉
        (affineSplitting hM hl hmem).carrier →
      ∀ b, ∃ d, (coxeterBalanced M.toCoxeterSystem _).toPreGerm.Pre d a ∧
        (coxeterBalanced M.toCoxeterSystem _).toPreGerm.Pre d b ∧
        ∀ e, (coxeterBalanced M.toCoxeterSystem _).toPreGerm.Pre e a →
          (coxeterBalanced M.toCoxeterSystem _).toPreGerm.Pre e b →
          (coxeterBalanced M.toCoxeterSystem _).toPreGerm.Pre e d) :
    ∃ (G : Type u) (_ : Group G) (φ : M.Group → G) (deg : G → ℤ),
      IsGradedMap M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) φ deg ∧
      (∀ a ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l),
        ∀ b ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l),
        ∀ c ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l),
          φ a * φ b = φ c → a * b = c) ∧
      IsFinitelyNull
        (flag (φ '' reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l))) := by
  classical
  obtain ⟨G, φ, deg, hφ, hprod, hnull⟩ := exists_isGradedMap_of_horizontal
    (affineSplitting hM hl hmem) (Horizontal.exists_gluedMul_meet
      (pre_iff_exists_isMul_coxeterBalanced _ _) hA
      (HorizontalSystem.exists_greatest_horizontal hl hmem hM hA) (Horizontal.exists_comp_meet hA
        (HorizontalSystem.exists_splitting_bound_of_products hl hmem hM)))
  exact ⟨↥G, inferInstance, φ, deg, hφ, hprod, hnull⟩

end GarsideBaxter
