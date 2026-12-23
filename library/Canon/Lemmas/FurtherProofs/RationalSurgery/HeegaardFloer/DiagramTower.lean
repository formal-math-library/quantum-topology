/-
The tower of a diagram with a relative grading by the integers.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.GradedTower

/-!
# The tower of a diagram

When a relative grading of the generators in a set has no indeterminacy, the counts of disks
between them, signed or modulo two, lower the degree of `[x, i]` by one.  So the homologies over
either coefficients have the decomposition by degree, `HF⁺` vanishes in low degrees, `π` is
bijective in high degrees and one number is the bottom of the tower.
-/

open scoped Manifold ContDiff Polynomial LaurentPolynomial
open HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

namespace GradedTower

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}

/-- Without indeterminacy the index and the multiplicity of a class give the difference of the
degrees. -/
theorem sub_eq_of_isRelativeGrading {G : Set D.Generator} {M : D.Generator → ℤ}
    (hM : D.IsRelativeGrading G M) (h0 : D.gradingIndeterminacy G = 0) (x y : G)
    (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
      (x.1 : D.SymProduct) y.1) {n : ℤ}
    (hμ : HasClassMaslovIndex SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) φ 1)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint φ n) :
    M x.1 - M y.1 + 2 * n = 1 := by
  have h := hM x.1 x.2 y.1 y.2 φ 1 n hμ hn
  rw [show gradingIndeterminacyModel SymmetricProductSpace.mk (Set.range ∘ D.lower)
    (Set.range ∘ D.upper) D.basepoint G = 0 from h0] at h
  simp only [Nat.cast_zero, Int.modEq_zero_iff] at h
  omega

/-- The counts modulo two lower the degree by one. -/
theorem isGradedBy_levelCount (J : D.StructurePath) {G : Set D.Generator}
    {M : D.Generator → ℤ} (hM : D.IsRelativeGrading G M) (h0 : D.gradingIndeterminacy G = 0) :
    IsGradedBy (fun x y : G => levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct))
      fun x => M x where
  eq_zero_of_neg _ _ _ hn := if_pos hn
  degree_eq x y n hne := by
    simp only [levelCount] at hne
    split_ifs at hne with hn
    · exact absurd rfl hne
    obtain ⟨φ, hμ, hk⟩ : ∃ φ : WhitneyClass (torus (Set.range ∘ D.lower))
        (torus (Set.range ∘ D.upper)) (x.1 : D.SymProduct) y.1,
        HasClassMaslovIndex SymmetricProductSpace.mk (Set.range ∘ D.lower)
          (Set.range ∘ D.upper) φ 1 ∧
        HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower)
          (Set.range ∘ D.upper) D.basepoint φ n := by
      by_contra hno
      exact hne (finsum_eq_zero_of_forall_eq_zero fun φ =>
        if_neg fun h => hno ⟨φ, h.1, (h.2.2 n).2 rfl⟩)
    exact sub_eq_of_isRelativeGrading hM h0 x y φ hμ hk

end GradedTower

end FurtherProofs.RationalSurgery.FloerAnalysis

end
