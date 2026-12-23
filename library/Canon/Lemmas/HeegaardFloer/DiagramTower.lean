/-
The tower of a diagram with a relative grading by the integers.
-/
import Canon.HeegaardFloer.CorrectionTerm
import Canon.Lemmas.HeegaardFloer.GradedTower
import Canon.Lemmas.HeegaardFloer.DiagramTower.Basic

/-!
# The tower of a diagram

When a relative grading of the generators in a set has no indeterminacy, the counts of disks
between them, signed or modulo two, lower the degree of `[x, i]` by one.  So the homologies over
either coefficients have the decomposition by degree, `HF⁺` vanishes in low degrees, `π` is
bijective in high degrees and one number is the bottom of the tower.

## Main results

* `FloerAnalysis.GradedTower.isGradedBy_integralCoefficients`,
  `FloerAnalysis.GradedTower.isGradedBy_levelCount`.
* `FloerAnalysis.GradedTower.plus_properties`: the clauses on the pieces of `HF⁺`.
-/

open scoped Manifold ContDiff Polynomial LaurentPolynomial
open HeegaardFloer

noncomputable section

namespace FloerAnalysis

namespace GradedTower

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}

/-- The signed counts lower the degree by one. -/
theorem isGradedBy_integralCoefficients (or : D.Orientations) (J : D.StructurePath)
    {G : Set D.Generator} {M : D.Generator → ℤ} (hM : D.IsRelativeGrading G M)
    (h0 : D.gradingIndeterminacy G = 0) :
    IsGradedBy (integralCoefficients or J G) fun x => M x where
  eq_zero_of_neg _ _ _ hn := if_pos hn
  degree_eq x y n hne := by
    simp only [integralCoefficients, integralCoefficients.model,
      AnalyticDiagram.integralHomology.count] at hne
    split_ifs at hne with hn
    · exact absurd rfl hne
    obtain ⟨φ, hφ⟩ : ∃ φ, AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk
        (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint
        (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
          (x.1 : D.SymProduct) y.1) n := by
      by_contra hno
      exact hne (finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h => hno ⟨φ, h⟩)
    exact sub_eq_of_isRelativeGrading hM h0 x y φ ((hφ.1 1).2 rfl) ((hφ.2 n).2 rfl)

open Polynomial in
/-- **The clauses on `HF⁺` of a graded complex with one tower**: the sum of the pieces is direct,
`U` lowers the degree by two, low degrees vanish, `π` is bijective in high degrees and the tower
has one bottom. -/
theorem plus_properties {R : Type*} [CommRing R] [_root_.IsDomain R] {G : Type*} [Finite G]
    {c : G → G → ℤ → R} {M : G → ℤ} (H : IsGradedBy c M) (a : ℚ)
    (e : (levelHomology c Flavour.infinity.levels) ≃ₗ[R[X]] R[T;T⁻¹]) :
    DirectSum.IsInternal (levelPlusPiece c M) ∧
      (∀ k g, g ∈ levelPlusPiece c M k → (Polynomial.X : R[X]) • g ∈ levelPlusPiece c M (k - 2)) ∧
      (∃ k₀, ∀ k < k₀, levelPlusPiece c M k = ⊥) ∧
      (∃ k₁, ∀ k ≥ k₁,
        (∀ g ∈ levelPlusPiece c M k, ∃ h ∈ levelInfinityPiece c M k, LevelMapsToPlus c h g) ∧
          ∀ h ∈ levelInfinityPiece c M k, LevelMapsToPlus c h 0 → h = 0) ∧
      ∃! d, IsLevelTowerBottom c M a d :=
  ⟨isInternal_piece H Flavour.plus, fun _ _ hg => X_smul_mem_piece H Flavour.plus hg,
    exists_piece_eq_bot H, exists_bijective_high H,
    existsUnique_isTowerBottom H a (exists_forall_C_smul_ne_zero e)⟩

end GradedTower

end FloerAnalysis

end
