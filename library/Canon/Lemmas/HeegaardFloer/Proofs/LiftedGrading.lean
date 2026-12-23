/-
The lifts of the relative grading of Heegaard Floer homology, by their differences.
-/
import Canon.HeegaardFloer.AbsoluteGrading
import Canon.Lemmas.FloerTheory.TorsionGrading.Proofs.Indeterminacy
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Lemmas.HeegaardFloer.RelativeGradings

/-!
# Lifts of the relative grading

In a `Spin^c` structure with torsion first Chern class the relative grading of two generators `x`,
`y` of Heegaard Floer homology is the integer `μ(φ) - 2 n_z(φ)` of any class `φ` of Whitney disks
from `x` to `y`.  A function on the generators lifts this grading when its differences are these
integers.

## Main result

* `FloerAnalysis.exists_isLiftedGrading_iff`: the functions that are a relative grading plus a
  constant are exactly those with these differences.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

namespace FloerAnalysis

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **The lifts of the relative grading.**  In a structure with torsion first Chern class the
degrees are a relative grading plus a constant exactly when `deg x - deg y = μ(φ) - 2 n_z(φ)` for
every class `φ` of Whitney disks between two generators of the structure, from `x` to `y`. -/
theorem exists_isLiftedGrading_iff {deg : DegreeFamily} {D : AnalyticDiagram o}
    {s : Manifold.VectorFieldClass (𝓡 3) Y} (hs : HasTorsionChernClass o s) :
    (∃ M a, IsLiftedGrading deg D s M a) ↔
      ∀ x ∈ D.spinGenerators s, ∀ y ∈ D.spinGenerators s,
        ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : D.SymProduct) y) (μ n : ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
            D.basepoint φ n → deg D x - deg D y = μ - 2 * n := by
  have key : ∀ {M : D.Generator → ℤ}, D.IsRelativeGrading (D.spinGenerators s) M →
      ∀ x ∈ D.spinGenerators s, ∀ y ∈ D.spinGenerators s,
        ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : D.SymProduct) y) (μ n : ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
            D.basepoint φ n → M x - M y = μ - 2 * n := fun hM x hx y hy φ μ n hμ hn => by
    have h0 : gradingIndeterminacyModel SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint (D.spinGenerators s) = 0 :=
      FloerTheory.TorsionGrading.gradingIndeterminacy_eq_zero hs D Subset.rfl
    have h := hM x hx y hy φ μ n hμ hn
    rwa [h0, Nat.cast_zero, Int.modEq_zero_iff] at h
  refine ⟨fun ⟨M, a, hM⟩ x hx y hy φ μ n hμ hn => ?_, fun h => ?_⟩
  · rw [hM.degree_eq x hx, hM.degree_eq y hy, add_sub_add_right_eq_sub, ← Int.cast_sub,
      key hM.isRelativeGrading x hx y hy φ μ n hμ hn]
    push_cast
    ring
  · obtain ⟨M, hM⟩ := FurtherNotions.RelativeGradings.exists_isRelativeGrading D
    rcases (D.spinGenerators s).eq_empty_or_nonempty with he | ⟨y, hy⟩
    · exact ⟨M, 0, hM _, by simp [he], hs⟩
    refine ⟨M, deg D y - M y, hM _, fun x hx => ?_, hs⟩
    obtain ⟨φ⟩ := SpinClass.joined_of_mem_spinGenerators D hx hy
    obtain ⟨k, μ, n, hμ, hn, -⟩ := FurtherNotions.RelativeGradings.exists_hasDegree φ
    have h1 := h x hx y hy φ μ n hμ hn
    have h2 : ((M x - M y : ℤ) : ℚ) = ((μ - 2 * n : ℤ) : ℚ) :=
      congrArg _ (key (hM _) x hx y hy φ μ n hμ hn)
    push_cast at h2
    linarith

end FloerAnalysis
