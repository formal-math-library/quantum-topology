/-
The diagram of genus zero of the three-sphere counts nothing.
-/
import Canon.HeegaardFloer.InfinityImage.Homology
import Canon.HeegaardFloer.RelativeGrading
import Canon.Lemmas.FloerAnalysis.Flavours.HomologyExact
import Canon.Lemmas.HeegaardFloer.GenusZeroDiagram
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.HeegaardFloer.PointOrientation

/-!
# Complexes without counts

When nothing is counted every chain is a cycle, and only zero is a boundary.  So it is on the
diagram of genus zero of the three-sphere, whose symmetric product is one point.

## Main results

* `FloerAnalysis.GenusZeroCounts.exists_ne_zero_iff`: the degrees of the homology are those of the
  pairs `[x, i]`.
* `FloerAnalysis.GenusZeroCounts.integralCoefficients_eq_zero`: the diagram of genus zero counts
  nothing.
-/

noncomputable section

namespace FloerAnalysis

namespace GenusZeroCounts

open HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis.PolynomialHomology
open scoped Polynomial

section Complex

variable {G : Type*} {c : G → G → ℤ → ℤ} (hc : ∀ x y n, c x y n = 0) {L : Set ℤ}

include hc

/-- Every chain is a cycle. -/
theorem levelDifferential_apply (v : G × L →₀ ℤ) : levelDifferential c L v = 0 := by
  simp [levelDifferential, Finsupp.linearCombination_apply, hc]

variable (L) in
theorem commute : Commute (lowerLevel ℤ G L) (levelDifferential c L) :=
  LinearMap.ext fun v => by simp [levelDifferential_apply hc]

/-- No two cycles have one class. -/
theorem mk_injective {v w : ↥(stableCycles (lowerLevel ℤ G L) (levelDifferential c L))}
    (h : (Submodule.Quotient.mk v : levelHomology c L) = Submodule.Quotient.mk w) : v = w := by
  have h' := (Submodule.Quotient.eq _).1 h
  rw [Submodule.submoduleOf, Submodule.mem_comap,
    LinearMap.range_eq_bot.2 (LinearMap.ext (levelDifferential_apply hc))] at h'
  exact Subtype.ext (sub_eq_zero.1 (by simpa using h'))

/-- The class of a pair. -/
def pairClass (p : G × L) : levelHomology c L :=
  cycleClass (commute hc L) (Finsupp.single p 1) (levelDifferential_apply hc _)

theorem pairClass_mem_piece {gr : G × L → ℤ} {p : G × L} {k : ℤ} (h : gr p = k) :
    pairClass hc p ∈ homologyPiece (lowerLevel ℤ G L) (levelDifferential c L) gr k :=
  cycleClass_mem_piece (commute hc L) (Finsupp.single_mem_supported ℤ 1 h)

/-- The class of a pair has infinite order. -/
theorem C_smul_pairClass_ne_zero (p : G × L) {r : ℤ} (hr : r ≠ 0) :
    Polynomial.C r • pairClass hc p ≠ 0 := fun h => by
  obtain ⟨u, hu⟩ := (cycleClass_eq_zero (commute hc L)).1
    ((C_smul_cycleClass (commute hc L) r _ (levelDifferential_apply hc _)).symm.trans h)
  rw [levelDifferential_apply hc] at hu
  simp_all [eq_comm]

theorem pairClass_ne_zero (p : G × L) : pairClass hc p ≠ 0 := fun h =>
  C_smul_pairClass_ne_zero hc p one_ne_zero (by rw [h, smul_zero])

/-- The part of a degree is not zero exactly when some pair has the degree. -/
theorem exists_ne_zero_iff {gr : G × L → ℤ} {k : ℤ} :
    (∃ g ∈ homologyPiece (lowerLevel ℤ G L) (levelDifferential c L) gr k, g ≠ 0) ↔
      ∃ p, gr p = k := by
  constructor
  · rintro ⟨g, hg, h0⟩
    by_contra! h
    exact h0 (eq_zero_of_mem_piece (commute hc L) h hg)
  · rintro ⟨p, h⟩
    exact ⟨_, pairClass_mem_piece hc h, pairClass_ne_zero hc p⟩

end Complex

section Diagram

theorem nonempty_orientations : Nonempty SphereDiagram.analyticDiagram.Orientations :=
  PointOrientation.nonempty_coherentOrientation_zeroDim
    (d := SphereDiagram.analyticDiagram.genus + 1 - 1) rfl _ _ _

theorem nonempty_unique_generator : Nonempty (Unique SphereDiagram.analyticDiagram.Generator) :=
  PointModel.nonempty_unique_torus_inter _ _

/-- Without circles every class of disks has the Maslov index zero. -/
theorem eq_zero_of_hasClassMaslovIndex (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] (a b : Fin 0 → Set S) (x y : SymmetricProductSpace S 0)
    (φ : WhitneyClass (torus a) (torus b) x y) (μ : ℤ)
    (h : HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ) : μ = 0 :=
  (PointModel.hasClassMaslovIndex_iff _ a b φ μ).1 h

/-- The diagram of genus zero counts nothing: its symmetric product is one point. -/
theorem integralCoefficients_eq_zero (or : SphereDiagram.analyticDiagram.Orientations)
    (J : SphereDiagram.analyticDiagram.StructurePath)
    (G : Set SphereDiagram.analyticDiagram.Generator) (x y : G) (n : ℤ) :
    integralCoefficients or J G x y n = 0 := by
  unfold integralCoefficients integralCoefficients.model AnalyticDiagram.integralHomology.count
  split_ifs
  · rfl
  exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h => one_ne_zero
    (eq_zero_of_hasClassMaslovIndex SphereDiagram.analyticDiagram.Surface _ _ _ _ φ 1
      ((h.1 1).2 rfl))

/-- On the diagram of genus zero every constant is a relative grading, without indeterminacy. -/
theorem isRelativeGrading_const (k : ℤ) (G : Set SphereDiagram.analyticDiagram.Generator) :
    SphereDiagram.analyticDiagram.IsRelativeGrading G (fun _ => k) ∧
      SphereDiagram.analyticDiagram.gradingIndeterminacy G = 0 := by
  have hn (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] (a b : Fin 0 → Set S)
      (u v : SymmetricProductSpace S 0) (z : S) (φ : WhitneyClass (torus a) (torus b) u v) (n : ℤ)
      (h : HasClassMultiplicity SymmetricProductSpace.mk a b z φ n) : n = 0 :=
    (PointModel.hasClassMultiplicity_iff _ a b z φ n).1 h
  have key {x y : SphereDiagram.analyticDiagram.Generator}
      (φ : WhitneyClass (torus (Set.range ∘ SphereDiagram.analyticDiagram.lower))
        (torus (Set.range ∘ SphereDiagram.analyticDiagram.upper)) x.1 y.1) {μ n : ℤ}
      (hμ : HasClassMaslovIndex SymmetricProductSpace.mk _ _ φ μ)
      (h : HasClassMultiplicity SymmetricProductSpace.mk _ _
        SphereDiagram.analyticDiagram.basepoint φ n) : μ - 2 * n = 0 := by
    rw [eq_zero_of_hasClassMaslovIndex SphereDiagram.analyticDiagram.Surface _ _ _ _ φ μ hμ,
      hn SphereDiagram.analyticDiagram.Surface _ _ _ _ _ φ n h]
    rfl
  refine ⟨fun x _ y _ φ μ n hμ hn => ?_, ?_⟩
  · rw [key φ hμ hn, sub_self]
  · refine Int.natAbs_eq_zero.2 ?_
    rw [← Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero, Ideal.span_eq_bot]
    rintro _ ⟨x, -, φ, μ, n, hμ, hn, rfl⟩
    exact key φ hμ hn

end Diagram

end GenusZeroCounts

end FloerAnalysis

end
