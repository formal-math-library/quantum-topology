/-
Finite counts at paths that are regular for the minus complex.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.MINUS.RegularPath
import Canon.Lemmas.FloerAnalysis.TR.Proofs.GenericRegularity

/-!
# Finite counts at regular paths

At a path that is regular for the minus complex the non-constant discs of every class are cut out
transversally, once the linearised discs are Fredholm of the Maslov index.

## Main results

* `FloerAnalysis.AnalyticData.moduli_of_isMinusRegular`: the transversality at such a path.
-/

open scoped Manifold ContDiff ENNReal
open Set Metric HeegaardFloer

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis

namespace AnalyticData

variable {D : PointedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **Transversality at a regular path.**  At a path regular for the minus complex the
non-constant discs of every class form a manifold of dimension the Maslov index on which the
translations act freely and properly. -/
theorem moduli_of_isMinusRegular (hp : 2 < p) (hp' : p ≠ ⊤) (hindex : TR.HasDiscIndex A p)
    (hJ : A.IsPath J) (hreg : D.IsMinusRegular p J) (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) :
    ∃ μ : ℤ, (∀ ν, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ ν ↔ ν = μ) ∧
      let M := {u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ | ∃ z z' : closedBall (0 : ℂ) 1, u z ≠ u z'}
      (μ ≤ 0 → M = ∅) ∧
      (∀ n : ℕ, μ = n → T2Space M ∧ SecondCountableTopology M ∧
        Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) M)) ∧
      (∀ τ : ℝ, ∀ u ∈ M, translate τ u = u → τ = 0) ∧
      ∃ h : ∀ τ : ℝ, ∀ u ∈ M, translate τ u ∈ M,
        IsProperMap fun p : ℝ × M => ((⟨translate p.1 p.2, h p.1 p.2 p.2.2⟩ : M), p.2) :=
  TR.moduli_of_regular hp hp' hindex (TR.hasSmoothDiscs A) (J := ⟨J, hJ⟩)
    (fun a b u hu ⟨z, z', hne⟩ => hreg a b (Quot.mk _ ⟨u, hu.1⟩) u ⟨hJ.1, hu.1, rfl, hu.2⟩ <| by
      by_contra! h
      exact hne ((h z).trans (h z').symm))
    x y φ

end AnalyticData

end FurtherProofs.RationalSurgery.FloerAnalysis
