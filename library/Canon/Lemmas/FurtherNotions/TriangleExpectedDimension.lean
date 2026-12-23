/-
The index of a class of triangles is the expected dimension of its moduli space.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RegularFamilies
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm

/-!
# The expected dimension of the moduli space of triangles

The index of a class of triangles of a multi-diagram, read from the turning of the three tori, is
the index of the linearised Cauchy-Riemann equation at each holomorphic triangle of the class.  For
a generic family of almost complex structures all triangles are regular, so the moduli space of the
class is a manifold of this dimension.

## Main results

* `FurtherNotions.holdsForGenericTriangleFamily_dimension`.
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherNotions

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **The index of a class is the expected dimension.**  For a generic family the moduli space of
a class of index `μ` has at each of its points a chart in the space of dimension `μ`.  In
particular it is empty when `μ` is negative. -/
theorem holdsForGenericTriangleFamily_dimension (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac) :
    HoldsForGenericTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac fun J =>
      ∀ (x y v : SymmetricProductSpace D.Surface D.d)
        (ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) x y v) (μ : ℤ),
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
        ∀ u : triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ,
          ∃ (n : ℕ) (c : OpenPartialHomeomorph (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ)
            (EuclideanSpace ℝ (Fin n))), u ∈ c.source ∧ (n : ℤ) = μ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  intro T hT
  obtain ⟨hex, G, hGδ, hGd, hG⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles (p := 3)
    hij hjl hil hab hbc hac hp hp' (fun T _ => Δ.hasTriangleCoefficients hij hjl Jab Jbc Jac T)
    (fun T _ => Δ.hasTriangleFredholm hij hjl hil hab hbc hac hp hp' T) T hT
  refine ⟨hex, G, hGδ, hGd, fun J hJ x y v ψ μ hμ u => ?_⟩
  have hindex := Δ.hasTriangleFredholmIndex hij hjl hil hab hbc hac hp hp' T
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le
    (Δ.index_nonneg_of_mem (J := J) hij hjl hil hab hbc hac hindex hμ (hG J hJ) u.2)
  obtain ⟨c, hc⟩ := Δ.exists_chart_regularTriangle hij hjl hil hab hbc hac
    (fun a b hab => he a b hab) hp hp' (Δ.hasTriangleCoefficients hij hjl Jab Jbc Jac T)
    (Δ.hasTriangleFredholm hij hjl hil hab hbc hac hp hp' T) hindex (hG J hJ) hμ u
  exact ⟨m, c, hc, rfl⟩

end FurtherNotions
