/-
The triangles that have a sign lie in classes of index zero.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOrientation
import Canon.Lemmas.FurtherNotions.TriangleIndex.FredholmIndex

/-!
# The index of the triangles that are counted

A coherent system gives a sign to the holomorphic triangles whose linearised operator is an
isomorphism.  The index of this operator is that of the class, so such a triangle lies in a class
of index zero.

## Main results

* `FurtherNotions.TriangleIndex.isTriangleIndex_zero_of_hasTriangleSign`: the statement.
-/

open scoped Manifold ContDiff
open Set Metric HeegaardFloer HeegaardFloer.CurveFamily
open FarFloer.ContactIndependence (TriangleOrientation triangleOperator)
open FarFloer.Signs (IsTamedTriangleFamily isLinearMap_triangleOperator triangleSectionSubmodule
  triangleTargetSubmodule)
open FarTopology.InstantonClosed.Cylinder (restrictMap index_eq_of_isFraming)
open FloerAnalysis (EndomorphismFamily IsTriangleIndex TriangleClass)

namespace FurtherNotions.TriangleIndex

/-- **A triangle with a sign lies in a class of index zero.** -/
theorem isTriangleIndex_zero_of_hasTriangleSign {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c : Fin d → Circle → S}
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]
    (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    (hno : torus (range ∘ a) ∩ torus (range ∘ b) ∩ torus (range ∘ c) = ∅)
    {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {oab : CoherentOrientation 𝒥ab (torus (range ∘ a)) (torus (range ∘ b))}
    {obc : CoherentOrientation 𝒥bc (torus (range ∘ b)) (torus (range ∘ c))}
    {oac : CoherentOrientation 𝒥ac (torus (range ∘ a)) (torus (range ∘ c))}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {G : Set ↥(torus (range ∘ a) ∩ torus (range ∘ b))}
    (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hK : IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) K)
    {x : ↥(torus (range ∘ a) ∩ torus (range ∘ b))} {y : ↥(torus (range ∘ b) ∩ torus (range ∘ c))}
    {v : ↥(torus (range ∘ a) ∩ torus (range ∘ c))}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x.1 y.1 v.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {ε : ℤ}
    (h : o.HasTriangleSign K ψ u ε) :
    IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ 0 := by
  obtain ⟨-, -, r, f, hr, -, -, hm, hn, hf, -⟩ := h
  obtain ⟨D, hD, -, -, hindex⟩ := isTriangleIndex_iff_index_of_tamed ha hb hc hab hbc hac has
    hbs hcs hno hK hr
  have hmaps : ∀ ξ ∈ triangleSectionSubmodule d, triangleOperator r K ξ ∈
      triangleTargetSubmodule d := fun ξ hξ => hD ⟨ξ, hξ⟩ ▸ (D ⟨ξ, hξ⟩).2
  have e : D = restrictMap (isLinearMap_triangleOperator r K) hmaps :=
    LinearMap.ext fun ξ => Subtype.ext (hD ξ)
  rw [hindex, e, (index_eq_of_isFraming _ hmaps hf).2.2, hm, hn]
  rfl

end FurtherNotions.TriangleIndex
