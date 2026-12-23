/-
One small triangle, and the signed twisted triangle map at a generator of the middle pair.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.TwistedTriangle
import Canon.Lemmas.FloerAnalysis.SURG.TriangleParity

/-!
# Signed twisted triangle maps

For signs of the rigid triangles through a generator `θ` of the middle pair of a triple, the signed
weights of the triangles add up to a matrix from the generators of the first pair to those of the
third pair.

## Main definitions

* `FloerTheory.TwistedInfinity.HasOneTriangleAt`: one triangle along families tending to the constant
  one.
* `FloerTheory.TwistedInfinity.signedTriangleMatrix`: the matrix, rows for the targets.
-/

open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration Manifold3
open FloerAnalysis.Surgery (trianglesVanishingAt)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.TwistedInfinity

/-- Along families that tend to the constant one at the complex structure, with paths that tend
there at the ends, exactly one triangle of index zero at `x`, `y`, `v` is in the classes of
multiplicity zero at the points `D`. -/
def HasOneTriangleAt {N : ℕ} {M : MultiDiagram N} (Δ : MultiAnalyticData M) (i j l : Fin N)
    (x y v : SymmetricProductSpace M.Surface M.d) (D : Set M.Surface) : Prop :=
  ∀ J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ)
      (SymmetricProductSpace M.Surface M.d),
    (∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k)) →
    (∀ k, Tendsto (fun n => J n k) atTop
      (𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)))) →
    ∀ K : ℕ → EndomorphismFamily 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d),
      (∀ n, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (K n)) →
      Tendsto K atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace M.Surface M.d)) →
      ∀ᶠ n in atTop, (trianglesVanishingAt M i j l (K n) x y v D).ncard = 1

variable {R : Type*} [CommRing R] {l : ℕ}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (α β γ : Fin d → Circle → S) (q : Fin l → S)
  (K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The matrix of the weights of the rigid triangles through `θ`, with the signs `σ`; rows for the
targets. -/
def signedTriangleMatrix (u : Fin l → R) (A : Set (Gen α β)) (θ : Gen β γ) (C : Set (Gen α γ))
    (σ : ∀ x v, Weighted.Triangle α β γ K x θ v → ℤˣ) : Matrix C A R :=
  Matrix.of fun v x => ∑ᶠ t : Weighted.Triangle α β γ K x.1 θ v.1,
    ((σ x.1 v.1 t : ℤ) : R) * Weighted.triangleWeight u α β γ q K t

end FloerTheory.TwistedInfinity

end
