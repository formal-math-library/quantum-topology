import Canon.Lemmas.Links2.LeviForm
import Canon.Lemmas.Manifold.LeviFormMaximum

/-!
# The Levi form on a vector field

The value `Manifold.leviForm J u X` of the Levi form of a function `u` on a vector field `X`,
written with derivatives and a Lie bracket, is the value of the official Levi form
`Published2.leviForm J u` on the vectors of `X`.

## Main results

* `Published2.Links.Manifold.leviForm_eq`
-/

open scoped Manifold ContDiff

namespace Published2.Links.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {u : M → ℝ}

/-- **The Levi form.**  For an almost complex structure, a smooth function and a smooth vector
field, the two Levi forms agree at every point. -/
theorem leviForm_eq (hJ : IsAlmostComplexStructure J) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u)
    {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (x : M) : _root_.Manifold.leviForm J u X x = leviForm J u x (X x) :=
  (leviForm_vectorField hJ hu hX x).symm

end Published2.Links.Manifold
