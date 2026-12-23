/-
The maps of symmetric products that homeomorphisms of surfaces induce.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.SymmetricProduct
import Canon.Lemmas.Links3.RiemannSurface.Conjugate

/-!
# Induced maps of symmetric products

A homeomorphism of surfaces carries each unordered tuple of points to one tuple, which is its value
under the homeomorphism induced on symmetric products. If it reverses the complex structures this is
a diffeomorphism.
-/

open HeegaardFloer HeegaardFloer.Conjugation
open scoped Manifold ContDiff

namespace Published3.Links

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {d : ℕ}

/-- The homeomorphism of symmetric products induced by `h` has the values to which `h` carries the
unordered tuples. -/
theorem carries_iff_symHomeomorph (h : S ≃ₜ S') (x : SymmetricProductSpace S d)
    (y : SymmetricProductSpace S' d) :
    FloerAnalysis.Carries h x y ↔ symHomeomorph h d x = y :=
  carries_iff_eq h x y

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ S'] [RiemannSurface S']
  [Nonempty S'] {h : S ≃ₜ S'}

/-- The diffeomorphism of symmetric products induced by `h`, which reverses the complex structures,
has the values to which `h` carries the unordered tuples. -/
theorem carries_iff_symDiffeomorph (hh : Conjugation.IsAntiBiholomorphic h)
    (x : SymmetricProductSpace S d) (y : SymmetricProductSpace S' d) :
    FloerAnalysis.Carries h x y ↔ symDiffeomorph hh d x = y :=
  carries_iff_eq h x y

/-- A homeomorphism that reverses the complex structures induces exactly one diffeomorphism of
symmetric products. -/
theorem existsUnique_diffeomorph (hh : Published3.IsAntiBiholomorphic h) (d : ℕ) :
    ∃! F : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d, ∀ x, FloerAnalysis.Carries h x (F x) := by
  obtain ⟨h1, h2⟩ := isAntiBiholomorphic_iff_injective.1 hh
  exact ⟨symDiffeomorph ⟨h1, h2⟩ d, fun x => (carries_iff_eq h x _).2 rfl, fun F hF =>
    Diffeomorph.ext fun x => ((carries_iff_eq h x _).1 (hF x)).symm⟩

end Published3.Links
