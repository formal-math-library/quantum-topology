import Canon.HigherCat.AlgGamma
import Canon.Lemmas.HigherCat.AlgDeltaUnique

/-!
# The `Γ`-object of composite algebras is unique up to natural isomorphism

The embedding into all maps with a prescribed image determines the functor, so two `Γ`-objects of
composite algebras of the same symmetric monoidal infinity-category are naturally isomorphic.

## Main results

* `HigherCat.IsAlgGamma.exists_natIso`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace HigherCat

variable {n : ℕ} {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- Two `Γ`-objects of composite algebras of `q` are naturally isomorphic. -/
theorem IsAlgGamma.exists_natIso {Y Y₀ : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsAlgGamma q n Y) (h₀ : IsAlgGamma q n Y₀) : Nonempty (Y ≅ Y₀) := by
  obtain ⟨ι, hι⟩ := h
  obtain ⟨ι₀, hι₀⟩ := h₀
  obtain ⟨θ, -⟩ := exists_natIso_of_range_eq ι ι₀ (fun m L => (hι m L.unop).1)
    (fun m L => (hι₀ m L.unop).1) fun m L => (hι m L.unop).2.trans (hι₀ m L.unop).2.symm
  exact ⟨θ⟩

end HigherCat
