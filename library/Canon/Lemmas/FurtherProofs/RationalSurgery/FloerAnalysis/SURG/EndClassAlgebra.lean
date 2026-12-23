/-
Chain maps that move the classes of labelled complexes and are triangular up to homotopy.
-/
import Canon.Lemmas.FloerAnalysis.ALG.Basic

/-!
# The classes at the ends of a large surgery

Two winding diagrams one turn apart are joined by chain maps `f`, `g` whose composite is homotopic
to a map `φ` onto a small translate.  Relative to the bijection `e` of the generators with their
translates, `φ` is one on the diagonal and has no cycle off it.  So `f` is injective on the
homology of every class.
-/

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis
open HeegaardFloer Finsupp Module Function

variable {X₀ X₁ X₂ L : Type*}

variable {δ₀ : (X₀ →₀ ZMod 2) →ₗ[ZMod 2] (X₀ →₀ ZMod 2)}
  {δ₁ : (X₁ →₀ ZMod 2) →ₗ[ZMod 2] (X₁ →₀ ZMod 2)}

/-- A bijective chain map is bijective on homology. -/
theorem bijective_homologyMap_of_bijective {f : (X₀ →₀ ZMod 2) →ₗ[ZMod 2] (X₁ →₀ ZMod 2)}
    (hf : f ∘ₗ δ₀ = δ₁ ∘ₗ f) (hb : Bijective f) : Bijective (homologyMap f hf) := by
  have h : homologyMap f hf =
      (homologyEquivOfEquiv (LinearEquiv.ofBijective f hb) hf).toLinearMap :=
    LinearMap.ext fun a => by
      obtain ⟨c, rfl⟩ := homologyMk_surjective δ₀ a
      rfl
  rw [h]
  exact LinearEquiv.bijective _

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
