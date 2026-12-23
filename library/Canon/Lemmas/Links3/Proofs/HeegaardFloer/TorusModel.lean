/-
The first symmetric product of the torus of two angles.
-/
import Canon.Geometry.Manifold.SymmetricProduct.HolomorphicStructure
import Canon.Lemmas.HeegaardFloer.TorusModel

/-!
# The first symmetric product of the torus

The map from the first power of the torus of two angles to its first symmetric product that the
proofs use is the quotient map onto the symmetric product, and it is biholomorphic for the complex
structure that the symmetric product has from the torus.
-/

open HeegaardFloer

open scoped Manifold ContDiff

namespace Published3.Links.TorusModel

/-- The biholomorphism of the proofs is the one whose map is the quotient map onto the first
symmetric product, with its holomorphic structure. -/
theorem eq_symmDiffeomorph_iff :
    letI := SymmetricProductSpace.holomorphicStructure AngleTorus 1
    ∀ e : (Fin 1 → AngleTorus) ≃ₘ^ω⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯
      SymmetricProductSpace AngleTorus 1,
    e = HeegaardFloer.TorusModel.symmDiffeomorph ↔ ∀ p, e p = SymmetricProductSpace.mk p :=
  fun _ => ⟨fun h _ => h ▸ rfl, fun h => Diffeomorph.ext h⟩

end Published3.Links.TorusModel
