/-
The framed core of a tube.
-/
import Canon.Other.Proofs.Knot.Framed.Basic
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.Surgery.Gluing
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Geometry.Manifold.Sheaf.Basic

/-!
# The framed core of a tube

## Main definitions and results

* `HandleCalculus.contMDiff_modelProd`
* `HandleCalculus.coreBand`
* `HandleCalculus.exteriorImage`
* `HandleCalculus.injOn_gluing`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {Y : ClosedOrientedManifold 3} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → Y.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → Y.carrier} {m : ℕ}

/-- The image of space less the link. -/
def exteriorImage (F : SpatialFramedLink) (ψ : SphereThree → Y.carrier) : Set Y.carrier :=
  (ψ ∘ toSphereThree) '' F.toLink.imageᶜ

/-- Space less the link is carried injectively. -/
theorem injOn_gluing (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ) :
    InjOn (ψ ∘ toSphereThree) F.toLink.imageᶜ := fun _ hx _ hy h =>
  Canon.toSphereThree_injective (g.exterior_injective
    (fun hm => hx (Canon.toSphereThree_injective.mem_set_image.1 hm))
    (fun hm => hy (Canon.toSphereThree_injective.mem_set_image.1 hm)) h)

/-- The framed core of a tube, of period one. -/
def coreBand (T : Fin m → ℝ × ℂ → Y.carrier) (i : Fin m) (t : ℝ) :
    TangentBundle (𝓡 3) Y.carrier :=
  ⟨T i (2 * Real.pi * t, 0),
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (2 * Real.pi * t, 0) ((0 : ℝ), (1 : ℂ))⟩

variable {T : Fin m → ℝ × ℂ → Y.carrier}

/-- A map of a product of model spaces smooth for the product of their models is smooth for the
model of the product. -/
theorem contMDiff_modelProd {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : A × B → Y.carrier}
    (h : ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, B)) (𝓡 3) ∞ f) : ContMDiff 𝓘(ℝ, A × B) (𝓡 3) ∞ f := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact h

end HandleCalculus

end
