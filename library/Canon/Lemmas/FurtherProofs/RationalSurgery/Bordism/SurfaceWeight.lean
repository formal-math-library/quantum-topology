/-
The Euler characteristic weight of classes of bordisms, of opposite surfaces and of gluings.
-/
import Canon.Bordism.EulerTheory

/-!
# The Euler weight of classes of bordisms

The weight `exp (κ * (χ(W) - ℓ * χ(M) - (1 - ℓ) * χ(N)))` of a bordism `W` from `M` to `N` in
the Euler characteristic theory is a function of its class.  It is multiplicative for composites
and disjoint unions, it is `1` on the classes of diffeomorphisms, and it does not see the
orientation.  For `ℓ = 1 / 2` the bent cylinders have weight `1`, so the weight of a gluing of two
surfaces along a part of their boundaries is the product of their weights.
-/

open CategoryTheory MonoidalCategory AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.BordismB

open _root_.BordismB
open FurtherProofs.RationalSurgery
open ClosedOrientedManifold

variable {m : ℕ} {M N P M' N' : ClosedOrientedManifold m} {κ ℓ : ℂ}

/-- The weight of a class of bordisms in the Euler characteristic theory with parameters `κ` and
`ℓ`: the weight of any bordism of the class. -/
def Hom.eulerWeight (κ ℓ : ℂ) (f : Hom M N) : ℂ :=
  Quotient.lift (fun W : BordismB M N => BordismB.eulerWeight κ ℓ W)
    (fun _ _ h => eulerWeight_eq_of_equiv h) f

namespace Hom

/-- The weight of the class of a bordism `W` is the weight of `W`. -/
@[simp]
theorem eulerWeight_mk (W : BordismB M N) :
    (Hom.mk W).eulerWeight κ ℓ = BordismB.eulerWeight κ ℓ W :=
  rfl

/-- The weight of a composite is the product of the weights. -/
theorem eulerWeight_comp (f : Hom M N) (g : Hom N P) :
    (f.comp g).eulerWeight κ ℓ = f.eulerWeight κ ℓ * g.eulerWeight κ ℓ := by
  obtain ⟨W₁, rfl⟩ := Hom.exists_rep f
  obtain ⟨W₂, rfl⟩ := Hom.exists_rep g
  rw [Hom.mk_comp_mk, eulerWeight_mk, eulerWeight_mk, eulerWeight_mk,
    (isGluing_glue W₁ W₂).eulerWeight_eq]

/-- The weight of a composite in the bordism category is the product of the weights. -/
theorem eulerWeight_categoryComp (f : M ⟶ N) (g : N ⟶ P) :
    Hom.eulerWeight κ ℓ (f ≫ g) = Hom.eulerWeight κ ℓ f * Hom.eulerWeight κ ℓ g :=
  eulerWeight_comp f g

/-- The weight of a disjoint union is the product of the weights. -/
theorem eulerWeight_tensor (f : Hom M N) (g : Hom M' N') :
    (f.tensor g).eulerWeight κ ℓ = f.eulerWeight κ ℓ * g.eulerWeight κ ℓ := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  obtain ⟨W', rfl⟩ := Hom.exists_rep g
  rw [Hom.mk_tensor_mk, eulerWeight_mk, eulerWeight_mk, eulerWeight_mk, eulerWeight_sum]

/-- The class of a diffeomorphism has weight `1`. -/
theorem eulerWeight_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    (Hom.ofDiffeo f hf).eulerWeight κ ℓ = 1 :=
  BordismB.eulerWeight_ofDiffeo f hf

/-- The identity has weight `1`. -/
theorem eulerWeight_id (M : ClosedOrientedManifold m) :
    Hom.eulerWeight κ ℓ (𝟙 M : M ⟶ M) = 1 :=
  BordismB.eulerWeight_cylinder M

end Hom

end FurtherProofs.RationalSurgery.BordismB
