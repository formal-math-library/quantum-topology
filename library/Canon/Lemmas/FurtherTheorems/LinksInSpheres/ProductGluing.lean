/-
A gluing of two bordisms on products with an interval is again one.
-/
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.GluingCongr
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.ProductBordism

/-!
# Gluings of bordisms on products

Let the manifolds of two composable bordisms between connected closed manifolds be diffeomorphic
to products with an interval.  Both bordisms are then attached to diffeomorphisms, and a gluing of
them is attached to the composite; so its manifold is a product with an interval as well.

## Main result

* `FurtherTheorems.LinksInSpheres.nonempty_diffeomorph_prod_of_isGluing`: a gluing of products is a
  product.
-/

open Set BordismB Manifold
open scoped Manifold ContDiff

namespace FurtherTheorems.LinksInSpheres

variable {m : ℕ} {L M N : ClosedOrientedManifold m} {W₁ : BordismB L M} {W₂ : BordismB M N}
  {W : BordismB L N} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}
  {Q Q' P : Type} [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Q]
  [TopologicalSpace Q'] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Q']
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin m)) P]

/-- Glue two bordisms between connected manifolds whose manifolds are products with an interval.
The manifold of the gluing is the product of an interval and the first end. -/
theorem nonempty_diffeomorph_prod_of_isGluing [PreconnectedSpace L.carrier]
    [PreconnectedSpace M.carrier] [PreconnectedSpace N.carrier] [Nonempty L.carrier]
    (h : IsGluing W₁ W₂ W j₁ j₂)
    (e₁ : W₁.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × Q))
    (e₂ : W₂.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × Q'))
    (f : L.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P) :
    Nonempty (W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × P)) := by
  obtain ⟨φ, hφ, h₁⟩ := exists_equiv_ofDiffeo_of_product e₁
  have : Nonempty M.carrier := ‹Nonempty L.carrier›.map φ
  obtain ⟨ψ, hψ, h₂⟩ := exists_equiv_ofDiffeo_of_product e₂
  obtain ⟨k₁, k₂, hk⟩ := exists_isGluing_ofDiffeo φ hφ ψ hψ (hφ.diffeomorph_trans hψ)
  obtain ⟨Ψ, -⟩ := h.equiv_of_equiv hk h₁ h₂
  exact ⟨(Ψ.trans (cylinderDiffeomorph L)).trans
    ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr f)⟩

end FurtherTheorems.LinksInSpheres
