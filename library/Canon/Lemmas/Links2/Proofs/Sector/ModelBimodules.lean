import Canon.Lemmas.Links2.Proofs.Sector.Bimodule
import Canon.Lemmas.Subfactor.SectorModel.BimFunctor

/-!
# The bimodules of an algebraic model of a subfactor

An algebraic model of a subfactor is a monoidal category that acts by sectors on a dense subalgebra
of the smaller factor `N`.  The sectors extend to `N`, and `Subfactor.SectorModel.bimFunctor` sends
each object to the bimodule of its sector.  This is the functor to the amplified endomorphisms of
`N`, followed by the official functor to the bimodules.

## Main definition and results

* `Published2.Links.Sector.modelFunctor`: the functor to the amplified endomorphisms.
* `Published2.Links.Sector.modelFunctor_obj_apply`, `modelFunctor_map`: it extends the functor of
  the model.
* `Published2.Links.Sector.bimFunctor_eq`: the functor to the bimodules.
-/

universe w v₁ u₁ v v'

open CategoryTheory Subfactor

namespace Published2.Links.Sector

set_option maxSynthPendingDepth 3

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  {a : D} [MonObj a] {dim : D → ℝ} (S : SectorModel.{v₁, u₁, v, v'} D a dim)
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (T : TracialData K) (π : S.R₀ ≃⋆ₐ[ℂ] T.alg) (hπ : ∀ x, T.tr (π x) = S.τ x)

/-- The functor from the category of a model to the amplified endomorphisms of the factor `N`. -/
noncomputable def modelFunctor : D ⥤ AmplifiedEnd ℂ (S.algN T π) :=
  (S.extension T π hπ).functor ⋙ functor ℂ (S.algN T π)

/-- On the dense subalgebra, the amplified endomorphism of an object is its sector in the model. -/
theorem modelFunctor_obj_apply (c : D) (x : S.N₀) :
    ((modelFunctor S T π hπ).obj c).toHom (S.clHom T π x) =
      ((S.Φ.obj c).toFun x).map (S.clHom T π) :=
  (S.extension T π hπ).ext_apply c x

/-- The intertwiner of a morphism has the entries of its matrix in the model. -/
theorem modelFunctor_map {c d : D} (g : c ⟶ d) :
    ((modelFunctor S T π hπ).map g).1 = (S.Φ.map g).mat.map (S.clHom T π) :=
  rfl

/-- **The functors to the bimodules agree.**  The functor from the category of a model to the
bimodules over `N` sends an object to the official bimodule of its amplified endomorphism, and a
morphism to the map of bimodules of its intertwiner. -/
theorem bimFunctor_eq : S.bimFunctor T π hπ =
    modelFunctor S T π hπ ⋙ AmplifiedEnd.bimoduleFunctor ℂ (S.algN T π) :=
  rfl

end Published2.Links.Sector
