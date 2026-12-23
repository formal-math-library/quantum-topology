import Canon.Lemmas.Links3.Proofs.Hopf.FiniteComodules

/-!
# The tensor products of comodules in the two parts of the library

The equivalence of the two categories of finite-dimensional comodules over a bialgebra carries the
tensor products of comodules and of maps, the unit comodule and the associativity isomorphisms to
those of the official monoidal category.
-/

open Canon CategoryTheory MonoidalCategory Published3.Links.FiniteComodules

universe u v

namespace Published3.Links.ComoduleTensor

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]

/-- The tensor products of comodules agree. -/
theorem toFDComod_tensor (V W : FDComodule k H) :
    (toFDComod k H).obj (FDComodule.tensor V W) =
      (toFDComod k H).obj V ⊗ (toFDComod k H).obj W :=
  rfl

/-- The unit comodules agree. -/
theorem toFDComod_unit : (toFDComod k H).obj FDComodule.unit = 𝟙_ (FDComod k H) :=
  rfl

/-- The tensor products of maps of comodules agree. -/
theorem toFDComod_mapTensor {V V' W W' : FDComodule k H} (f : V ⟶ V') (g : W ⟶ W') :
    (toFDComod k H).map (FDComodule.mapTensor f g) =
      (toFDComod k H).map f ⊗ₘ (toFDComod k H).map g :=
  rfl

/-- The associativity isomorphisms agree. -/
theorem toFDComod_assocIso (U V W : FDComodule k H) :
    (toFDComod k H).mapIso (FDComodule.assocIso U V W) =
      α_ ((toFDComod k H).obj U) ((toFDComod k H).obj V) ((toFDComod k H).obj W) :=
  rfl

end Published3.Links.ComoduleTensor
