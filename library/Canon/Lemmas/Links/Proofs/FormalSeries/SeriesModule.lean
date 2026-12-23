import Canon.Hadic.Module
import Canon.Lemmas.Quantization.SeriesModule
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Morphisms of modules of formal series

A morphism of the modules `V⟦h⟧` and `W⟦h⟧` of formal series over `k⟦h⟧` is a `k⟦h⟧`-linear map. In
the library it is also written as a series `∑ fₙ hⁿ` of `k`-linear maps from `V` to `W`
(`FormalHom.SeriesModule.Hom`). The two agree, with their identities and compositions. When `V` and
`W` are free over `k`, they are the morphisms of topologically free modules
`Hadic.TopologicallyFreeModule` over the algebra `k⟦h⟧`.

## Main results

* `Published.Links.SeriesModule.homEquiv`: series of `k`-linear maps are `k⟦h⟧`-linear maps.
* `Published.Links.SeriesModule.fullyFaithful`: this is compatible with identities and compositions.
* `Published.Links.SeriesModule.ofTopologicallyFreeFullyFaithful`,
  `Published.Links.SeriesModule.exists_ofTopologicallyFree_iff`: the topologically free modules over
  `k⟦h⟧` are the modules of formal series over free `k`-modules, with the same morphisms.
-/

open CategoryTheory PowerSeries FormalHom Finset

universe u w

namespace Published.Links.SeriesModule

variable {k : Type u} [CommRing k]

/-- **Morphisms of modules of formal series.** The morphisms `FormalHom.SeriesModule.Hom` from `V`
to `W`, which are series of `k`-linear maps, are the `k⟦h⟧`-linear maps (`LinearMap`) from `V⟦h⟧` to
`W⟦h⟧`: the series `∑ fₙ hⁿ` is the linear map that takes `∑ vₙ hⁿ` to the series whose coefficient
of `hⁿ` is the sum of the `fᵢ vⱼ` with `i + j = n`. -/
noncomputable def homEquiv (X Y : FormalHom.SeriesModule.{u, w} k) :
    FormalHom.SeriesModule.Hom X Y ≃ (Series X.carrier →ₗ[k⟦X⟧] Series Y.carrier) :=
  Equiv.ofBijective (fun f => Series.ofHom f.series)
    ⟨fun _ _ h => FormalHom.SeriesModule.Hom.ext (Series.ofHom_injective h), fun F =>
      (Series.ofHom_surjective F).imp' FormalHom.SeriesModule.Hom.mk fun _ h => h⟩

/-- The coefficients of the image of a formal series under a series of linear maps. -/
theorem coeff_homEquiv {X Y : FormalHom.SeriesModule.{u, w} k}
    (f : FormalHom.SeriesModule.Hom X Y) (v : Series X.carrier) (n : ℕ) :
    (homEquiv X Y f v).coeff n = ∑ p ∈ antidiagonal n, f.series p.1 (v.coeff p.2) :=
  rfl

/-- The identity is the identity map of `V⟦h⟧`. -/
theorem homEquiv_id (X : FormalHom.SeriesModule.{u, w} k) : homEquiv X X (𝟙 X) = LinearMap.id :=
  Series.ofHom_const_id

/-- Composition of series of linear maps is composition of `k⟦h⟧`-linear maps. -/
theorem homEquiv_comp {X Y Z : FormalHom.SeriesModule.{u, w} k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homEquiv X Z (f ≫ g) = homEquiv Y Z g ∘ₗ homEquiv X Y f :=
  Series.ofHom_comp g.series f.series

/-- The functor that takes a `k`-module `V` to the `k⟦h⟧`-module `V⟦h⟧`. -/
noncomputable def toModuleCat :
    FormalHom.SeriesModule.{u, w} k ⥤ ModuleCat.{max u w} k⟦X⟧ where
  obj X := ModuleCat.of k⟦X⟧ (Series X.carrier)
  map f := ModuleCat.ofHom (homEquiv _ _ f)
  map_id X := ModuleCat.hom_ext (homEquiv_id X)
  map_comp f g := ModuleCat.hom_ext (homEquiv_comp f g)

/-- Series of `k`-linear maps, with their identities and compositions, are the `k⟦h⟧`-linear maps
between modules of formal series. -/
noncomputable def fullyFaithful : (toModuleCat.{u, w} (k := k)).FullyFaithful where
  preimage f := (homEquiv _ _).symm f.hom
  map_preimage f := ModuleCat.hom_ext ((homEquiv _ _).apply_symm_apply f.hom)
  preimage_map f := (homEquiv _ _).symm_apply_apply f

/-- Every series of linear maps commutes with the action of the power series of scalars. -/
theorem intertwines {X Y : Hadic.TopologicallyFreeModule k k⟦X⟧} (f : ℕ → (X.V →ₗ[k] Y.V))
    (a : k⟦X⟧) : Hadic.Intertwines f (X.ρ a) (Y.ρ a) := by
  have hX : X.ρ a = algebraMap k⟦X⟧ _ a := X.ρ.commutes a
  have hY : Y.ρ a = algebraMap k⟦X⟧ _ a := Y.ρ.commutes a
  rw [hX, hY]
  exact comp_ofSeries_map_algebraMap f a

/-- The functor that takes a topologically free module `V⟦h⟧` over `k⟦h⟧` to the `k`-module `V`. -/
noncomputable def ofTopologicallyFree :
    Hadic.TopologicallyFreeModule k k⟦X⟧ ⥤ FormalHom.SeriesModule.{u, u} k where
  obj X := ⟨X.V⟩
  map f := ⟨f.1⟩

/-- The morphisms of topologically free modules over `k⟦h⟧` are all series of linear maps. -/
noncomputable def ofTopologicallyFreeFullyFaithful :
    (ofTopologicallyFree (k := k)).FullyFaithful where
  preimage f := ⟨f.series, intertwines f.series⟩

/-- The modules of formal series over a free `k`-module are the topologically free modules over
`k⟦h⟧`. -/
theorem exists_ofTopologicallyFree_iff (M : FormalHom.SeriesModule.{u, u} k) :
    (∃ X, ofTopologicallyFree.obj X = M) ↔ Module.Free k M.carrier := by
  constructor
  · rintro ⟨X, rfl⟩
    exact X.free
  · intro h
    exact ⟨{ V := M.carrier, ρ := Algebra.ofId _ _ }, rfl⟩

end Published.Links.SeriesModule
