import Canon.HigherCat.AlgUple
import Canon.Lemmas.HigherCat.UpleSubspace
import Canon.Lemmas.InfinityCat.TruthValuesRestriction

/-!
# Existence of the uple space of composite algebras

The spaces of chains of composite algebras of `p : C ⟶ N((Δⁿ)ᵒᵖ)` form an uple space as soon
as restriction along the morphisms of `Δⁿ` carries composite algebras to composite algebras.
This holds for every pullback of the symmetric monoidal infinity-category of truth values
along the nerve of the cut functor, so the truth values with `n` compatible tensor products
have an uple space of composite algebras.

## Main results

* `HigherCat.exists_isAlgUple_of_isComposite_comp`: the criterion.
* `HigherCat.exists_isAlgUple_of_isPullback`: the truth values.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits InfinityCat

namespace HigherCat

variable {n : ℕ} {C : SSet.{u}}

/-! ### Stability under the structure maps -/

/-- If restriction along the maps between the nerves of the opposites of the categories
`Δⁿ_{/I}` sends the simplicial sets of composite algebras into each other, then the structure
maps of the uple space of all maps send chains of composite algebras to chains of composite
algebras. -/
theorem image_algLevel_le (p : C ⟶ NDelta.{u} n)
    (h : ∀ {I I' : Fin n → SimplexCategory} (g : I ⟶ I'),
      (compositeAlg p I').image
        ((MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map g)).app C) ≤ compositeAlg p I)
    {K K' : Fin (n + 1) → SimplexCategory} (f : K ⟶ K') :
    (algLevel p ((initFunctor n).obj K') (K' (Fin.last n))).image
        (((algAmbient n).obj C).map f.op) ≤
      algLevel p ((initFunctor n).obj K) (K (Fin.last n)) :=
  image_range_core_ihom_le (h ((initFunctor n).map f)) (stdSimplex.{u}.map (f (Fin.last n)))

/-- If restricting a composite algebra of shape `I'` along a morphism `g : I ⟶ I'` always
gives a composite algebra of shape `I`, then restriction along `g` sends the simplicial set of
composite algebras of shape `I'` into that of shape `I`. -/
theorem image_compositeAlg_le (p : C ⟶ NDelta.{u} n) {I I' : Fin n → SimplexCategory}
    (g : I ⟶ I')
    (h : ∀ M : NDelta.over.{u} I' ⟶ C, DeltaAlg.IsComposite p I' M →
      DeltaAlg.IsComposite p I ((NDelta.overFunctor.{u} n).map g ≫ M)) :
    (compositeAlg p I').image ((MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map g)).app C) ≤
      compositeAlg p I := by
  let F : NDelta.over.{u} I ⟶ NDelta.over.{u} I' := (NDelta.overFunctor.{u} n).map g
  have h1 : compositeAlg p I' ≤ fibre ((ihom (NDelta.over.{u} I')).map p)
      (homVertexEquiv _ _ (NDelta.overProj.{u} I')) ⊓
      fullSubcomplex _ {x | DeltaAlg.IsComposite p I' ((homVertexEquiv _ _).symm x)} :=
    fun Δ s hs => ⟨hs.1.1, hs.2⟩
  have h2 : fibre ((ihom (NDelta.over.{u} I)).map p)
      (homVertexEquiv _ _ (F ≫ NDelta.overProj.{u} I')) ⊓
      fullSubcomplex _ {x | DeltaAlg.IsComposite p I ((homVertexEquiv _ _).symm x)} ≤
      compositeAlg p I :=
    fun Δ s hs => ⟨⟨hs.1, fun v => (hs.2 v).2.2.1⟩, hs.2⟩
  exact ((Subcomplex.image_monotone _ h1).trans
    (image_fibre_inf_fullSubcomplex_pre_le F p (NDelta.overProj.{u} I') h)).trans h2

/-! ### Existence -/

/-- The uple space of composite algebras of `p : C ⟶ N((Δⁿ)ᵒᵖ)` exists as soon as restricting
a composite algebra of shape `I'` along a morphism `I ⟶ I'` of `Δⁿ` always gives a composite
algebra of shape `I`: the spaces of chains of composite algebras are then stable under the
structure maps of the uple space of all maps. -/
theorem exists_isAlgUple_of_isComposite_comp (p : C ⟶ NDelta.{u} n)
    (h : ∀ {I I' : Fin n → SimplexCategory} (g : I ⟶ I') (M : NDelta.over.{u} I' ⟶ C),
      DeltaAlg.IsComposite p I' M →
        DeltaAlg.IsComposite p I ((NDelta.overFunctor.{u} n).map g ≫ M)) :
    ∃ Y : NUpleSimplicialSpace.{u} (n + 1), IsAlgUple p Y := by
  obtain ⟨Y, ι, hι⟩ := exists_hom_range_eq (X := (algAmbient n).obj C)
    (fun K => algLevel p ((initFunctor n).obj K) (K (Fin.last n)))
    (fun f => image_algLevel_le p (fun g => image_compositeAlg_le p g (h g)) f)
  exact ⟨Y, ι, hι⟩

/-- Every pullback of the symmetric monoidal infinity-category of truth values along the nerve
of the cut functor has an uple space of composite algebras: the restriction of a composite
algebra of truth values along a morphism of shapes is composite. -/
theorem exists_isAlgUple_of_isPullback {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}
    (sq : IsPullback t p PropFam.proj.{u} (NDelta.cut.{u} n)) :
    ∃ Y : NUpleSimplicialSpace.{u} (n + 1), IsAlgUple p Y :=
  exists_isAlgUple_of_isComposite_comp p fun g M hM =>
    PropFam.isComposite_nerveMap_over_map_comp sq ((DeltaN.lift.{u} n).map g) M hM

end HigherCat
