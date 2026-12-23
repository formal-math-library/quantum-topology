import Canon.Lemmas.HigherCat.AlgUpleImage
import Canon.Lemmas.HigherCat.AlgUpleIso
import Canon.Lemmas.HigherCat.AlgUpleNerve
import Canon.Lemmas.HigherCat.DeltaPowerMap

/-!
# The `Γ`-object of composite algebras with no tensor products used

With no tensor products used to form algebras (`n = 0`) an algebra of a power is an object and
a chain of maps of algebras is a simplex.  If every power of `q` is isomorphic to the nerve of
a partial order, in which an equivalence of chains is an identity, the powers with discrete
levels, with the maps between the powers, form the `Γ`-object of composite algebras of `q`.

## Main results

* `HigherCat.gammaChainMap`: the natural map from the powers with discrete levels to the
  `Γ`-object of all maps.
* `HigherCat.isAlgGamma_discreteSpace_deltaPower`: the powers with discrete levels form the
  `Γ`-object of composite algebras.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace HigherCat

variable {V : SSet.{u}} (q : V ⟶ NFin.{u})

/-- The natural map from the powers of `q`, with discrete levels, to the `Γ`-object of all
maps into the simplicial sets containing the powers: a simplex of a power goes to the chain
that it classifies. -/
noncomputable def gammaChainMap :
    deltaPowerFunctor q 0 ⋙ discreteSpace ⟶ gammaAmbient V 0 where
  app m := discreteSpace.map (deltaPower q 0 m).ι ≫ algChainMap _
  naturality m m' f := by
    have h1 : discreteSpace.map (deltaPowerMap q 0 f) ≫
        discreteSpace.map (deltaPower q 0 m').ι =
        discreteSpace.map (deltaPower q 0 m).ι ≫ discreteSpace.map
          ((MonoidalClosed.pre (gammaUnder.{u}.map f.op)).app V ▷ NDelta.{u} 0) := by
      rw [← Functor.map_comp, ← Functor.map_comp, deltaPowerMap_ι]
    have h3 := algChainMap_naturality
      ((MonoidalClosed.pre (gammaUnder.{u}.map f.op)).app V ▷ NDelta.{u} 0)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ algChainMap _) h1).trans
      ((Category.assoc _ _ _).trans ((congrArg (discreteSpace.map _ ≫ ·) h3.symm).trans
        (Category.assoc _ _ _).symm)))

/-- With no tensor products used to form algebras, if every power of `q` is isomorphic to the
nerve of a partial order, the map sending a simplex of a power to the chain that it classifies
is injective at every level, and its image at the level `[j]` is the space of chains of `j`
composable maps of composite algebras of the power. -/
theorem gammaChainMap_mono_range
    (h : ∀ m : SegalGamma, ∃ (P : Type u) (_ : PartialOrder P),
      Nonempty (nerve P ≅ (deltaPower q 0 m : SSet.{u})))
    (m : SegalGamma) (K : Fin (0 + 1) → SimplexCategory) :
    Mono (((gammaChainMap q).app m).app (op K)) ∧
      Subcomplex.range (((gammaChainMap q).app m).app (op K)) =
        (algLevel (deltaPower.proj q 0 m) ((initFunctor 0).obj K) (K (Fin.last 0))).image
          (((algAmbient 0).map (deltaPower q 0 m).ι).app (op K)) := by
  obtain ⟨P, _, ⟨e⟩⟩ := h m
  have h1 : (gammaChainMap q).app m =
      algChainMap _ ≫ (algAmbient 0).map (deltaPower q 0 m).ι :=
    (algChainMap_naturality _).symm
  have h2 : algChainMap (deltaPower q 0 m : SSet.{u}) =
      discreteSpace.map e.inv ≫ algChainMap (nerve P) ≫ (algAmbient 0).map e.hom := by
    rw [algChainMap_naturality, ← Functor.map_comp_assoc, e.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have h3 : IsAlgEmbedding (deltaPower.proj q 0 m)
      (algChainMap (nerve P) ≫ (algAmbient 0).map e.hom) :=
    (isAlgEmbedding_algChainMap (e.hom ≫ deltaPower.proj q 0 m)).comp_iso_over e rfl
  obtain ⟨hm, hr⟩ := h3 K
  have hiso : IsIso ((discreteSpace.map e.inv).app (op K)) := inferInstance
  have hmono := mono_algAmbient_map_app (deltaPower q 0 m).ι (op K)
  have h2K : (algChainMap (deltaPower q 0 m : SSet.{u})).app (op K) =
      (discreteSpace.map e.inv).app (op K) ≫
        (algChainMap (nerve P) ≫ (algAmbient 0).map e.hom).app (op K) :=
    congrArg (fun φ => φ.app (op K)) h2
  have hm' : Mono ((algChainMap (deltaPower q 0 m : SSet.{u})).app (op K)) := by
    rw [h2K]
    infer_instance
  have hr' : Subcomplex.range ((algChainMap (deltaPower q 0 m : SSet.{u})).app (op K)) =
      algLevel (deltaPower.proj q 0 m) ((initFunctor 0).obj K) (K (Fin.last 0)) := by
    rw [h2K, Subcomplex.range_comp, Subcomplex.range_eq_top, Subcomplex.image_top]
    exact hr
  have h1K : ((gammaChainMap q).app m).app (op K) =
      (algChainMap (deltaPower q 0 m : SSet.{u})).app (op K) ≫
        ((algAmbient 0).map (deltaPower q 0 m).ι).app (op K) :=
    congrArg (fun φ => φ.app (op K)) h1
  rw [h1K]
  exact ⟨@mono_comp _ _ _ _ _ _ hm' _ hmono, (Subcomplex.range_comp _ _).trans
    (congrArg (fun S => Subcomplex.image S
      (((algAmbient 0).map (deltaPower q 0 m).ι).app (op K))) hr')⟩

/-- With no tensor products used to form algebras, if every power of `q` is isomorphic to the
nerve of a partial order, the powers with discrete levels form the `Γ`-object of composite
algebras of `q`: in each power an algebra is an object and a chain of maps of algebras is a
simplex. -/
theorem isAlgGamma_discreteSpace_deltaPower
    (h : ∀ m : SegalGamma, ∃ (P : Type u) (_ : PartialOrder P),
      Nonempty (nerve P ≅ (deltaPower q 0 m : SSet.{u}))) :
    IsAlgGamma q 0 (deltaPowerFunctor q 0 ⋙ discreteSpace) :=
  ⟨gammaChainMap q, gammaChainMap_mono_range q h⟩

end HigherCat
