import Canon.Lemmas.HigherCat.AlgUpleImage
import Canon.Lemmas.HigherCat.AlgUpleIso
import Canon.Lemmas.HigherCat.AlgUpleNerve
import Canon.Lemmas.HigherCat.MoritaDeltaZero
import Canon.Lemmas.HigherCat.SlicePowerMap

/-!
# The `Δᵐ`-object of composite algebras with no tensor products among the first ones

With no tensor products among the first ones (`n = 0`) an algebra of a power is an object and
a chain of maps of algebras is a simplex.  If every power of `p'` is isomorphic to the nerve of
a partial order, in which an equivalence of chains is an identity, the powers with discrete
levels, with the maps between the powers, form the `Δᵐ`-object of composite algebras of `p'`.

## Main results

* `HigherCat.powerChainMap`: the natural map from the powers with discrete levels to the
  `Δᵐ`-object of all maps.
* `HigherCat.isAlgDelta_discreteSpace_slicePower`: the powers with discrete levels form the
  `Δᵐ`-object of composite algebras.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace HigherCat

open NUpleSimplicialSpace

/-! ### Objects -/

/-- The image of an object under a composite is the image of its image. -/
theorem objMap_comp_apply {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X.Obj) : objMap (f ≫ g) x = objMap g (objMap f x) :=
  rfl

/-- On objects, the map of simplicial spaces with discrete levels induced by a map of
simplicial sets is the map on vertices. -/
theorem objMap_discreteSpace_map {Z Z' : SSet.{u}} (ψ : Z ⟶ Z') (v : Z _⦋0⦌) :
    objMap (discreteSpace.map ψ) v = ψ.app (op ⦋0⦌) v :=
  rfl

/-! ### The chain classified by a simplex -/

variable {m : ℕ} {C' : SSet.{u}} (p' : C' ⟶ NDelta.{u} (0 + m))

/-- The natural map from the powers of `p'`, with discrete levels, to the `Δᵐ`-object of all
maps into the simplicial sets containing the powers: a simplex of a power goes to the chain
that it classifies. -/
noncomputable def powerChainMap :
    slicePowerFunctor 0 p' ⋙ discreteSpace ⟶ deltaAmbient C' 0 m where
  app J := discreteSpace.map (slicePower 0 p' J.unop).ι ≫ algChainMap _
  naturality J J' g := by
    have h1 : discreteSpace.map (slicePowerMap p' g.unop) ≫
        discreteSpace.map (slicePower 0 p' J'.unop).ι =
        discreteSpace.map (slicePower 0 p' J.unop).ι ≫ discreteSpace.map
          ((MonoidalClosed.pre (NDelta.overMap.{u} g.unop)).app C' ▷ NDelta.{u} 0) := by
      rw [← Functor.map_comp, ← Functor.map_comp, slicePowerMap_ι]
    have h3 := algChainMap_naturality
      ((MonoidalClosed.pre (NDelta.overMap.{u} g.unop)).app C' ▷ NDelta.{u} 0)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ algChainMap _) h1).trans
      ((Category.assoc _ _ _).trans ((congrArg (discreteSpace.map _ ≫ ·) h3.symm).trans
        (Category.assoc _ _ _).symm)))

/-- With no tensor products among the first ones, if every power of `p'` is isomorphic to the
nerve of a partial order, the map sending a simplex of a power to the chain that it classifies
is injective at every level, and its image at the level `(I, [j])` is the space of chains of
`j` composable maps of composite algebras of the power. -/
theorem powerChainMap_mono_range
    (h : ∀ J : Fin m → SimplexCategory, ∃ (P : Type u) (_ : PartialOrder P),
      Nonempty (nerve P ≅ (slicePower 0 p' J : SSet.{u})))
    (J : Fin m → SimplexCategory) (K : Fin (0 + 1) → SimplexCategory) :
    Mono (((powerChainMap p').app (op J)).app (op K)) ∧
      Subcomplex.range (((powerChainMap p').app (op J)).app (op K)) =
        (algLevel (slicePower.proj 0 p' J) ((initFunctor 0).obj K) (K (Fin.last 0))).image
          (((algAmbient 0).map (slicePower 0 p' J).ι).app (op K)) := by
  obtain ⟨P, _, ⟨e⟩⟩ := h J
  have h1 : (powerChainMap p').app (op J) =
      algChainMap _ ≫ (algAmbient 0).map (slicePower 0 p' J).ι :=
    (algChainMap_naturality _).symm
  have h2 : algChainMap (slicePower 0 p' J : SSet.{u}) =
      discreteSpace.map e.inv ≫ algChainMap (nerve P) ≫ (algAmbient 0).map e.hom := by
    rw [algChainMap_naturality, ← Functor.map_comp_assoc, e.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have h3 : IsAlgEmbedding (slicePower.proj 0 p' J)
      (algChainMap (nerve P) ≫ (algAmbient 0).map e.hom) :=
    (isAlgEmbedding_algChainMap (e.hom ≫ slicePower.proj 0 p' J)).comp_iso_over e rfl
  obtain ⟨hm, hr⟩ := h3 K
  have hiso : IsIso ((discreteSpace.map e.inv).app (op K)) := inferInstance
  have hmono := mono_algAmbient_map_app (slicePower 0 p' J).ι (op K)
  have h2K : (algChainMap (slicePower 0 p' J : SSet.{u})).app (op K) =
      (discreteSpace.map e.inv).app (op K) ≫
        (algChainMap (nerve P) ≫ (algAmbient 0).map e.hom).app (op K) :=
    congrArg (fun φ => φ.app (op K)) h2
  have hm' : Mono ((algChainMap (slicePower 0 p' J : SSet.{u})).app (op K)) := by
    rw [h2K]
    infer_instance
  have hr' : Subcomplex.range ((algChainMap (slicePower 0 p' J : SSet.{u})).app (op K)) =
      algLevel (slicePower.proj 0 p' J) ((initFunctor 0).obj K) (K (Fin.last 0)) := by
    rw [h2K, Subcomplex.range_comp, Subcomplex.range_eq_top, Subcomplex.image_top]
    exact hr
  have h1K : ((powerChainMap p').app (op J)).app (op K) =
      (algChainMap (slicePower 0 p' J : SSet.{u})).app (op K) ≫
        ((algAmbient 0).map (slicePower 0 p' J).ι).app (op K) :=
    congrArg (fun φ => φ.app (op K)) h1
  rw [h1K]
  exact ⟨@mono_comp _ _ _ _ _ _ hm' _ hmono, (Subcomplex.range_comp _ _).trans
    (congrArg (fun S => Subcomplex.image S
      (((algAmbient 0).map (slicePower 0 p' J).ι).app (op K))) hr')⟩

/-- With no tensor products among the first ones, if every power of `p'` is isomorphic to the
nerve of a partial order, the powers with discrete levels form the `Δᵐ`-object of composite
algebras of `p'`: in each power an algebra is an object and a chain of maps of algebras is a
simplex. -/
theorem isAlgDelta_discreteSpace_slicePower
    (h : ∀ J : Fin m → SimplexCategory, ∃ (P : Type u) (_ : PartialOrder P),
      Nonempty (nerve P ≅ (slicePower 0 p' J : SSet.{u}))) :
    IsAlgDelta 0 m p' (slicePowerFunctor 0 p' ⋙ discreteSpace) :=
  ⟨powerChainMap p', powerChainMap_mono_range p' h⟩

end HigherCat
