/-
Bimodule functors out of a free module category, evaluated at its generator.
-/
import Canon.Lemmas.TensorCat.CommModules.Coherence
import Canon.Lemmas.TensorCat.Dual.Evaluation
import Canon.TensorCat.TC.Bicategory

/-!
# Functors out of a free module category

Let `M` be a `Vect`–`C` bimodule category that is free on an object `o`: `c ↦ o ⊙ᵣ c` is an
equivalence from `C`.  Evaluation at `o` is fully faithful on bimodule functors out of `M`, and it
carries composition with an endofunctor of `M` to the action of `C`.

* `HigherFusion.ArrowModule.evalAt`, `HigherFusion.ArrowModule.faithful_evalAt`,
  `HigherFusion.ArrowModule.full_evalAt`.
* `HigherFusion.ArrowModule.endCoord`: an endofunctor of `M` as an object of `C`.
* `HigherFusion.ArrowModule.evalCompIso`, `HigherFusion.ArrowModule.evalCompIso_naturality`: the
  value of a composite.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

noncomputable section

namespace HigherFusion.ArrowModule

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
  {M N : FinBimodCat k (FinTensorCat.vect k) C}

/-- A natural transformation between bimodule functors out of a `Vect`–`C` bimodule category that
commutes with the right lineators is a bimodule transformation. -/
theorem isBimoduleTransformation_of_right {F G : M ⟶ N} (η : F.toFunctor ⟶ G.toFunctor)
    (h : ∀ (m : M.carrier) (d : C.carrier),
      δᵣ F.toFunctor m d ≫ η.app m ⊵ᵣ d = η.app (m ⊙ᵣ d) ≫ δᵣ G.toFunctor m d) :
    IsBimoduleTransformation (FinTensorCat.vect k).carrier C.carrier η := by
  refine ⟨fun c m => ?_, h⟩
  refine CommModules.eq_of_natural_of_unit (S := k) (k := k)
    (Φ := (MonoidalLeftAction.curriedAction (FinTensorCat.vect k).carrier M.carrier).flip.obj m ⋙
      F.toFunctor)
    (Ψ := (MonoidalLeftAction.curriedAction (FinTensorCat.vect k).carrier N.carrier).flip.obj
      (G.toFunctor.obj m))
    ((M.leftAction_bilinear.2 m).comp F.isRightExactLinear)
    (fun X : (FinTensorCat.vect k).carrier => δₗ F.toFunctor X m ≫ X ⊴ₗ η.app m)
    (fun X : (FinTensorCat.vect k).carrier => η.app (X ⊙ₗ m) ≫ δₗ G.toFunctor X m) ?_ ?_ ?_ c
  · intro (X : (FinTensorCat.vect k).carrier) (X' : (FinTensorCat.vect k).carrier) (f : X ⟶ X')
    change F.toFunctor.map (f ⊵ₗ m) ≫ δₗ F.toFunctor X' m ≫ X' ⊴ₗ η.app m =
      (δₗ F.toFunctor X m ≫ X ⊴ₗ η.app m) ≫ f ⊵ₗ G.toFunctor.obj m
    rw [δₗ_naturality_left_assoc, Category.assoc, MonoidalLeftAction.action_exchange]
  · intro (X : (FinTensorCat.vect k).carrier) (X' : (FinTensorCat.vect k).carrier) (f : X ⟶ X')
    change F.toFunctor.map (f ⊵ₗ m) ≫ η.app (X' ⊙ₗ m) ≫ δₗ G.toFunctor X' m =
      (η.app (X ⊙ₗ m) ≫ δₗ G.toFunctor X m) ≫ f ⊵ₗ G.toFunctor.obj m
    rw [η.naturality_assoc, δₗ_naturality_left, Category.assoc]
  · change δₗ F.toFunctor (𝟙_ (FinTensorCat.vect k).carrier) m ≫
        𝟙_ (FinTensorCat.vect k).carrier ⊴ₗ η.app m =
      η.app (𝟙_ (FinTensorCat.vect k).carrier ⊙ₗ m) ≫
        δₗ G.toFunctor (𝟙_ (FinTensorCat.vect k).carrier) m
    rw [← cancel_mono (λₗ (G.toFunctor.obj m)).hom, Category.assoc, Category.assoc,
      δₗ_unitality_hom, ← MonoidalLeftAction.actionUnitIso_hom_naturality,
      δₗ_unitality_hom_assoc, η.naturality]

variable (o : M.carrier)

/-- The functor `c ↦ o ⊙ᵣ c`. -/
abbrev orbit : C.carrier ⥤ M.carrier :=
  (MonoidalRightAction.curriedAction C.carrier M.carrier).flip.obj o

variable (N) in
/-- Evaluation at `o`. -/
def evalAt : (M ⟶ N) ⥤ N.carrier where
  obj f := f.toFunctor.obj o
  map η := η.1.app o
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The value on an orbit is the value at `o` acted on. -/
def orbitIso (f : M ⟶ N) (c : C.carrier) :
    f.toFunctor.obj (o ⊙ᵣ c) ≅ f.toFunctor.obj o ⊙ᵣ c where
  hom := δᵣ f.toFunctor o c
  inv := μᵣ f.toFunctor o c
  hom_inv_id := Functor.RightLinear.δᵣ_comp_μᵣ _ _ _
  inv_hom_id := Functor.RightLinear.μᵣ_comp_δᵣ _ _ _

variable [(orbit o).IsEquivalence]

/-- Evaluation at the generator is faithful. -/
instance faithful_evalAt : (evalAt N o).Faithful where
  map_injective {f f' η θ} h := BimoduleFunctor.hom_ext (by
    ext x
    let i := (orbit o).objObjPreimageIso x
    refine (cancel_epi (f.toFunctor.map i.hom)).1 ?_
    rw [η.1.naturality, θ.1.naturality]
    refine congrArg (· ≫ f'.toFunctor.map i.hom) ?_
    refine (cancel_mono (orbitIso o f' ((orbit o).objPreimage x)).hom).1 ?_
    change η.1.app (o ⊙ᵣ _) ≫ δᵣ f'.toFunctor o _ = θ.1.app (o ⊙ᵣ _) ≫ δᵣ f'.toFunctor o _
    rw [← η.2.2, ← θ.2.2]
    exact congrArg (fun t => δᵣ f.toFunctor o _ ≫ t ⊵ᵣ _) h)

/-- A morphism of the values at the generator comes from a transformation. -/
instance full_evalAt : (evalAt N o).Full where
  map_surjective {f f'} u := by
    let u₀ : f.toFunctor.obj o ⟶ f'.toFunctor.obj o := u
    let θ : orbit o ⋙ f.toFunctor ⟶ orbit o ⋙ f'.toFunctor :=
      { app := fun c => δᵣ f.toFunctor o c ≫ u₀ ⊵ᵣ c ≫ μᵣ f'.toFunctor o c
        naturality := fun c c' g => by
          change f.toFunctor.map (o ⊴ᵣ g) ≫ δᵣ f.toFunctor o c' ≫ u₀ ⊵ᵣ c' ≫
              μᵣ f'.toFunctor o c' =
            (δᵣ f.toFunctor o c ≫ u₀ ⊵ᵣ c ≫ μᵣ f'.toFunctor o c) ≫ f'.toFunctor.map (o ⊴ᵣ g)
          rw [δᵣ_naturality_right_assoc, MonoidalRightAction.action_exchange_assoc,
            μᵣ_naturality_right, Category.assoc, Category.assoc] }
    obtain ⟨η, hη⟩ := ((Functor.whiskeringLeft C.carrier M.carrier N.carrier).obj
      (orbit o)).map_surjective θ
    have hη' : ∀ c, η.app (o ⊙ᵣ c) = δᵣ f.toFunctor o c ≫ u₀ ⊵ᵣ c ≫ μᵣ f'.toFunctor o c :=
      fun c => congrArg (fun t : orbit o ⋙ f.toFunctor ⟶ orbit o ⋙ f'.toFunctor => t.app c) hη
    have hu : η.app o = u₀ := by
      have h := η.naturality (ρᵣ[C.carrier] o).hom
      rw [← cancel_epi (f.toFunctor.map (ρᵣ[C.carrier] o).hom), h, hη']
      have e : μᵣ f'.toFunctor o (𝟙_ C.carrier) ≫ f'.toFunctor.map (ρᵣ[C.carrier] o).hom =
          (ρᵣ[C.carrier] (f'.toFunctor.obj o)).hom := by
        rw [← δᵣ_unitality_hom, Functor.RightLinear.μᵣ_comp_δᵣ_assoc]
      simp only [Category.assoc]
      rw [e, ← MonoidalRightAction.actionUnitIso_hom_naturality, δᵣ_unitality_hom_assoc]
    have hlin : ∀ c d : C.carrier, δᵣ f.toFunctor (o ⊙ᵣ c) d ≫ η.app (o ⊙ᵣ c) ⊵ᵣ d =
        η.app ((o ⊙ᵣ c) ⊙ᵣ d) ≫ δᵣ f'.toFunctor (o ⊙ᵣ c) d := fun c d => by
      have hμ : ∀ c : C.carrier, μᵣ f'.toFunctor o c ≫ δᵣ f'.toFunctor o c = 𝟙 _ :=
        fun c => Functor.RightLinear.μᵣ_comp_δᵣ f'.toFunctor o c
      have a : ∀ (h : M ⟶ N), δᵣ h.toFunctor o (c ⊗ d) ≫ (αᵣ (h.toFunctor.obj o) c d).hom =
          h.toFunctor.map (αᵣ o c d).hom ≫ δᵣ h.toFunctor (o ⊙ᵣ c) d ≫
            δᵣ h.toFunctor o c ⊵ᵣ d :=
        fun h => δᵣ_associativity h.toFunctor o c d
      refine (cancel_epi (f.toFunctor.map (αᵣ o c d).hom)).1 ?_
      refine (cancel_mono (δᵣ f'.toFunctor o c ⊵ᵣ d)).1 ?_
      simp only [Category.assoc]
      rw [hη', ← MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc, hμ,
        Category.comp_id, MonoidalRightAction.comp_actionHomLeft, ← reassoc_of% (a f),
        η.naturality_assoc, ← a f', hη', Category.assoc, Category.assoc, reassoc_of% (hμ _),
        MonoidalRightAction.actionHomLeft_tensor]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine ⟨⟨η, isBimoduleTransformation_of_right η fun x d => ?_⟩, hu⟩
    let i := (orbit o).objObjPreimageIso x
    rw [← cancel_epi (f.toFunctor.map (i.hom ⊵ᵣ d)), δᵣ_naturality_left_assoc,
      η.naturality_assoc, δᵣ_naturality_left, ← MonoidalRightAction.comp_actionHomLeft,
      η.naturality, MonoidalRightAction.comp_actionHomLeft]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hlin _ d))).trans
      (Category.assoc _ _ _)

/-- An endofunctor of `M` as an object of `C`. -/
def endCoord : (M ⟶ M) ⥤ C.carrier :=
  evalAt M o ⋙ (orbit o).inv

/-- The orbit of the coordinate is the value at the generator. -/
def endCoordIso (g : M ⟶ M) : o ⊙ᵣ (endCoord o).obj g ≅ g.toFunctor.obj o :=
  (orbit o).asEquivalence.counitIso.app (g.toFunctor.obj o)

/-- The value of a composite is the value of the second functor acted on by the coordinate of
the first. -/
def evalCompIso (g : M ⟶ M) (f : M ⟶ N) :
    (evalAt N o).obj (g ≫ f) ≅ (evalAt N o).obj f ⊙ᵣ (endCoord o).obj g :=
  f.toFunctor.mapIso (endCoordIso o g).symm ≪≫ orbitIso o f _

/-- The values of composites are natural in both functors. -/
theorem evalCompIso_naturality {g g' : M ⟶ M} {f f' : M ⟶ N} (η : g ⟶ g') (θ : f ⟶ f') :
    (evalAt N o).map (Bicategory.whiskerRight η f ≫ Bicategory.whiskerLeft g' θ) ≫
        (evalCompIso o g' f').hom =
      (evalCompIso o g f).hom ≫ (evalAt N o).map θ ⊵ᵣ (endCoord o).obj g ≫
        (evalAt N o).obj f' ⊴ᵣ (endCoord o).map η := by
  have hη : η.1.app o ≫ (endCoordIso o g').inv =
      (endCoordIso o g).inv ≫ o ⊴ᵣ (endCoord o).map η :=
    (orbit o).asEquivalence.counitIso.inv.naturality (η.1.app o)
  change (f.toFunctor.map (η.1.app o) ≫ θ.1.app _) ≫
      f'.toFunctor.map (endCoordIso o g').inv ≫ δᵣ f'.toFunctor o _ =
    (f.toFunctor.map (endCoordIso o g).inv ≫ δᵣ f.toFunctor o _) ≫ θ.1.app o ⊵ᵣ _ ≫
      f'.toFunctor.obj o ⊴ᵣ _
  rw [Category.assoc, Category.assoc, ← θ.1.naturality_assoc, ← f.toFunctor.map_comp_assoc, hη,
    f.toFunctor.map_comp_assoc, ← θ.2.2, δᵣ_naturality_right_assoc,
    MonoidalRightAction.action_exchange]

end HigherFusion.ArrowModule
