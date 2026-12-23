import Canon.Lemmas.InfinityCat.PathFibreProduct.RigidifiedFibreMap
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ComponentsFunctor
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.LoopsPullback

/-!
# Components of pulled back left fibrations

Pullback along a functor composes the functor of components with it, and maps that are bijective
on components give isomorphisms of functors of components.

## Main definitions

* `LanglandsSpectral.componentsIso`, `LanglandsSpectral.componentsPullbackIso`.
-/

universe v u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {C C' : Type u} [Category.{v} C] [Category.{v} C']
  {D D' D'' : Over (nerve C : SSet.{max u v})} (hD : leftFibrations D.hom)
  (hD' : leftFibrations D'.hom) (hD'' : leftFibrations D''.hom)

/-- The transformations of maps of left fibrations compose. -/
theorem componentsMap_comp (φ : D ⟶ D') (ψ : D' ⟶ D'') :
    componentsMap hD hD'' (φ ≫ ψ) = componentsMap hD hD' φ ≫ componentsMap hD' hD'' ψ := by
  ext x c
  obtain ⟨a, rfl⟩ := π₀.mk_surjective c
  exact (componentsMap_app_mk hD hD'' _ x a).trans ((congrArg π₀.mk (congrArg
    (fun m : objectFibre D x ⟶ objectFibre D'' x => m.app (op ⦋0⦌) a)
    (pathFibreProduct.overFibreMap_comp_eq (s := objectVertex x) φ ψ))).trans
      ((congrArg _ (componentsMap_app_mk hD hD' φ x a)).trans
        (componentsMap_app_mk hD' hD'' ψ x _)).symm)

/-- A map bijective on components is an isomorphism of functors of components. -/
def componentsIso (φ : D ⟶ D')
    (h : ∀ x, Function.Bijective (SSet.mapπ₀ (overFibreMap φ (objectVertex x)))) :
    componentsFunctor hD ≅ componentsFunctor hD' :=
  have : ∀ x, IsIso ((componentsMap hD hD' φ).app x) := fun x =>
    (isIso_iff_bijective _).2 (h x)
  have := NatIso.isIso_of_isIso_app (componentsMap hD hD' φ)
  asIso (componentsMap hD hD' φ)

/-- The map of the isomorphism. -/
@[simp]
theorem componentsIso_hom (φ : D ⟶ D')
    (h : ∀ x, Function.Bijective (SSet.mapπ₀ (overFibreMap φ (objectVertex x)))) :
    (componentsIso hD hD' φ h).hom = componentsMap hD hD' φ := rfl

variable {E : Over (nerve C' : SSet.{max u v})} (hE : leftFibrations E.hom) (G : C ⥤ C')

/-- A pullback of a left fibration is one. -/
theorem leftFibrations_pullbackOver {A B : SSet.{u}} (w : A ⟶ B) {X : Over B}
    (hX : leftFibrations X.hom) : leftFibrations (pullbackOver w X).hom :=
  MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ hX

/-- The fibre of a pullback along a functor is that at the image. -/
theorem objectVertex_map (x : C) :
    (nerveMap G : (nerve C : SSet.{max u v}) ⟶ nerve C').app _ (objectVertex x) =
      objectVertex (G.obj x) :=
  ComposableArrows.ext₀ rfl

/-- The map from a fibre of a pullback along a functor to the fibre at the image. -/
def pullbackFibre (E : Over (nerve C' : SSet.{max u v})) (x : C) :
    objectFibre (pullbackOver (nerveMap G : (nerve C : SSet.{max u v}) ⟶ nerve C') E) x ⟶
      objectFibre E (G.obj x) :=
  fibreMapAlong (X := pullbackOver _ E) (Y := E) (pullback.fst E.hom (nerveMap G))
      (pullback.condition (f := E.hom)) (objectVertex x) ≫
    (pullback.congrHom rfl (congrArg SSet.const (objectVertex_map G x))).hom

/-- The underlying map of the map of fibres. -/
@[reassoc]
theorem pullbackFibre_fst (E : Over (nerve C' : SSet.{max u v})) (x : C) :
    pullbackFibre G E x ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ pullback.fst E.hom (nerveMap G) := by
  rw [pullbackFibre, Category.assoc, pullback.congrHom_hom, pullback.lift_fst, Category.comp_id,
    fibreMapAlong_fst]

instance isIso_pullbackFibre (x : C) : IsIso (pullbackFibre G E x) := by
  rw [pullbackFibre]
  infer_instance

include hE in
/-- A point of a pullback is transported compatibly with its image. -/
theorem exists_transports_pullbackFibre {x y : C} (f : x ⟶ y)
    (a : (objectFibre (pullbackOver
      (nerveMap G : (nerve C : SSet.{max u v}) ⟶ nerve C') E) x) _⦋0⦌) :
    ∃ b, Transports (arrowClass f) a b ∧
      Transports (arrowClass (G.map f)) ((pullbackFibre G E x).app _ a)
        ((pullbackFibre G E y).app _ b) := by
  have hfst := pullbackFibre_fst G E
  obtain ⟨t, ht, ε, hε⟩ := LeftClass.exists_edge_from (leftFibrations_pullbackOver _ hE)
    (hom_app_fst a) (nerve.edgeMk f)
  obtain ⟨b, rfl⟩ := exists_fibre_point t ht
  refine ⟨b, Transports.of_edge _ ε hε, Transports.of_edge (nerve.edgeMk (G.map f))
    ((ε.map (pullback.fst E.hom (nerveMap G))).ofEq
      (ConcreteCategory.congr_hom (NatTrans.congr_app (hfst x) (op ⦋0⦌)) a).symm
      (ConcreteCategory.congr_hom (NatTrans.congr_app (hfst y) (op ⦋0⦌)) b).symm) ?_⟩
  refine ((ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := E.hom) (g := nerveMap G)) (op ⦋1⦌)) ε.edge).trans
      (congrArg (fun z => (nerveMap G).app _ z) hε)).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **The components of a pullback along a functor.** -/
def componentsPullbackIso :
    componentsFunctor (leftFibrations_pullbackOver
      (nerveMap G : (nerve C : SSet.{max u v}) ⟶ nerve C') hE) ≅ G ⋙ componentsFunctor hE :=
  NatIso.ofComponents
    (fun x => (Equiv.ofBijective _
      (HigherCat.isWeakEquivalence_of_isIso (pullbackFibre G E x)).bijective_mapπ₀).toIso)
    (fun {x y} f => by
      refine ConcreteCategory.hom_ext _ _ fun c => ?_
      obtain ⟨a, rfl⟩ := π₀.mk_surjective c
      obtain ⟨b, hb, hb'⟩ := exists_transports_pullbackFibre hE G f a
      exact (congrArg (SSet.mapπ₀ _) (componentsFunctor_map_mk
        (leftFibrations_pullbackOver _ hE) f hb)).trans
        (componentsFunctor_map_mk hE (G.map f) hb').symm)

/-- The components of a pullback are those at the image, by the projection. -/
theorem componentsPullbackIso_hom_app_mk (x : C) (a : (objectFibre (pullbackOver
    (nerveMap G : (nerve C : SSet.{max u v}) ⟶ nerve C') E) x) _⦋0⦌) :
    (componentsPullbackIso hE G).hom.app x (π₀.mk a) =
      π₀.mk ((pullbackFibre G E x).app _ a) :=
  SSet.mapπ₀_mk _ a

end LanglandsSpectral

end
