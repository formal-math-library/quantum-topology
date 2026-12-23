import Canon.Lemmas.HigherCat.HomotopyColimitInvariance
import Canon.Lemmas.SimplicialPresheaf.Cotensor

/-!
# Mapping spaces out of a homotopy colimit

The homotopy colimit of diagrams on `J` is a left adjoint: its right adjoint sends a simplicial
set `W` to the diagram `j ↦ Hom(N(j/J), W)` of maps out of the nerves of the categories under
the objects. The adjunction is simplicial: the mapping space from a diagram `A` into this diagram
is the function complex of maps from the homotopy colimit of `A` to `W`.

## Main results

* `HigherCat.homotopyColimit.adjointHomEquiv`: the adjunction.
* `HigherCat.homotopyColimit.mappingSpaceEquiv`: the comparison of the mapping spaces, natural in
  both variables (`mappingSpaceEquiv_comp`, `mappingSpaceEquiv_precomp`).
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite

noncomputable section

namespace HigherCat.homotopyColimit

variable {J : Type u} [SmallCategory J]

variable (J) in
/-- The nerves of the categories under the objects of `J`. -/
abbrev underNerve : Jᵒᵖ ⥤ SSet.{u} :=
  Under.mapFunctor J ⋙ nerveFunctor

/-- The diagram `j ↦ Hom(N(j/J), W)`. -/
def coextension (W : SSet.{u}) : J ⥤ SSet.{u} where
  obj j := ((underNerve J).obj (op j)).functorHom W
  map g := eHomWhiskerRight SSet.{u} ((underNerve J).map g.op) W
  map_id j := by
    rw [op_id, CategoryTheory.Functor.map_id]
    exact eHomWhiskerRight_id SSet.{u} _ W
  map_comp g h := by
    rw [op_comp, CategoryTheory.Functor.map_comp]
    exact eHomWhiskerRight_comp SSet.{u} _ _ W

variable {A A' : J ⥤ SSet.{u}} {V W W' : SSet.{u}}

/-- The elements under `a`, along a chain of `J` under the object of `a`. -/
def underChain {j : J} {k : SimplexCategoryᵒᵖ} (a : (A.obj j).obj k)
    (ν : ((underNerve J).obj (op j)).obj k) : ((homotopyColimit J).obj A).obj k :=
  (ν : Fin (k.unop.len + 1) ⥤ Under j) ⋙
    ({ obj := fun u => ⟨u.right, (A.flip.obj k).map u.hom a⟩
       map := fun {u u'} g => ⟨g.right, by
        rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, Under.w]⟩
       map_id := fun u => Subtype.ext rfl
       map_comp := fun g h => Subtype.ext rfl } : Under j ⥤ (A.flip.obj k).Elements)

/-- The chain under the first object of a chain of elements. -/
def chainUnder {k : SimplexCategoryᵒᵖ} (σ : Fin (k.unop.len + 1) ⥤ (A.flip.obj k).Elements) :
    ((underNerve J).obj (op (σ.obj 0).1)).obj k :=
  ({ obj := fun i => Under.mk (σ.map (homOfLE (Fin.zero_le i))).1
     map := fun {i i'} g => Under.homMk (σ.map g).1 (by
      change (σ.map (homOfLE (Fin.zero_le i))).1 ≫ (σ.map g).1 = _
      exact congrArg Subtype.val (σ.map_comp (homOfLE (Fin.zero_le i)) g).symm)
     map_id := fun i => Under.UnderMorphism.ext (congrArg Subtype.val (σ.map_id i))
     map_comp := fun g h => Under.UnderMorphism.ext (congrArg Subtype.val (σ.map_comp g h)) } :
    Fin (k.unop.len + 1) ⥤ Under (σ.obj 0).1)

/-- The chain of elements over the chain under the first object is the chain itself. -/
theorem underChain_chainUnder {k : SimplexCategoryᵒᵖ}
    (σ : Fin (k.unop.len + 1) ⥤ (A.flip.obj k).Elements) :
    underChain (σ.obj 0).2 (chainUnder σ) = σ := by
  refine elements_chain_ext (P := A.flip.obj k) _ σ rfl (Sigma.ext rfl (heq_of_eq ?_))
  exact (σ.map (homOfLE (Fin.zero_le 0))).2

/-- The simplicial operators act on `underChain` through both of its arguments. -/
theorem map_underChain {j : J} {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (a : (A.obj j).obj k)
    (ν : ((underNerve J).obj (op j)).obj k) :
    ((homotopyColimit J).obj A).map θ (underChain a ν) =
      underChain ((A.obj j).map θ a) (((underNerve J).obj (op j)).map θ ν) := by
  refine elements_chain_ext (P := A.flip.obj l) _ _ rfl (Sigma.ext rfl (heq_of_eq ?_))
  exact (NatTrans.naturality_apply (A.map _) θ a).symm

/-- A morphism of `J` moves between the two arguments of `underChain`. -/
theorem underChain_map {j j' : J} (g : j ⟶ j') {k : SimplexCategoryᵒᵖ} (a : (A.obj j).obj k)
    (ν : ((underNerve J).obj (op j')).obj k) :
    underChain ((A.map g).app k a) ν = underChain a (((underNerve J).map g.op).app k ν) := by
  refine elements_chain_ext (P := A.flip.obj k) _ _ rfl (Sigma.ext rfl (heq_of_eq ?_))
  exact (ConcreteCategory.congr_hom ((A.flip.obj k).map_comp g _) a).symm

/-- A map of diagrams acts on the first argument of `underChain`. -/
theorem map_app_underChain (φ : A ⟶ A') {j : J} {k : SimplexCategoryᵒᵖ} (a : (A.obj j).obj k)
    (ν : ((underNerve J).obj (op j)).obj k) :
    ((homotopyColimit J).map φ).app k (underChain a ν) = underChain ((φ.app j).app k a) ν := by
  refine elements_chain_ext (P := A'.flip.obj k) _ _ rfl (Sigma.ext rfl (heq_of_eq ?_))
  exact congrArg (fun ψ : A.obj j ⟶ A'.obj _ => ψ.app k a)
    (φ.naturality ((ν : Fin (k.unop.len + 1) ⥤ Under j).obj 0).hom)

/-- The value of a map of diagrams into the coextension of `W` on a chain of elements. -/
def transposeApp (β : A ⟶ coextension W) (k : SimplexCategoryᵒᵖ)
    (σ : Fin (k.unop.len + 1) ⥤ (A.flip.obj k).Elements) : W.obj k :=
  (((β.app (σ.obj 0).1).app k (σ.obj 0).2).app k (𝟙 k)) (chainUnder σ)

/-- The transposed value on a chain of elements that is given by an element and a chain under
it. -/
theorem transposeApp_underChain (β : A ⟶ coextension W) {j : J} {k : SimplexCategoryᵒᵖ}
    (a : (A.obj j).obj k) (ν : ((underNerve J).obj (op j)).obj k) :
    transposeApp β k (underChain a ν) = ((β.app j).app k a).app k (𝟙 k) ν := by
  let ν' : Fin (k.unop.len + 1) ⥤ Under j := ν
  have hβ := congrArg (fun ψ : A.obj j ⟶ (coextension W).obj (ν'.obj 0).right =>
    ((ψ.app k a).app k (𝟙 k)) (chainUnder (underChain a ν)))
      (β.naturality (ν'.obj 0).hom)
  refine hβ.trans ?_
  change ((β.app j).app k a).app k (𝟙 k)
    (((underNerve J).map (ν'.obj 0).hom.op).app k (chainUnder (underChain a ν))) = _
  refine congrArg (((β.app j).app k a).app k (𝟙 k)) ?_
  have key : ∀ {i i' : Fin (k.unop.len + 1)} (g : i ⟶ i'),
      (ν'.obj i).hom ≫ (ν'.map g).right = (ν'.obj i').hom := fun g => Under.w _
  refine CategoryTheory.Functor.ext (fun i => ?_) fun i i' g => ?_
  · change Under.mk ((ν'.obj 0).hom ≫ (ν'.map (homOfLE (Fin.zero_le i))).right) = ν'.obj i
    rw [key]
    rfl
  · refine Under.UnderMorphism.ext ?_
    have e : ∀ {x y x' y' : Under j} (p : x = x') (q : y' = y) (h : x' ⟶ y'),
        (eqToHom p ≫ h ≫ eqToHom q).right =
          eqToHom (congrArg Comma.right p) ≫ h.right ≫ eqToHom (congrArg Comma.right q) := by
      intro x y x' y' p q h
      subst p q
      simp
    refine Eq.trans ?_ (e _ _ _).symm
    exact (Category.id_comp _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)

/-- The transposed values are natural in the simplicial degree. -/
theorem map_transposeApp (β : A ⟶ coextension W) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (σ : ((homotopyColimit J).obj A).obj k) :
    transposeApp β l (((homotopyColimit J).obj A).map θ σ) = W.map θ (transposeApp β k σ) := by
  let σ' : Fin (k.unop.len + 1) ⥤ (A.flip.obj k).Elements := σ
  let a := (σ'.obj 0).2
  let ν : ((underNerve J).obj (op (σ'.obj 0).1)).obj k := chainUnder σ'
  have e : σ = underChain a ν := (underChain_chainUnder σ').symm
  rw [e, map_underChain, transposeApp_underChain, transposeApp_underChain]
  have h₁ := NatTrans.naturality_apply (β.app (σ'.obj 0).1) θ a
  rw [h₁]
  change ((β.app _).app k a).app l (θ ≫ 𝟙 l) _ = _
  rw [Category.comp_id]
  have h₂ := ConcreteCategory.congr_hom (((β.app (σ'.obj 0).1).app k a).naturality θ (𝟙 k)) ν
  change ((β.app _).app k a).app l (𝟙 k ≫ θ) (((underNerve J).obj _).map θ ν) =
    W.map θ (((β.app _).app k a).app k (𝟙 k) ν) at h₂
  rwa [Category.id_comp] at h₂

/-- The homotopy colimit is left adjoint to the coextension. -/
def adjointHomEquiv (A : J ⥤ SSet.{u}) (W : SSet.{u}) :
    ((homotopyColimit J).obj A ⟶ W) ≃ (A ⟶ coextension W) where
  toFun α :=
    { app := fun j => (Functor.functorHomEquiv ((underNerve J).obj (op j)) W (A.obj j)).symm
        { app := fun k a => ↾fun ν => α.app k (underChain a ν)
          naturality := fun {k l} θ a => by
            ext ν
            exact (congrArg (α.app l) (map_underChain θ a ν)).symm.trans
              (NatTrans.naturality_apply α θ _) }
      naturality := fun j j' g => by
        ext k a
        refine Functor.HomObj.ext (funext fun l => funext fun u => ?_)
        ext ν
        change α.app l (underChain ((A.obj j').map u ((A.map g).app k a)) ν) =
          α.app l (underChain ((A.obj j).map u a) (((underNerve J).map g.op).app l ν))
        rw [← NatTrans.naturality_apply (A.map g) u a, underChain_map] }
  invFun β :=
    { app := fun k => ↾transposeApp β k
      naturality := fun k l θ => by
        ext σ
        exact map_transposeApp β θ σ }
  left_inv α := by
    ext k σ
    change α.app k (underChain ((A.obj _).map (𝟙 k) _) _) = α.app k σ
    rw [Functor.map_id_apply]
    exact congrArg (α.app k) (underChain_chainUnder _)
  right_inv β := by
    ext j k a
    refine Functor.HomObj.ext (funext fun l => funext fun u => ?_)
    ext ν
    change transposeApp β l (underChain ((A.obj j).map u a) ν) = ((β.app j).app k a).app l u ν
    rw [transposeApp_underChain, NatTrans.naturality_apply (β.app j) u a]
    change ((β.app j).app k a).app l (u ≫ 𝟙 l) ν = _
    rw [Category.comp_id]

/-- The adjunction is natural in the diagram. -/
theorem adjointHomEquiv_precomp (φ : A ⟶ A') (α : (homotopyColimit J).obj A' ⟶ W) :
    adjointHomEquiv A W ((homotopyColimit J).map φ ≫ α) = φ ≫ adjointHomEquiv A' W α := by
  ext j k a
  refine Functor.HomObj.ext (funext fun l => funext fun u => ?_)
  ext ν
  change α.app l (((homotopyColimit J).map φ).app l (underChain ((A.obj j).map u a) ν)) =
    α.app l (underChain ((A'.obj j).map u ((φ.app j).app k a)) ν)
  rw [map_app_underChain, NatTrans.naturality_apply (φ.app j) u a]

/-- The coextension of a map of simplicial sets. -/
def coextensionMap (h : W ⟶ W') : coextension (J := J) W ⟶ coextension W' where
  app _ := eHomWhiskerLeft SSet.{u} _ h
  naturality _ _ _ := (eHom_whisker_exchange SSet.{u} _ h).symm

/-- The adjunction is natural in the simplicial set. -/
theorem adjointHomEquiv_comp (α : (homotopyColimit J).obj A ⟶ W) (h : W ⟶ W') :
    adjointHomEquiv A W' (α ≫ h) = adjointHomEquiv A W α ≫ coextensionMap h := by
  ext j k a
  exact Functor.HomObj.ext (funext fun l => funext fun u => rfl)

/-- The exchange of the two exponents of an iterated function complex. -/
def swapExponents (X N W : SSet.{u}) :
    X.functorHom (N.functorHom W) ⟶ N.functorHom (X.functorHom W) where
  app c := ↾fun Φ =>
    { app := fun d u => ↾fun ν =>
        { app := fun e v => ↾fun x =>
            ((Φ.app e (u ≫ v) x).app e (𝟙 e)) (N.map v ν)
          naturality := fun {e e'} w v => by
            ext x
            have h₁ := ConcreteCategory.congr_hom (Φ.naturality w (u ≫ v)) x
            have h₂ := ConcreteCategory.congr_hom
              ((Φ.app e (u ≫ v) x).naturality w (𝟙 e)) (N.map v ν)
            change Φ.app e' ((u ≫ v) ≫ w) (X.map w x) =
              (N.functorHom W).map w (Φ.app e (u ≫ v) x) at h₁
            change (Φ.app e' (u ≫ v ≫ w) (X.map w x)).app e' (𝟙 e') (N.map (v ≫ w) ν) =
              W.map w (((Φ.app e (u ≫ v) x).app e (𝟙 e)) (N.map v ν))
            rw [← Category.assoc, h₁]
            change (Φ.app e (u ≫ v) x).app e' (w ≫ 𝟙 e') _ = _
            rw [Category.comp_id, Functor.map_comp_apply]
            change (Φ.app e (u ≫ v) x).app e' (𝟙 e ≫ w) (N.map w (N.map v ν)) = _ at h₂
            rwa [Category.id_comp] at h₂ }
      naturality := fun {d d'} v u => by
        ext ν e w x
        change (Φ.app e ((u ≫ v) ≫ w) x).app e (𝟙 e) (N.map w (N.map v ν)) =
          (Φ.app e (u ≫ v ≫ w) x).app e (𝟙 e) (N.map (v ≫ w) ν)
        rw [Category.assoc, Functor.map_comp_apply] }
  naturality c c' θ := by
    ext Φ d u ν e v x
    change (Φ.app e (θ ≫ u ≫ v) x).app e (𝟙 e) (N.map v ν) =
      (Φ.app e ((θ ≫ u) ≫ v) x).app e (𝟙 e) (N.map v ν)
    rw [Category.assoc]

/-- Exchanging the exponents twice gives back the simplices. -/
theorem swapExponents_swapExponents (X N W : SSet.{u}) :
    swapExponents X N W ≫ swapExponents N X W = 𝟙 _ := by
  ext c Φ d u x e v ν
  change (Φ.app e ((u ≫ v) ≫ 𝟙 e) (X.map v x)).app e (𝟙 e)
      (N.map (𝟙 e) ν) = (Φ.app d u x).app e v ν
  rw [Category.comp_id, Functor.map_id_apply]
  have h := ConcreteCategory.congr_hom (Φ.naturality v u) x
  change Φ.app e (u ≫ v) (X.map v x) = (N.functorHom W).map v (Φ.app d u x) at h
  rw [h]
  change (Φ.app d u x).app e (v ≫ 𝟙 e) ν = _
  rw [Category.comp_id]

/-- The cotensor of the coextension is the coextension of the function complex. -/
def cotensorCoextensionIso (X W : SSet.{u}) :
    SSet.MappingSpace.cotensor X (coextension (J := J) W) ≅
      coextension (X.functorHom W) :=
  NatIso.ofComponents
    (fun j => ⟨swapExponents X _ W, swapExponents _ X W, swapExponents_swapExponents _ _ _,
      swapExponents_swapExponents _ _ _⟩)
    fun {j j'} g => by
      ext c Φ
      refine Functor.HomObj.ext (funext fun d => funext fun u => ?_)
      ext ν e v x
      change (Φ.app e (u ≫ v) x).app e (𝟙 e)
          (((underNerve J).map g.op).app e (((underNerve J).obj (op j')).map v ν)) =
        (Φ.app e (u ≫ v) x).app e (𝟙 e)
          (((underNerve J).obj (op j)).map v (((underNerve J).map g.op).app d ν))
      rw [NatTrans.naturality_apply]

/-- **Maps into the mapping space from a diagram to a coextension are the maps into the function
complex out of the homotopy colimit.** -/
def mappingSpaceEquiv (X : SSet.{u}) (A : J ⥤ SSet.{u}) (W : SSet.{u}) :
    (X ⟶ SimplicialPresheaf.mappingSpace A (coextension W)) ≃
      (X ⟶ ((homotopyColimit J).obj A).functorHom W) :=
  (SSet.MappingSpace.curryEquiv X A _).trans
    (((Iso.refl A).homCongr (cotensorCoextensionIso X W)).trans
      ((adjointHomEquiv A (X.functorHom W)).symm.trans
        (SSet.MappingSpace.flipEquiv _ W X).symm))

/-- The comparison of mapping spaces is natural in the diagram. -/
theorem mappingSpaceEquiv_precomp {X : SSet.{u}} (s : A ⟶ A')
    (m : X ⟶ SimplicialPresheaf.mappingSpace A' (coextension W)) :
    mappingSpaceEquiv X A W (m ≫ SimplicialPresheaf.mappingSpacePrecomp s _) =
      mappingSpaceEquiv X A' W m ≫ eHomWhiskerRight SSet.{u} ((homotopyColimit J).map s) W := by
  apply (SSet.MappingSpace.flipEquiv _ W X).injective
  rw [SSet.MappingSpace.flipEquiv_comp_eHomWhiskerRight]
  simp only [mappingSpaceEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
    SSet.MappingSpace.curryEquiv_precomp]
  apply (adjointHomEquiv A _).injective
  rw [adjointHomEquiv_precomp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [Iso.homCongr_apply, Iso.refl_inv, Category.id_comp, Category.assoc]

/-- The cotensor comparison is natural in the exponent. -/
theorem cotensorMap_cotensorCoextensionIso {X X' : SSet.{u}} (h : X' ⟶ X) (W : SSet.{u}) :
    SSet.MappingSpace.cotensorMap h (coextension (J := J) W) ≫
        (cotensorCoextensionIso X' W).hom =
      (cotensorCoextensionIso X W).hom ≫ coextensionMap (eHomWhiskerRight SSet.{u} h W) := by
  ext j c Φ
  exact Functor.HomObj.ext (funext fun d => funext fun u => rfl)

/-- The comparison of mapping spaces is natural in the test simplicial set. -/
theorem mappingSpaceEquiv_comp {X X' : SSet.{u}} (h : X' ⟶ X)
    (m : X ⟶ SimplicialPresheaf.mappingSpace A (coextension W)) :
    mappingSpaceEquiv X' A W (h ≫ m) = h ≫ mappingSpaceEquiv X A W m := by
  apply (SSet.MappingSpace.flipEquiv _ W X').injective
  have e : SSet.MappingSpace.flipEquiv ((homotopyColimit J).obj A) W X'
      (h ≫ mappingSpaceEquiv X A W m) =
      SSet.MappingSpace.flipEquiv _ W X (mappingSpaceEquiv X A W m) ≫
        eHomWhiskerRight SSet.{u} h W := by
    ext c k d v x
    rfl
  rw [e]
  simp only [mappingSpaceEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
    SSet.MappingSpace.curryEquiv_comp]
  apply (adjointHomEquiv A _).injective
  rw [adjointHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [Iso.homCongr_apply, Iso.refl_inv, Category.id_comp, Category.assoc]
  exact congrArg (_ ≫ ·) (cotensorMap_cotensorCoextensionIso h W)

/-- The mapping space from a diagram into a coextension is the function complex out of the
homotopy colimit. -/
def mappingSpaceIso (A : J ⥤ SSet.{u}) (W : SSet.{u}) :
    SimplicialPresheaf.mappingSpace A (coextension W) ≅
      ((homotopyColimit J).obj A).functorHom W where
  hom := mappingSpaceEquiv _ A W (𝟙 _)
  inv := (mappingSpaceEquiv _ A W).symm (𝟙 _)
  hom_inv_id := (mappingSpaceEquiv _ A W).injective (by
    rw [mappingSpaceEquiv_comp, Equiv.apply_symm_apply, Category.comp_id])
  inv_hom_id := by
    rw [← mappingSpaceEquiv_comp, Category.comp_id, Equiv.apply_symm_apply]

/-- The comparison of mapping spaces turns restriction along a map of diagrams into restriction
along the map of homotopy colimits. -/
theorem mappingSpacePrecomp_mappingSpaceIso (s : A ⟶ A') (W : SSet.{u}) :
    SimplicialPresheaf.mappingSpacePrecomp s (coextension W) ≫ (mappingSpaceIso A W).hom =
      (mappingSpaceIso A' W).hom ≫
        eHomWhiskerRight SSet.{u} ((homotopyColimit J).map s) W := by
  change _ ≫ mappingSpaceEquiv _ A W (𝟙 _) = _
  rw [← mappingSpaceEquiv_comp, Category.comp_id, ← Category.id_comp
    (SimplicialPresheaf.mappingSpacePrecomp s (coextension W)), mappingSpaceEquiv_precomp]
  rfl

end HigherCat.homotopyColimit
