import Canon.Lemmas.InfinityCat.LocalizationProducts
import Canon.Lemmas.FurtherNotions.GluedExcision.ChainLift
import Canon.Models.FurtherTheory.CoherentPowers.LastVertex

/-!
# Functors whose chains have contractible lifts are localizations

Let `p` be a faithful functor from a category `A` to a category `B` such that the lifts of every
chain in `B` form a preorder with weakly contractible nerve.  Then the nerve of `B` is the
localization of the nerve of `A` at the morphisms that `p` sends to identities: both are
localizations of the categories of their chains, by the first vertex map.

## Main results

* `FurtherNotions.GluedExcision.isLocalizationAt_nerveMap_of_chainLift`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat CobordismGeneral.Localisation CobordismGeneral.FirstVertex FurtherTheory

namespace FurtherNotions.GluedExcision

variable {A B : Type u} [SmallCategory A] [SmallCategory B] {p : A ⥤ B}

variable (p) in
/-- The morphisms that `p` sends to identities. -/
def vertical : MorphismProperty A :=
  fun a b f => ∃ e : p.obj a = p.obj b, p.map f = eqToHom e

/-- In a preorder a morphism is vertical as soon as there is a vertical one. -/
theorem vertical_iff_isVertical [Quiver.IsThin A] {a b : A} (f : a ⟶ b) :
    vertical p f ↔ IsVertical p a b :=
  ⟨fun h => ⟨f, h⟩, fun ⟨g, h⟩ => Subsingleton.elim g f ▸ h⟩

/-- Functors with the same objects and the same image under a faithful functor are equal. -/
theorem eq_of_comp_eq [p.Faithful] {J : Type*} [Category J] {F G : J ⥤ A}
    (h : ∀ i, F.obj i = G.obj i) (h' : F ⋙ p = G ⋙ p) : F = G := by
  refine CategoryTheory.Functor.ext h fun i j f => p.map_injective ?_
  rw [p.map_comp, p.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h' f

namespace LiftedChain

/-- The first arrow of a chain to an object, with a vertical morphism after it. -/
noncomputable def firstMap {x y : LiftedChain p} (φ : x ⟶ y) : x.chain.obj 0 ⟶ y.chain.obj 0 :=
  x.chain.map (homOfLE (Fin.zero_le _)) ≫ (φ.isVertical 0).choose

/-- The image of the first arrow does not see the vertical morphism. -/
theorem map_firstMap_heq {x y : LiftedChain p} (φ : x ⟶ y) {i : Fin (x.len.len + 1)}
    (hi : φ.operator.toOrderHom 0 = i) :
    p.map (firstMap φ) ≍ p.map (x.chain.map (homOfLE (Fin.zero_le i))) := by
  subst hi
  obtain ⟨e, he⟩ := (φ.isVertical 0).choose_spec
  rw [firstMap, p.map_comp, he]
  exact comp_eqToHom_heq _ _

/-- An operator keeps the images of the arrows of a chain. -/
theorem map_chain_heq {x y : LiftedChain p} (φ : x ⟶ y) {i j : Fin (y.len.len + 1)} (h : i ≤ j)
    {i' j' : Fin (x.len.len + 1)} (h' : i' ≤ j') (hi : φ.operator.toOrderHom i = i')
    (hj : φ.operator.toOrderHom j = j') :
    p.map (y.chain.map (homOfLE h)) ≍ p.map (x.chain.map (homOfLE h')) := by
  subst hi hj
  exact (Functor.hcongr_hom φ.image_eq (homOfLE h : (i : Fin (y.len.len + 1)) ⟶ j)).symm

variable [p.Faithful]

variable (p) in
/-- The first object of a chain. -/
noncomputable def first : LiftedChain p ⥤ A where
  obj x := x.chain.obj 0
  map := firstMap
  map_id x := p.map_injective (eq_of_heq ((map_firstMap_heq (𝟙 x) rfl).trans
    (heq_of_eq (congrArg p.map (x.chain.map_id 0)))))
  map_comp {x y z} f g := p.map_injective (eq_of_heq (by
    have e (i) : p.obj (x.chain.obj (f.operator.toOrderHom i)) = p.obj (y.chain.obj i) :=
      Functor.congr_obj f.image_eq i
    rw [p.map_comp]
    refine (map_firstMap_heq (f ≫ g) rfl).trans (HEq.symm ?_)
    refine (heq_comp rfl (e 0).symm ?_ (map_firstMap_heq f rfl) ?_).trans
      (heq_of_eq ((p.map_comp _ _).symm.trans (congrArg p.map (x.chain.map_comp _
        (homOfLE (f.operator.toOrderHom.monotone (Fin.zero_le _)))).symm)))
    · exact ((Functor.congr_obj f.image_eq _).trans (g.isVertical 0).choose_spec.choose).symm
    · exact (map_firstMap_heq g rfl).trans (map_chain_heq f _ _ rfl rfl)))

variable (p) in
/-- The morphisms that keep the first vertex. -/
def fixesFirst : MorphismProperty (LiftedChain p) :=
  fun _ _ φ => φ.operator.toOrderHom 0 = 0

variable (p) in
/-- The first object of the image of a chain. -/
noncomputable def firstImage : nerve (LiftedChain p) ⟶ nerve B :=
  nerveMap (base p) ≫ (nerveLiftIso (nerve B).Elements).hom ≫ firstVertex (nerve B)

theorem nerveMap_first_comp : nerveMap (first p) ≫ nerveMap p = firstImage p := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun c => ?_
  let c' : ComposableArrows (LiftedChain p) l.unop.len := c
  let φ (i : Fin (l.unop.len + 1)) : c'.obj 0 ⟶ c'.obj i := c'.map (homOfLE (Fin.zero_le i))
  refine CategoryTheory.Functor.hext (fun i => (φ i).isVertical 0 |>.choose_spec.choose.symm)
    fun i j f => ?_
  refine (map_firstMap_heq (c'.map f) rfl).trans (map_chain_heq (φ i) _ _ rfl ?_)
  exact congrArg (fun ψ : c'.obj 0 ⟶ c'.obj j => ψ.operator.toOrderHom 0)
    (c'.map_comp (homOfLE (Fin.zero_le i)) f).symm

variable (p) in
/-- The chains of `A`, as lifted chains. -/
def ofElements : ULiftHom.{u} (nerve A).Elements ⥤ LiftedChain p where
  obj x := ⟨(ULiftHom.objDown x).1.unop, (ULiftHom.objDown x).2⟩
  map {x y} f := ⟨f.down.1.unop, congrArg
    (fun z : ComposableArrows A (ULiftHom.objDown y).1.unop.len => z ⋙ p) f.down.2,
    fun i => (congrArg (IsVertical p _) (congrArg
      (fun z : ComposableArrows A (ULiftHom.objDown y).1.unop.len => z.obj i) f.down.2)).mp
        (isVertical_refl p _)⟩

variable (p) in
theorem ofElements_comp_first :
    (nerveLiftIso (nerve A).Elements).inv ≫ nerveMap (ofElements p) ≫ nerveMap (first p) =
      firstVertex (nerve A) := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun c => ?_
  let c' : ComposableArrows (nerve A).Elements l.unop.len := c
  refine eq_of_comp_eq (p := p) (fun i => ?_) ?_
  · exact congrArg (fun x : ComposableArrows A (c'.obj i).1.unop.len => x.obj 0)
      (c'.map (homOfLE (Fin.zero_le i))).2.symm
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (nerveMap_first_comp (p := p)) l)
      (c' ⋙ ULiftHom.up ⋙ ofElements p : ComposableArrows (LiftedChain p) l.unop.len)

omit [p.Faithful] in
theorem nerveMap_base_app_of_isHomLift {x y : LiftedChain p}
    {i j : ULiftHom.{u} (nerve B).Elements} (f : i ⟶ j) (φ : x ⟶ y) (h : (base p).IsHomLift f φ) :
    (nerveMap (base p)).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) = ComposableArrows.mk₁ f := by
  obtain ⟨⟩ := h
  exact nerveMap_app_mk₁ _ _

omit [p.Faithful] in
/-- The first vertex map of the chains of `B`, on the lifted chains. -/
theorem isLocalizationAt_firstImage (hp : ∀ {n : ℕ} (τ : ComposableArrows B n),
      Nonempty (ChainLift p τ) ∧ IsContractible (nerve (ChainLift p τ))) :
    IsLocalizationAt (nerveEdges (fixesFirst p)) (firstImage p) := by
  refine isLocalizationAt_comp (isLocalizationAt_base p hp) (isLocalizationAt_iso_comp
    (S := fun e => FixesFirst (nerve B) ((nerveLiftIso (nerve B).Elements).hom.app _ e))
      (nerveLiftIso (nerve B).Elements) (fun _ => Iff.rfl) (isLocalizationAt_firstVertex (nerve B)))
    (fun e he => ?_) (fun e he => ?_) fun E _ G hG e he => ?_
  · exact (isLocalizationAt_firstVertex (nerve B)).1 _ he
  · obtain ⟨⟨n, c⟩, ⟨m, c'⟩, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
    replace he : (base p).IsHomLift (𝟙 ((base p).obj ⟨n, c⟩)) φ := he
    obtain rfl : m = n := op_injective
      (Sigma.mk.inj (@IsHomLift.codomain_eq _ _ _ _ (base p) _ _ _ _ _ φ he)).1
    exact congrArg (fun f => f.toOrderHom 0) (operator_eq_id φ he)
  · obtain ⟨⟨⟨m⟩, τ⟩, i, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    obtain ⟨⟨c, (rfl : c ⋙ p = τ)⟩⟩ := (hp (show ComposableArrows B m.len from τ)).1
    obtain ⟨y, φ, hφ⟩ := exists_isStronglyCocartesian ⟨m, c⟩ f
    have key := nerveMap_base_app_of_isHomLift f φ hφ.toIsHomLift
    rw [← key] at he ⊢
    exact hG _ he

end LiftedChain

open LiftedChain

/-- **A faithful functor whose chains have contractible lifts is a localization.** -/
theorem isLocalizationAt_nerveMap_of_chainLift [p.Faithful]
    (hp : ∀ {n : ℕ} (τ : ComposableArrows B n),
      Nonempty (ChainLift p τ) ∧ IsContractible (nerve (ChainLift p τ))) :
    IsLocalizationAt (nerveEdges (vertical p)) (nerveMap p) := by
  refine isLocalizationAt_of_extension (fun e he => ?_) (fun E hE f hf => ?_) fun E hE f g h => ?_
  · obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    obtain ⟨e, he⟩ : vertical p f := he
    have : IsIso (p.map f) := by
      rw [he]
      infer_instance
    rw [nerveMap_app_mk₁]
    exact isInvertibleEdge_nerve_mk₁ _
  · obtain ⟨g, hg⟩ := exists_extension (isLocalizationAt_firstImage hp) hE
      (nerveMap (first p) ≫ f) fun e he => by
        obtain ⟨x, y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
        replace he : φ.operator.toOrderHom 0 = 0 := he
        exact hf ((nerveMap (first p)).app _ (ComposableArrows.mk₁ φ))
          ⟨(congrArg (fun i => p.obj (x.chain.obj i)) he).symm.trans
            (φ.isVertical 0).choose_spec.choose, eq_of_heq ((map_firstMap_heq φ he).trans
              ((heq_of_eq ((congrArg p.map (x.chain.map_id 0)).trans (p.map_id _))).trans
                (eqToHom_heq_id_dom _ _ _).symm))⟩
    refine ⟨g, natEquiv_of_comp (isLocalizationAt_firstVertex (nerve A)) hE ?_⟩
    have h := natEquiv_comp_left ((nerveLiftIso (nerve A).Elements).inv ≫
      nerveMap (ofElements p)) hg
    rw [← nerveMap_first_comp] at h
    simpa only [← ofElements_comp_first p, Category.assoc] using h
  · refine natEquiv_of_comp (isLocalizationAt_firstImage hp) hE ?_
    rw [← nerveMap_first_comp, Category.assoc, Category.assoc]
    exact natEquiv_comp_left _ h

end FurtherNotions.GluedExcision
