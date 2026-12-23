import Canon.Lemmas.InfinityCat.LocalOver
import Canon.Lemmas.InfinityCat.StructuredArrowDescent
import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Basic

/-!
# Descent along the objects that receive a cover

Let `U` be a category with binary coproducts, `c` a cosimplicial object of `U` and `P` a full
subcategory that contains the terms of `c` and every object receiving a map from one of its
objects.  If, for every object `y`, a left fibration under the nerve of `U` is local along the
cosimplicial index in the augmented one at `n ↦ y ⨿ c n`, then it is local along the inclusion
of `P`: sections over `P` are right Kan extended to all of `U` along the translates of `c`.

For `c` the Čech conerve of an object `s`, and `P` the objects receiving a map from `s`, this is
the passage from descent along the covers obtained from `s` to descent along the sieve of `s`.

## Main definitions and results

* `InfinityCat.translates c`: the augmented cosimplicial endofunctors `n ↦ (y ↦ y ⨿ c n)`.
* `InfinityCat.isLocalOver_prod_of_forall`: locality on products is locality on each slice.
* `InfinityCat.isLocalOver_nerveMap_ι_of_translates`: the descent theorem.
-/

universe w

open CategoryTheory Limits Simplicial SSet

noncomputable section

namespace InfinityCat

/-- The simplex category in the augmented one, lifted to the universe `w`. -/
abbrev smallAugmentation :
    AsSmall.{w} SimplexCategory ⥤ AsSmall.{w} AugmentedSimplexCategory :=
  AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up

variable {B : SSet.{w}} [Quasicategory B] {W : Over B}

/-- Locality along a full subcategory of the second factor of a product can be checked at each
object of the first. -/
theorem isLocalOver_prod_of_forall {V J : Type w} [SmallCategory V] [SmallCategory J]
    (Q : ObjectProperty J) (w : nerve (V × J) ⟶ B) (hW : leftFibrations W.hom)
    (h : ∀ y : V, IsLocalOver W (nerveMap Q.ι)
      (nerveMap (CategoryTheory.Prod.sectR y J) ≫ w)) :
    IsLocalOver W
      (nerveMap (ObjectProperty.inverseImage Q (CategoryTheory.Prod.snd V J)).ι) w := by
  let P := ObjectProperty.inverseImage Q (CategoryTheory.Prod.snd V J)
  refine isLocalAlong_nerveMap_ι_of_forall_structuredArrow (CategoryTheory.Prod.fst V J) P w hW
    fun x => ?_
  let π := CategoryTheory.Prod.fst V J
  let pr := StructuredArrow.proj x π
  let σ : J ⥤ StructuredArrow x π :=
    { obj a := StructuredArrow.mk (Y := (x, a)) (𝟙 x)
      map g := StructuredArrow.homMk (𝟙 x, g) (Category.id_comp _)
      map_id a := StructuredArrow.ext _ _ rfl
      map_comp g g' := StructuredArrow.ext _ _ (Prod.ext (Category.id_comp _).symm rfl) }
  let eσ (a : J) (s : StructuredArrow x π) : (σ.obj a ⟶ s) ≃ (a ⟶ s.right.2) :=
    { toFun f := f.right.2
      invFun g := StructuredArrow.homMk (s.hom, g) (Category.id_comp _)
      left_inv f := StructuredArrow.ext _ _ (Prod.ext
        ((StructuredArrow.w f).symm.trans (Category.id_comp _)) rfl)
      right_inv _ := rfl }
  let adj : σ ⊣ pr ⋙ CategoryTheory.Prod.snd V J :=
    Adjunction.mkOfHomEquiv
      { homEquiv := eσ
        homEquiv_naturality_left_symm := fun _ _ => StructuredArrow.ext _ _
          (Prod.ext (Category.id_comp _).symm rfl)
        homEquiv_naturality_right := fun _ _ => rfl }
  let σ' : Q.FullSubcategory ⥤ (P.inverseImage pr).FullSubcategory :=
    (P.inverseImage pr).lift (Q.ι ⋙ σ) fun a => a.2
  let adj' : σ' ⊣ Q.lift ((P.inverseImage pr).ι ⋙ pr ⋙ CategoryTheory.Prod.snd V J)
      (fun a => a.2) :=
    adj.restrictFullyFaithful (C' := _) (D' := _) Q.fullyFaithfulι
      (P.inverseImage pr).fullyFaithfulι (Iso.refl _) (Iso.refl _)
  have hσ : IsLocalOver W (nerveMap σ) (nerveMap pr ≫ w) :=
    isLocalOver_nerveMap_of_adjunction adj _ hW
  have hσ' : IsLocalOver W (nerveMap σ')
      (nerveMap (P.inverseImage pr).ι ≫ nerveMap pr ≫ w) :=
    isLocalOver_nerveMap_of_adjunction adj' _ hW
  have hQ : IsLocalOver W (nerveMap Q.ι) (nerveMap σ ≫ nerveMap pr ≫ w) := h x
  exact IsLocalOver.of_comp_left hσ' (hQ.comp hσ)

section Translates

variable {U : Type w} [SmallCategory U] [HasBinaryCoproducts U] (c : SimplexCategory ⥤ U)

/-- The translates `y ↦ y ⨿ c n`, as cosimplicial endofunctors. -/
def translatesDiagram : SimplexCategory ⥤ U ⥤ U where
  obj n :=
    { obj y := y ⨿ c.obj n
      map f := coprod.map f (𝟙 _)
      map_id _ := coprod.map_id_id
      map_comp f g := by simp }
  map g :=
    { app y := coprod.map (𝟙 y) (c.map g)
      naturality _ _ f := by simp [coprod.map_map] }
  map_id n := NatTrans.ext (funext fun y => by
    change coprod.map (𝟙 y) (c.map (𝟙 n)) = 𝟙 (y ⨿ c.obj n)
    rw [c.map_id, coprod.map_id_id])
  map_comp f g := NatTrans.ext (funext fun y => by
    change coprod.map (𝟙 y) (c.map (f ≫ g)) =
      coprod.map (𝟙 y) (c.map f) ≫ coprod.map (𝟙 y) (c.map g)
    rw [coprod.map_map, Category.comp_id, c.map_comp])

/-- The translates of `c`, augmented by the identity. -/
def translates : AugmentedSimplexCategory ⥤ U ⥤ U :=
  WithInitial.lift (Z := 𝟭 U) (translatesDiagram c)
    (fun n => { app y := coprod.inl
                naturality _ _ f := (coprod.inl_map f _).symm })
    fun n m g => by ext y; simp [translatesDiagram]

/-- The translates of `c`, as one functor on pairs. -/
abbrev translation : U × AsSmall.{w} AugmentedSimplexCategory ⥤ U :=
  CategoryTheory.Prod.swap _ _ ⋙ Functor.uncurry.obj (AsSmall.down ⋙ translates c)

/-- The inclusion at the initial index. -/
abbrev prodStar (V : Type w) [SmallCategory V] :
    V ⥤ V × AsSmall.{w} AugmentedSimplexCategory :=
  CategoryTheory.Prod.sectL V (AsSmall.up.obj WithInitial.star)

/-- The inclusion at the initial index is left adjoint to the projection. -/
def prodStarAdjunction (V : Type w) [SmallCategory V] :
    prodStar V ⊣ CategoryTheory.Prod.fst V (AsSmall.{w} AugmentedSimplexCategory) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun f := f.1
          invFun g := (g, ⟨WithInitial.starInitial.to _⟩)
          left_inv _ := Prod.ext rfl (ULift.ext _ _ (WithInitial.starInitial.hom_ext _ _))
          right_inv _ := rfl }
      homEquiv_naturality_left_symm := fun _ _ =>
        Prod.ext rfl (ULift.ext _ _ (WithInitial.starInitial.hom_ext _ _))
      homEquiv_naturality_right := fun _ _ => rfl }

variable (P : ObjectProperty U)

/-- **Descent along translates.** A left fibration that descends along the translates of `c` is
local along a full subcategory that contains the terms of `c` and what receives a map from
it. -/
theorem isLocalOver_nerveMap_ι_of_translates (w : nerve U ⟶ B) (hW : leftFibrations W.hom)
    (hP : ∀ ⦃y z : U⦄, (y ⟶ z) → P y → P z) (hc : ∀ n, P (c.obj n))
    (h : ∀ y : U, IsLocalOver W (nerveMap smallAugmentation)
      (nerveMap ((AsSmall.down ⋙ translates c).flip.obj y) ≫ w)) :
    IsLocalOver W (nerveMap P.ι) w := by
  let Δp := AsSmall.{w} AugmentedSimplexCategory
  let Q : ObjectProperty Δp := fun a => ULift.down a ≠ WithInitial.star
  -- descent at the augmentation, with any category of parameters
  have hprod : ∀ {V : Type w} [SmallCategory V] (J : V ⥤ U),
      IsLocalOver W (nerveMap ((𝟭 V).prod smallAugmentation))
        (nerveMap (J.prod (𝟭 Δp) ⋙ translation c) ≫ w) := fun {V} _ J => by
    have : (AsSmall.down : AsSmall.{w} SimplexCategory ⥤ _).IsEquivalence :=
      (AsSmall.equiv (C := SimplexCategory)).isEquivalence_inverse
    have : (AsSmall.up : AugmentedSimplexCategory ⥤ AsSmall.{w} _).IsEquivalence :=
      (AsSmall.equiv (C := AugmentedSimplexCategory)).isEquivalence_functor
    have := Functor.Faithful.comp (AsSmall.down.{_, _, w} (C := SimplexCategory))
      (AugmentedSimplexCategory.inclusion ⋙ AsSmall.up.{_, _, w})
    let e : AsSmall.{w} SimplexCategory ⥤ Q.FullSubcategory :=
      Q.lift smallAugmentation fun _ => nofun
    have : e.EssSurj := ⟨fun a => by
      obtain ⟨⟨_ | _⟩, ha⟩ := a
      · rename_i n
        exact ⟨AsSmall.up.obj n, ⟨Iso.refl _⟩⟩
      · exact absurd rfl ha⟩
    have : e.IsEquivalence := { }
    have hQ : ∀ y : V, IsLocalOver W (nerveMap Q.ι)
        (nerveMap (CategoryTheory.Prod.sectR y Δp) ≫
          nerveMap (J.prod (𝟭 Δp) ⋙ translation c) ≫ w) := fun y => by
      have hy : CategoryTheory.Prod.sectR y Δp ⋙ J.prod (𝟭 Δp) ⋙ translation c =
          (AsSmall.down ⋙ translates c).flip.obj (J.obj y) :=
        CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => by
          refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
          change ((translates c).map f.down).app (J.obj y) ≫
            ((translates c).obj (ULift.down b)).map (J.map (𝟙 y)) =
              ((translates c).map f.down).app (J.obj y)
          rw [J.map_id, CategoryTheory.Functor.map_id]
          exact Category.comp_id _
      refine IsLocalOver.of_comp_left (isLocalOver_nerveMap_of_isEquivalence e _ hW) ?_
      have := h (J.obj y)
      rw [← hy] at this
      exact this
    let P' := ObjectProperty.inverseImage Q (CategoryTheory.Prod.snd V Δp)
    let Φ : V × AsSmall.{w} SimplexCategory ⥤ P'.FullSubcategory :=
      P'.lift ((𝟭 V).prod smallAugmentation) fun _ => nofun
    have : ((𝟭 V).prod smallAugmentation).Faithful :=
      ⟨fun h => Prod.ext (congrArg Prod.fst h :)
        (smallAugmentation.map_injective (congrArg Prod.snd h :))⟩
    have : ((𝟭 V).prod smallAugmentation).Full :=
      ⟨fun f => ⟨(f.1, smallAugmentation.preimage f.2),
        Prod.ext rfl (smallAugmentation.map_preimage f.2)⟩⟩
    have : Φ.Faithful :=
      ⟨fun h => ((𝟭 V).prod smallAugmentation).map_injective (congrArg (·.hom) h :)⟩
    have : Φ.Full := ⟨fun f => ⟨((𝟭 V).prod smallAugmentation).preimage f.hom,
      P'.hom_ext (((𝟭 V).prod smallAugmentation).map_preimage f.hom)⟩⟩
    have : Φ.EssSurj := ⟨fun a => by
      obtain ⟨⟨y, ⟨_ | _⟩⟩, ha⟩ := a
      · rename_i n
        exact ⟨(y, AsSmall.up.obj n), ⟨Iso.refl _⟩⟩
      · exact absurd rfl ha⟩
    have : Φ.IsEquivalence := { }
    exact isLocalOver_nerveMap_comp
      (show Φ ⋙ P'.ι = (𝟭 V).prod smallAugmentation from rfl)
      (isLocalOver_nerveMap_of_isEquivalence Φ _ hW) (isLocalOver_prod_of_forall Q _ hW hQ)
  -- the translation is local on all objects and on those of `P`
  have hT : IsLocalOver W (nerveMap ((𝟭 U).prod smallAugmentation ⋙ translation c)) w := by
    refine (hprod (𝟭 U)).comp (IsLocalOver.of_comp_left
      (isLocalOver_nerveMap_of_adjunction (prodStarAdjunction U) _ hW) ?_)
    have hι : prodStar U ⋙ (𝟭 U).prod (𝟭 Δp) ⋙ translation c = 𝟭 U :=
      CategoryTheory.Functor.ext (fun _ => rfl) fun y z f => by
        refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
        change ((translates c).map (𝟙 WithInitial.star)).app y ≫ f = f
        rw [CategoryTheory.Functor.map_id]
        exact Category.id_comp f
    change IsLocalOver W (nerveMap (prodStar U ⋙ (𝟭 U).prod (𝟭 Δp) ⋙ translation c)) w
    rw [hι]
    exact IsLocalOver.of_isIso hW (𝟙 (nerve U)) w
  have hmem : ∀ (y : U) (n : SimplexCategory), P (((translatesDiagram c).obj n).obj y) :=
    fun y n => hP coprod.inr (hc n)
  have hPT : ∀ p : P.FullSubcategory × Δp, P ((P.ι.prod (𝟭 Δp) ⋙ translation c).obj p) := by
    rintro ⟨y, ⟨_ | _⟩⟩
    · exact hmem _ _
    · exact y.2
  let TP' := P.lift (P.ι.prod (𝟭 Δp) ⋙ translation c) hPT
  have hTP' : IsLocalOver W (nerveMap ((𝟭 P.FullSubcategory).prod smallAugmentation ⋙ TP'))
      (nerveMap P.ι ≫ w) := by
    have hS : nerveMap (P.ι.prod (𝟭 Δp) ⋙ translation c) ≫ w =
        nerveMap TP' ≫ nerveMap P.ι ≫ w := Category.assoc (nerveMap TP') (nerveMap P.ι) w
    refine (hS ▸ hprod P.ι).comp (g := nerveMap TP') (IsLocalOver.of_comp_left
      (isLocalOver_nerveMap_of_adjunction (prodStarAdjunction P.FullSubcategory) _ hW) ?_)
    have hι : prodStar P.FullSubcategory ⋙ TP' = 𝟭 _ :=
      CategoryTheory.Functor.ext (fun _ => rfl) fun y z f => P.hom_ext (by
        refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
        change ((translates c).map (𝟙 WithInitial.star)).app y.obj ≫ f.hom = f.hom
        rw [CategoryTheory.Functor.map_id]
        exact Category.id_comp f.hom)
    change IsLocalOver W (nerveMap (prodStar P.FullSubcategory ⋙ TP')) _
    rw [hι]
    exact IsLocalOver.of_isIso hW (𝟙 (nerve P.FullSubcategory)) _
  -- translates of objects and of objects of `P` by the terms of `c`
  let c' : AsSmall.{w} SimplexCategory ⥤ U := AsSmall.down ⋙ c
  let E := Comma c' (𝟭 U)
  let lam : U × AsSmall.{w} SimplexCategory ⥤ E :=
    { obj p := { left := p.2, right := p.1 ⨿ c'.obj p.2, hom := coprod.inr }
      map f :=
        { left := f.2, right := coprod.map f.1 (c'.map f.2), w := (coprod.inr_map _ _).symm }
      map_id p := CommaMorphism.ext rfl (by
        change coprod.map (𝟙 p.1) (c'.map (𝟙 p.2)) = 𝟙 (p.1 ⨿ c'.obj p.2)
        rw [c'.map_id, coprod.map_id_id])
      map_comp f g := CommaMorphism.ext rfl (by
        change coprod.map (f.1 ≫ g.1) (c'.map (f.2 ≫ g.2)) =
          coprod.map f.1 (c'.map f.2) ≫ coprod.map g.1 (c'.map g.2)
        rw [c'.map_comp, coprod.map_map]) }
  let elam (p : U × AsSmall.{w} SimplexCategory) (a : E) :
      (lam.obj p ⟶ a) ≃ (p ⟶ (a.right, a.left)) :=
    { toFun f := (coprod.inl ≫ f.right, f.left)
      invFun g :=
        { left := g.2, right := coprod.desc g.1 (c'.map g.2 ≫ a.hom)
          w := (coprod.inr_desc _ _).symm }
      left_inv f := CommaMorphism.ext rfl (coprod.hom_ext (coprod.inl_desc _ _)
        ((coprod.inr_desc _ _).trans f.w))
      right_inv g := Prod.ext (coprod.inl_desc _ _) rfl }
  let G : E ⥤ U × AsSmall.{w} SimplexCategory := Functor.prod' (Comma.snd _ _) (Comma.fst _ _)
  let adj : lam ⊣ G :=
    Adjunction.mkOfHomEquiv
      { homEquiv := elam
        homEquiv_naturality_left_symm := fun {p q} a f g =>
          CommaMorphism.ext rfl (by
            change coprod.desc (f.1 ≫ g.1) (c'.map (f.2 ≫ g.2) ≫ a.hom) =
              coprod.map f.1 (c'.map f.2) ≫ coprod.desc g.1 (c'.map g.2 ≫ a.hom)
            rw [coprod.map_desc, c'.map_comp, Category.assoc])
        homEquiv_naturality_right := fun f g => Prod.ext (Category.assoc _ _ _).symm rfl }
  let GP : E ⥤ P.FullSubcategory × AsSmall.{w} SimplexCategory :=
    Functor.prod' (P.lift (Comma.snd _ _) fun a => hP a.hom (hc _)) (Comma.fst _ _)
  let adjP : P.ι.prod (𝟭 _) ⋙ lam ⊣ GP :=
    adj.restrictFullyFaithful (C' := _) (D' := _)
      { preimage := fun f => (ObjectProperty.homMk f.1, f.2) } (Functor.FullyFaithful.id _)
      (Iso.refl _) (Iso.refl _)
  let jP := P.ι.prod (𝟭 (AsSmall.{w} SimplexCategory))
  let TU := P.lift ((𝟭 U).prod smallAugmentation ⋙ translation c) fun p => hmem _ _
  have hlam : lam ⋙ Comma.snd c' (𝟭 U) = TU ⋙ P.ι :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun p q f => by
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      change coprod.map f.1 (c.map f.2.down) =
        coprod.map (𝟙 p.1) (c.map f.2.down) ≫ coprod.map f.1 (𝟙 _)
      rw [coprod.map_map, Category.id_comp, Category.comp_id]
  have hj : IsLocalOver W (nerveMap jP) (nerveMap TU ≫ nerveMap P.ι ≫ w) := by
    have e : nerveMap TU ≫ nerveMap P.ι = nerveMap lam ≫ nerveMap (Comma.snd c' (𝟭 U)) :=
      (congrArg nerveMap hlam).symm
    rw [← Category.assoc, e, Category.assoc]
    exact IsLocalOver.of_comp_right (isLocalOver_nerveMap_of_adjunction adj _ hW)
      (isLocalOver_nerveMap_of_adjunction adjP _ hW)
  have hTU : IsLocalOver W (nerveMap TU) (nerveMap P.ι ≫ w) :=
    IsLocalOver.of_comp_left hj hTP'
  exact IsLocalOver.of_comp_left hTU hT

end Translates

end InfinityCat
