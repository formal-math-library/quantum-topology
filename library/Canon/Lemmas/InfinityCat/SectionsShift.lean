import Canon.InfinityCat.BeckChevalleyDescent
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.InfinityCat.SectionsEquivalence

/-!
# Shifted coCartesian sections extend to the augmented simplex category

Restriction of coCartesian sections over the composite of a functor with a shift is an
equivalence.  For the simplex category `Δ` inside the augmented simplex category `Δ₊` the shift is
`[n] ↦ [0] ⋆ [n]`, with the bottom coface as transformation from the identity and the map that
merges the two bottom elements as left inverse.  So for a coCartesian fibration over `Δ` the
coCartesian sections of the shifted family over `Δ₊`, which are its zeroth term, are those over
`Δ`.  This is the step that computes the monad of a totalisation.

## Main results

* `InfinityCat.isEquivalence_coCartesianSectionsRestrict_of_natTrans`: the criterion for functors.
* `InfinityCat.isEquivalence_restrict_shift`: the case of the shift of `Δ`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open TwoCells (timesHomotopy)

variable {P Q D : Type u} [Category.{u} P] [Category.{u} Q] [Category.{u} D] {X : SSet.{u}}
  {q : X ⟶ nerve D}

/-- Restriction of coCartesian sections along a functor `J` is an equivalence if `J` has a
partner `K` with transformations from the identities to the composites which, after `G`, have a
common left inverse. -/
theorem isEquivalence_coCartesianSectionsRestrict_of_natTrans (hq : IsCoCartesianFibration q)
    {J : P ⥤ Q} {K : Q ⥤ P} {G : Q ⥤ D} (w : 𝟭 P ⟶ J ⋙ K) (w' : 𝟭 Q ⟶ K ⋙ J)
    (ε : K ⋙ J ⋙ G ⟶ G) (hw' : ∀ x, G.map (w'.app x) ≫ ε.app x = 𝟙 (G.obj x))
    (hw : ∀ x, G.map (J.map (w.app x)) ≫ ε.app (J.obj x) = 𝟙 (G.obj (J.obj x))) :
    IsEquivalence (coCartesianSectionsRestrict q (fst (nerve Q) Δ[0] ≫ nerveMap G)
      (nerveMap J)) := by
  have : Quasicategory (Δ[0] : SSet.{u}) :=
    ⟨fun _ _ _ _ _ => ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  have hP : Functor.whiskerRight w (J ⋙ G) ≫ Functor.whiskerLeft J ε = 𝟙 (J ⋙ G) :=
    NatTrans.ext (funext hw)
  have hQ : Functor.whiskerRight w' G ≫ ε = 𝟙 G := NatTrans.ext (funext hw')
  refine isEquivalence_coCartesianSectionsRestrict hq _ _ (nerveMap K) (nerveHomotopy w)
    (ι₀_nerveHomotopy w) (ι₁_nerveHomotopy w) (nerveHomotopy w') (ι₀_nerveHomotopy w')
    (ι₁_nerveHomotopy w') (fst (nerve Q) Δ[0] ▷ Δ[1] ≫ nerveHomotopy ε) ?_ ?_
    (fst (nerve P) Δ[0] ▷ Δ[2] ≫
      nervePrism (Functor.whiskerRight w (J ⋙ G)) (Functor.whiskerLeft J ε)) ?_ ?_ ?_
    (fst (nerve Q) Δ[0] ▷ Δ[2] ≫ nervePrism (Functor.whiskerRight w' G) ε) ?_ ?_ ?_
  · rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc]
    refine Eq.trans ?_ (congrArg (fst (nerve Q) Δ[0] ≫ ·) (ι₀_nerveHomotopy ε))
    ext d x
    rfl
  · refine Eq.trans ?_ (congrArg (fst (nerve Q) Δ[0] ≫ ·) (ι₁_nerveHomotopy ε))
    ext d x
    rfl
  · rw [whisker_exchange_assoc, δ_two_nervePrism,
      ← nerveHomotopy_comp_nerveMap_eq_whiskerRight]
    ext d x
    rfl
  · rw [whisker_exchange_assoc, δ_zero_nervePrism, ← comp_whiskerRight_assoc,
      whiskerRight_fst, comp_whiskerRight_assoc, whiskerRight_nerveMap_comp_nerveHomotopy]
  · rw [whisker_exchange_assoc, δ_one_nervePrism, hP]
    refine (congrArg (fst (nerve P) Δ[0] ▷ Δ[1] ≫ ·) (nerveHomotopy_id (J ⋙ G))).trans ?_
    rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc]
    rfl
  · rw [whisker_exchange_assoc, δ_two_nervePrism,
      ← nerveHomotopy_comp_nerveMap_eq_whiskerRight]
    ext d x
    rfl
  · rw [whisker_exchange_assoc, δ_zero_nervePrism]
  · rw [whisker_exchange_assoc, δ_one_nervePrism, hQ]
    refine (congrArg (fst (nerve Q) Δ[0] ▷ Δ[1] ≫ ·) (nerveHomotopy_id G)).trans ?_
    rw [whiskerRight_fst_assoc]

namespace AugDelta

open AugmentedSimplexCategory

/-- The underlying object of `[0] ⋆ x`. -/
def shiftObj (x : AugmentedSimplexCategory) : SimplexCategory :=
  WithInitial.casesOn x (fun n => tensorObjOf ⦋0⦌ n) ⦋0⦌

/-- `[0] ⋆ x` lies in the simplex category. -/
def shiftObjIso (x : AugmentedSimplexCategory) :
    AugmentedSimplexCategory.inclusion.obj (shiftObj x) ≅
      (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) ⊗ x :=
  WithInitial.casesOn (motive := fun x => AugmentedSimplexCategory.inclusion.obj (shiftObj x) ≅
    (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) ⊗ x) x (fun _ => Iso.refl _) (Iso.refl _)

/-- The simplex category inside the augmented one is full and faithful. -/
def inclusionFullyFaithful :
    (AugmentedSimplexCategory.inclusion : SimplexCategory ⥤ _).FullyFaithful where
  preimage f := WithInitial.down f
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- Ordinal sum with `[0]` on the left, with values in the simplex category. -/
def shiftFunctor : AugmentedSimplexCategory ⥤ SimplexCategory where
  obj := shiftObj
  map {x y} f := inclusionFullyFaithful.preimage
    ((shiftObjIso x).hom ≫ (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) ◁ f ≫
      (shiftObjIso y).inv)
  map_id x := inclusionFullyFaithful.map_injective (by
    simp only [Functor.FullyFaithful.map_preimage, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id])
  map_comp f g := inclusionFullyFaithful.map_injective (by
    simp only [Functor.FullyFaithful.map_preimage, Functor.map_comp,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc])

/-- The shift on the small model, with values in the simplex category. -/
def toSimplex : AugDelta.{u} ⥤ AsSmall.{u} SimplexCategory :=
  AsSmall.down ⋙ shiftFunctor ⋙ AsSmall.up

/-- The inclusion of the simplex category. -/
abbrev ofSimplex : AsSmall.{u} SimplexCategory ⥤ AugDelta.{u} :=
  AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up

/-- The map `[0] ⋆ ([0] ⋆ x) ⟶ [0] ⋆ x` that merges the two bottom elements. -/
def merge (x : AugmentedSimplexCategory) :
    (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) ⊗ ((WithInitial.of ⦋0⦌) ⊗ x) ⟶
      (WithInitial.of ⦋0⦌) ⊗ x :=
  (α_ _ _ x).inv ≫ AugmentedSimplexCategory.inclusion.map (SimplexCategory.const (tensorObjOf ⦋0⦌ ⦋0⦌) ⦋0⦌ 0) ▷ x

/-- Merging is natural. -/
theorem merge_naturality {x y : AugmentedSimplexCategory} (f : x ⟶ y) :
    (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) ◁ (WithInitial.of ⦋0⦌) ◁ f ≫ merge y =
      merge x ≫ (WithInitial.of ⦋0⦌) ◁ f := by
  refine (MonoidalCategory.associator_inv_naturality_right_assoc _ _ f _).trans
    (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (whisker_exchange _ f)

/-- Merging is left inverse to the shifted bottom coface. -/
theorem whiskerLeft_inr_merge (x : AugmentedSimplexCategory) :
    (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) ◁ inr (WithInitial.of ⦋0⦌) x ≫ merge x =
      𝟙 _ := by
  let z : AugmentedSimplexCategory := WithInitial.of ⦋0⦌
  let μ : z ⊗ z ⟶ z := AugmentedSimplexCategory.inclusion.map (SimplexCategory.const (tensorObjOf ⦋0⦌ ⦋0⦌) ⦋0⦌ 0)
  have hμ : ∀ f : z ⟶ z ⊗ z, f ≫ μ = 𝟙 z := fun f =>
    inclusionFullyFaithful.homEquiv.symm.injective (Subsingleton.elim _ _)
  refine tensorObj_hom_ext _ _ ?_ ?_
  · have h₁ : inl z (z ⊗ x) ≫ (α_ z z x).inv = inl z z ≫ inl (z ⊗ z) x := by
      rw [Iso.comp_inv_eq, Category.assoc, inl_comp_inl_comp_associator]
    rw [Category.comp_id]
    change inl z x ≫ (𝟙 z ⊗ₘ inr z x) ≫ (α_ z z x).inv ≫ (μ ⊗ₘ 𝟙 x) = inl z x
    rw [inl_comp_tensorHom_assoc, Category.id_comp, reassoc_of% h₁, inl_comp_tensorHom,
      ← Category.assoc, hμ, Category.id_comp]
  · have h₁ : inr z x ≫ inr z (z ⊗ x) ≫ (α_ z z x).inv = inr (z ⊗ z) x := by
      rw [← Category.assoc, Iso.comp_inv_eq, inr_comp_associator]
    rw [Category.comp_id]
    change inr z x ≫ (𝟙 z ⊗ₘ inr z x) ≫ (α_ z z x).inv ≫ (μ ⊗ₘ 𝟙 x) = inr z x
    rw [inr_comp_tensorHom_assoc, reassoc_of% h₁, inr_comp_tensorHom, Category.id_comp]

/-- The bottom coface, into the shift. -/
def cofaceAug : 𝟭 AugmentedSimplexCategory ⟶
    shiftFunctor ⋙ AugmentedSimplexCategory.inclusion where
  app x := inr _ x ≫ (shiftObjIso x).inv
  naturality {x y} f := by
    change f ≫ inr _ _ ≫ (shiftObjIso y).inv =
      (inr _ _ ≫ (shiftObjIso x).inv) ≫ (shiftObjIso x).hom ≫
        (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) ◁ f ≫ (shiftObjIso y).inv
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← id_tensorHom, inr_comp_tensorHom_assoc]

/-- Merging, between the shifts. -/
def mergeAug : shiftFunctor ⋙ AugmentedSimplexCategory.inclusion ⋙ shiftFunctor ⟶
    shiftFunctor where
  app x := inclusionFullyFaithful.preimage
    ((shiftObjIso (AugmentedSimplexCategory.inclusion.obj (shiftObj x))).hom ≫
      (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) ◁ (shiftObjIso x).hom ≫
        merge x ≫ (shiftObjIso x).inv)
  naturality {x y} f := by
    refine inclusionFullyFaithful.map_injective ?_
    simp only [Functor.comp_map, Functor.map_comp, shiftFunctor,
      Functor.FullyFaithful.map_preimage, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_inv_hom_assoc]
    rw [reassoc_of% (merge_naturality f)]

/-- Merging is left inverse to the shift of the bottom coface. -/
theorem shiftFunctor_map_cofaceAug_mergeAug (x : AugmentedSimplexCategory) :
    shiftFunctor.map (cofaceAug.app x) ≫ mergeAug.app x = 𝟙 _ := by
  refine inclusionFullyFaithful.map_injective ?_
  change ((shiftObjIso x).hom ≫ (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) ◁
      (inr _ x ≫ (shiftObjIso x).inv) ≫
        (shiftObjIso (AugmentedSimplexCategory.inclusion.obj (shiftObj x))).inv) ≫
    (shiftObjIso (AugmentedSimplexCategory.inclusion.obj (shiftObj x))).hom ≫
      (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) ◁ (shiftObjIso x).hom ≫
        merge x ≫ (shiftObjIso x).inv = 𝟙 _
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc,
    MonoidalCategory.whiskerLeft_inv_hom_assoc]
  rw [reassoc_of% (whiskerLeft_inr_merge x), Iso.hom_inv_id]

/-- The bottom coface on the small model. -/
def cofaceTo : 𝟭 AugDelta.{u} ⟶ toSimplex ⋙ ofSimplex where
  app x := AsSmall.up.map (cofaceAug.app (AsSmall.down.obj x))
  naturality _ _ f :=
    AsSmall.equiv.inverse.map_injective (cofaceAug.naturality (AsSmall.down.map f))

/-- The bottom coface between objects of the simplex category. -/
def coface : 𝟭 (AsSmall.{u} SimplexCategory) ⟶ ofSimplex ⋙ toSimplex where
  app n := AsSmall.up.map (inclusionFullyFaithful.preimage
    (cofaceAug.app (AugmentedSimplexCategory.inclusion.obj (AsSmall.down.obj n))))
  naturality _ _ f := AsSmall.equiv.inverse.map_injective (inclusionFullyFaithful.map_injective
    (cofaceAug.naturality (AugmentedSimplexCategory.inclusion.map (AsSmall.down.map f))))

/-- Merging on the small model. -/
def mergeTo : toSimplex.{u} ⋙ ofSimplex ⋙ toSimplex ⟶ toSimplex where
  app x := AsSmall.up.map (mergeAug.app (AsSmall.down.obj x))
  naturality _ _ f :=
    AsSmall.equiv.inverse.map_injective (mergeAug.naturality (AsSmall.down.map f))

/-- Merging is left inverse to the shift of the bottom coface on the small model. -/
theorem toSimplex_map_cofaceTo_mergeTo (x : AugDelta.{u}) :
    toSimplex.map (cofaceTo.app x) ≫ mergeTo.app x = 𝟙 _ :=
  AsSmall.equiv.inverse.map_injective
    (shiftFunctor_map_cofaceAug_mergeAug (AsSmall.down.obj x))

end AugDelta

/-- **Shifted coCartesian sections over `Δ₊` and over `Δ` agree.** -/
theorem isEquivalence_restrict_shift {X : SSet.{u}}
    {p : X ⟶ nerve (AsSmall.{u} SimplexCategory)} (hp : IsCoCartesianFibration p) :
    IsEquivalence (coCartesianSectionsRestrict p
      (fst (nerve AugDelta.{u}) Δ[0] ≫ nerveMap AugDelta.toSimplex) AugDelta.inclusion) :=
  isEquivalence_coCartesianSectionsRestrict_of_natTrans (J := AugDelta.ofSimplex)
    (K := AugDelta.toSimplex) (G := AugDelta.toSimplex) hp AugDelta.coface AugDelta.cofaceTo
    AugDelta.mergeTo AugDelta.toSimplex_map_cofaceTo_mergeTo fun n =>
      AugDelta.toSimplex_map_cofaceTo_mergeTo (AugDelta.ofSimplex.obj n)

end InfinityCat
