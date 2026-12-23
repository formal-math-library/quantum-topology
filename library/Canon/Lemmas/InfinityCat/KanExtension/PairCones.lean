import Canon.Lemmas.InfinityCat.KanExtension.BelowMap

/-!
# Left Kan extensions in one of two variables

Let `P` be a class of objects of a category `Q'`.  A map on the nerve of `Q × Q'` has a colimit cone
at `(a, b)` on the pairs whose second component lies in `P` exactly when its restriction to the
second variable, at `a`, has a colimit cone at `b` on the objects in `P`.  So families of left Kan
extensions are left Kan extensions of families (Lurie, *Higher topos theory*, Proposition 5.1.2.2).

## Main results

* `InfinityCat.KanExtension.isColimitOver_cone_comp_iff`: invariance under isomorphisms.
* `InfinityCat.KanExtension.isColimitOver_cone_prod_iff`
-/

universe u

open CategoryTheory Simplicial SSet
open InfinityCat.NerveCone

namespace InfinityCat.KanExtension

variable {Q Q' : Type u} [Category.{0} Q] [Category.{0} Q'] {X S : SSet.{u}} {q : X ⟶ S}

/-- The cones of a map and of its pullback along an isomorphism of categories correspond. -/
theorem isColimitOver_cone_comp_iff (R : Q' ⥤ Q) [R.Full] [R.Faithful]
    (hR : Function.Bijective R.obj) (P : Q → Prop) (b : Q') (F : nerve Q ⟶ X) :
    IsColimitOver q (nerveMap (cone (fun a ↦ P (R.obj a)) (ComposableArrows.mk₀ b)) ≫
        nerveMap R ≫ F) ↔
      IsColimitOver q (nerveMap (cone P (ComposableArrows.mk₀ (R.obj b))) ≫ F) := by
  have hP : ∀ a, P (R.obj a) → (a ⟶ b) → P (R.obj a) := fun _ ha _ ↦ ha
  rw [← nerveMap_belowMap_comp_cone R b hP]
  exact NerveCone.isColimitOver_comp_iff.{0, u} (belowMap R b hP)
    ⟨belowMap_obj_injective R b hP hR.1, fun a ↦ exists_belowMap_obj_eq R b hP a (by
      obtain ⟨a', ha'⟩ := hR.2 a.left.obj
      exact ⟨a', by rw [ha']; exact a.left.property, ha'⟩)⟩

section Pairs

variable (P : Q' → Prop) (a : Q) (b : Q')

instance : (Prod.sectR a Q').Faithful where
  map_injective h := congrArg Prod.snd h

/-- The objects over the second component, as objects over the pair. -/
abbrev belowPair : Below P b ⥤ Below (fun z : Q × Q' ↦ P z.2) (a, b) :=
  belowMap (Prod.sectR a Q') b fun _ h _ ↦ h

instance : (belowPair P a b).Faithful where
  map_injective h := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
    (congrArg (fun φ ↦ φ.left.hom.2) h))

instance : (belowPair P a b).Full where
  map_surjective {c c'} f := by
    have hf : f.left.hom ≫ ((𝟙 a, c'.hom) : ((a, c'.left.obj) : Q × Q') ⟶ (a, b)) =
        (𝟙 a, c.hom) := CostructuredArrow.w f
    refine ⟨CostructuredArrow.homMk (ObjectProperty.homMk f.left.hom.2) (congrArg Prod.snd hf),
      CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (Prod.ext ?_ rfl))⟩
    exact (congrArg Prod.fst hf).symm.trans (Category.comp_id _)

/-- The objects over a pair have reflections into those over its second component. -/
theorem hasReflections_belowPair :
    Reflective.HasReflections (Reflective.inImage (belowPair P a b)) := by
  intro z _
  let c : Below P b := CostructuredArrow.mk (S := ObjectProperty.ι P)
    (Y := (⟨z.left.obj.2, z.left.property⟩ : ObjectProperty.FullSubcategory P)) z.hom.2
  refine ⟨(belowPair P a b).obj c, CostructuredArrow.homMk (ObjectProperty.homMk
    ((z.hom.1, 𝟙 _) : z.left.obj ⟶ (a, z.left.obj.2)))
    (Prod.ext (Category.comp_id _) (Category.id_comp _)), ⟨_, rfl⟩, ?_⟩
  rintro _ ⟨c', rfl⟩ g
  have hg : g.left.hom ≫ ((𝟙 a, c'.hom) : ((a, c'.left.obj) : Q × Q') ⟶ (a, b)) = z.hom :=
    CostructuredArrow.w g
  refine ⟨(belowPair P a b).map (CostructuredArrow.homMk (ObjectProperty.homMk g.left.hom.2)
    (congrArg Prod.snd hg)), CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (Prod.ext ?_
      (Category.id_comp _))), fun k hk ↦ ?_⟩
  · exact (Category.comp_id _).trans ((congrArg Prod.fst hg).symm.trans (Category.comp_id _))
  · obtain ⟨k, rfl⟩ := (belowPair P a b).map_surjective k
    refine congrArg _ (CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ ?_))
    exact (Category.id_comp _).symm.trans (congrArg (fun φ ↦ φ.left.hom.2) hk)

/-- **Left Kan extensions in one of two variables are computed at each value of the other.** -/
theorem isColimitOver_cone_prod_iff [InnerFibration q] [Quasicategory S] (F : nerve (Q × Q') ⟶ X) :
    IsColimitOver q (nerveMap (cone (fun z : Q × Q' ↦ P z.2) (ComposableArrows.mk₀ (a, b))) ≫ F) ↔
      IsColimitOver q (nerveMap (cone P (ComposableArrows.mk₀ b)) ≫
        nerveMap (Prod.sectR a Q') ≫ F) := by
  have hinj : Function.Injective (belowPair P a b).obj :=
    belowMap_obj_injective _ b _ fun _ _ h ↦ congrArg Prod.snd h
  have e : nerveMap (Join.mapPair (belowPair P a b) (𝟭 (Fin 1))) ≫
      nerveMap (cone (fun z : Q × Q' ↦ P z.2) (ComposableArrows.mk₀ (a, b))) ≫ F =
        nerveMap (cone P (ComposableArrows.mk₀ b)) ≫ nerveMap (Prod.sectR a Q') ≫ F :=
    nerveMap_belowMap_comp_cone _ b _ F
  rw [← e]
  exact ⟨Reflective.isColimitOver_comp_embedding hinj (hasReflections_belowPair P a b),
    Reflective.isColimitOver_of_comp_embedding hinj (hasReflections_belowPair P a b)⟩

end Pairs

end InfinityCat.KanExtension
