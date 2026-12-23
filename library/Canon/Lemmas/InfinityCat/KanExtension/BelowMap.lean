import Canon.Lemmas.InfinityCat.KanExtension.ReflectiveImage
import Canon.Lemmas.InfinityCat.KanExtension.Single

/-!
# Functors between the objects over an object

A functor `R` carrying the objects of a class `P'` over `b` into a class `P` maps them to those
of `P` over `R b`, compatibly with the cones.  If `R` is fully faithful and injective on objects and
every object of `P` has an initial arrow to the image of `R`, with target in that of `P'`, the
image is reflective, so a cone on the objects over `R b` is a colimit cone exactly when its
pullback is one.

## Main definitions and results

* `InfinityCat.KanExtension.belowMap`
* `InfinityCat.KanExtension.hasReflections_inImage_belowMap`
* `InfinityCat.KanExtension.belowOverBelow`: the objects over an object over `b`.
-/

universe u

open CategoryTheory Simplicial SSet

namespace InfinityCat.KanExtension

variable {Q Q' : Type u} [Category.{0} Q] [Category.{0} Q'] {P : Q → Prop} {P' : Q' → Prop}
  (R : Q' ⥤ Q) (b : Q') (hR : ∀ a, P' a → (a ⟶ b) → P (R.obj a))

/-- The images of the objects of `P'` over an object. -/
def belowMap : Below P' b ⥤ Below P (R.obj b) where
  obj a := CostructuredArrow.mk (S := ObjectProperty.ι P)
    (Y := (⟨R.obj a.left.obj, hR _ a.left.property a.hom⟩ : ObjectProperty.FullSubcategory P))
    (R.map a.hom)
  map f := CostructuredArrow.homMk (ObjectProperty.homMk (R.map f.left.hom))
    ((R.map_comp _ _).symm.trans (congrArg R.map (CostructuredArrow.w f)))
  map_id _ := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (R.map_id _))
  map_comp _ _ := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (R.map_comp _ _))

instance [R.Faithful] : (belowMap R b hR).Faithful where
  map_injective h := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
    (R.map_injective (congrArg (fun φ ↦ φ.left.hom) h)))

instance [R.Full] [R.Faithful] : (belowMap R b hR).Full where
  map_surjective {a a'} f := by
    obtain ⟨g, hg⟩ := R.map_surjective f.left.hom
    refine ⟨CostructuredArrow.homMk (ObjectProperty.homMk g) (R.map_injective ?_),
      CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ hg)⟩
    refine (R.map_comp _ _).trans ?_
    exact (congrArg (· ≫ R.map a'.hom) hg).trans (CostructuredArrow.w f)

/-- The images are distinct. -/
theorem belowMap_obj_injective [R.Faithful] (hinj : Function.Injective R.obj) :
    Function.Injective (belowMap R b hR).obj := fun a a' h ↦ by
  obtain ⟨⟨c, hc⟩, f, rfl⟩ := a.mk_surjective
  obtain ⟨⟨c', hc'⟩, f', rfl⟩ := a'.mk_surjective
  obtain rfl : c = c' := hinj (congrArg (fun z ↦ z.left.obj) h)
  obtain rfl : f = f' := R.map_injective (eq_of_heq (congr_arg_heq (fun z ↦ Comma.hom z) h))
  rfl

/-- An object over `R b` whose source comes from `P'` is the image of an object over `b`. -/
theorem exists_belowMap_obj_eq [R.Full] (a : Below P (R.obj b))
    (h : ∃ a', P' a' ∧ R.obj a' = a.left.obj) : ∃ a', (belowMap R b hR).obj a' = a := by
  obtain ⟨⟨c, hc⟩, f, rfl⟩ := a.mk_surjective
  obtain ⟨a', ha', rfl : R.obj a' = c⟩ := h
  obtain ⟨g, rfl⟩ := R.map_surjective f
  exact ⟨CostructuredArrow.mk (S := ObjectProperty.ι P')
    (Y := (⟨a', ha'⟩ : ObjectProperty.FullSubcategory P')) g, rfl⟩

/-- The cone at `b` maps to the cone at its image. -/
theorem mapPair_belowMap_comp_cone :
    Join.mapPair (belowMap R b hR) (𝟭 (Fin 1)) ⋙ cone P (ComposableArrows.mk₀ (R.obj b)) =
      cone P' (ComposableArrows.mk₀ b) ⋙ R := by
  refine CategoryTheory.Functor.hext (fun z ↦ ?_) fun z z' φ ↦ ?_
  · rcases z with a | j
    · rfl
    · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
  · cases φ with
    | left => rfl
    | right i j f =>
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact heq_of_eq (R.map_id b).symm
    | edge a j =>
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact heq_of_eq ((Category.comp_id (R.map a.hom)).trans
        (congrArg R.map (Category.comp_id a.hom).symm))

/-- The pullback of the cone at the image, on nerves. -/
theorem nerveMap_belowMap_comp_cone {X : SSet.{u}} (F : nerve Q ⟶ X) :
    nerveMap (Join.mapPair (belowMap R b hR) (𝟭 (Fin 1))) ≫
        nerveMap (cone P (ComposableArrows.mk₀ (R.obj b))) ≫ F =
      nerveMap (cone P' (ComposableArrows.mk₀ b)) ≫ nerveMap R ≫ F :=
  congrArg (fun Φ ↦ nerveMap Φ ≫ F) (mapPair_belowMap_comp_cone R b hR)

/-- Initial arrows to the image of `R` give reflections into the image. -/
theorem hasReflections_inImage_belowMap [R.Full] [R.Faithful]
    (h : ∀ a : Below P (R.obj b), (¬ ∃ a', P' a' ∧ R.obj a' = a.left.obj) →
      ∃ z, P' z ∧ ∃ u : a.left.obj ⟶ R.obj z,
        ∀ c (g : a.left.obj ⟶ R.obj c), ∃! k : R.obj z ⟶ R.obj c, u ≫ k = g) :
    Reflective.HasReflections (Reflective.inImage (belowMap R b hR)) := by
  intro a ha
  obtain ⟨z, hz, u, hu⟩ := h a fun h ↦ ha (exists_belowMap_obj_eq R b hR a h)
  obtain ⟨t, ht, -⟩ := hu b a.hom
  obtain ⟨t', rfl⟩ := R.map_surjective t
  refine ⟨(belowMap R b hR).obj (CostructuredArrow.mk (S := ObjectProperty.ι P')
    (Y := (⟨z, hz⟩ : ObjectProperty.FullSubcategory P')) t'),
    CostructuredArrow.homMk (ObjectProperty.homMk u) ht, ⟨_, rfl⟩, ?_⟩
  rintro _ ⟨c, rfl⟩ g
  obtain ⟨k, hk, huniq⟩ := hu c.left.obj g.left.hom
  refine ⟨CostructuredArrow.homMk (ObjectProperty.homMk k) ?_,
    CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ hk), fun k' hk' ↦ ?_⟩
  · refine (hu b a.hom).unique ?_ ht
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R.map c.hom) hk).trans ?_)
    exact CostructuredArrow.w g
  · exact CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
      (huniq k'.left.hom (congrArg (fun φ ↦ φ.left.hom) hk')))

section Over

variable {b₀ : Q} (Y : Q → Prop) (w : Below P b₀)

/-- The objects of `Y` over an object over `b₀` are those over its source. -/
def belowOverBelow :
    Below (fun a : Below P b₀ ↦ Y a.left.obj) w ⥤ Below Y w.left.obj where
  obj a := CostructuredArrow.mk (S := ObjectProperty.ι Y)
    (Y := (⟨a.left.obj.left.obj, a.left.property⟩ : ObjectProperty.FullSubcategory Y))
    a.hom.left.hom
  map f := CostructuredArrow.homMk (ObjectProperty.homMk f.left.hom.left.hom)
    (congrArg (fun φ ↦ φ.left.hom) (CostructuredArrow.w f))
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (belowOverBelow Y w).Faithful where
  map_injective h := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
    (CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
      (congrArg (fun φ ↦ φ.left.hom) h))))

instance : (belowOverBelow Y w).Full where
  map_surjective {a a'} f := by
    have hf : f.left.hom ≫ a'.hom.left.hom = a.hom.left.hom := CostructuredArrow.w f
    refine ⟨CostructuredArrow.homMk (ObjectProperty.homMk (CostructuredArrow.homMk
      (ObjectProperty.homMk f.left.hom) ?_))
        (CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ hf)), rfl⟩
    have h₁ : a.hom.left.hom ≫ w.hom = a.left.obj.hom := CostructuredArrow.w a.hom
    have h₂ : a'.hom.left.hom ≫ w.hom = a'.left.obj.hom := CostructuredArrow.w a'.hom
    change f.left.hom ≫ a'.left.obj.hom = a.left.obj.hom
    exact ((congrArg (f.left.hom ≫ ·) h₂.symm).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ w.hom) hf))).trans h₁

/-- Every object over the source lies over `b₀` in one way. -/
theorem belowOverBelow_bijective (hY : ∀ a, Y a → P a) :
    Function.Bijective (belowOverBelow Y w).obj := by
  constructor
  · intro a a' h
    obtain ⟨⟨c, hc⟩, f, rfl⟩ := a.mk_surjective
    obtain ⟨⟨c', hc'⟩, f', rfl⟩ := a'.mk_surjective
    obtain ⟨⟨d, hd⟩, g, rfl⟩ := c.mk_surjective
    obtain ⟨⟨d', hd'⟩, g', rfl⟩ := c'.mk_surjective
    obtain rfl : d = d' := congrArg (fun z ↦ z.left.obj) h
    have e : f.left.hom = f'.left.hom := eq_of_heq (congr_arg_heq (fun z ↦ Comma.hom z) h)
    obtain rfl : g = g' := (CostructuredArrow.w f).symm.trans
      ((congrArg (· ≫ w.hom) e).trans (CostructuredArrow.w f'))
    obtain rfl : f = f' := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ e)
    rfl
  · intro a
    obtain ⟨⟨d, hd⟩, g, rfl⟩ := a.mk_surjective
    let d' : Below P b₀ := CostructuredArrow.mk (S := ObjectProperty.ι P)
      (Y := (⟨d, hY d hd⟩ : ObjectProperty.FullSubcategory P)) (g ≫ w.hom)
    exact ⟨CostructuredArrow.mk (S := ObjectProperty.ι fun a : Below P b₀ ↦ Y a.left.obj)
      (Y := (⟨d', hd⟩ : ObjectProperty.FullSubcategory fun a : Below P b₀ ↦ Y a.left.obj))
      (CostructuredArrow.homMk (ObjectProperty.homMk g) rfl : d' ⟶ w), rfl⟩

/-- The cone over an object over `b₀` is the cone at its source. -/
theorem mapPair_belowOverBelow_comp_cone :
    Join.mapPair (belowOverBelow Y w) (𝟭 (Fin 1)) ⋙ cone Y (ComposableArrows.mk₀ w.left.obj) =
      cone (fun a : Below P b₀ ↦ Y a.left.obj) (ComposableArrows.mk₀ w) ⋙
        CostructuredArrow.proj _ _ ⋙ ObjectProperty.ι P := by
  refine CategoryTheory.Functor.hext (fun z ↦ ?_) fun z z' φ ↦ ?_
  · rcases z with a | j
    · rfl
    · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
  · cases φ with
    | left => rfl
    | right i j f =>
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
    | edge a j =>
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact heq_of_eq rfl

end Over

end InfinityCat.KanExtension
