import Canon.Lemmas.DerivedGeometry.AffineMorphism.Calculus
import Canon.Lemmas.InfinityCat.NerveUniversalArrow
import Canon.Lemmas.InfinityCat.SolutionSet.UnderObjectsEdge
import Canon.Lemmas.InfinityCat.UniqueLiftsFromStart

/-!
# Affine morphisms between classical prestacks

A prestack in sets on a category `B` of ordinary algebras is the nerve of its category of
elements.  For such prestacks affineness is representability of fibres: a map of categories is
affine on nerves exactly when it has universal arrows, and the diagonal of a presheaf is affine
exactly when any two of its elements over one object have a universal map equalising them.

## Main results

* `FurtherTheory.AffineMorphism.isAffineMorphism_nerveMap_iff`
* `FurtherTheory.AffineMorphism.isAffineMorphism_nerveMap_map_iff`
* `FurtherTheory.AffineMorphism.hasAffineDiagonal_nerveMap_π_iff`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace FurtherTheory.AffineMorphism

open DerivedGeometry InfinityCat

/-- The map of nerves of a functor is affine exactly when every object of the target has a
universal arrow to the functor. -/
theorem isAffineMorphism_nerveMap_iff {E E' : Type u} [Category.{v} E] [Category.{v} E']
    (R : E' ⥤ E) :
    IsAffineMorphism (nerveMap R) ↔ ∀ x : E, ∃ (z : E') (η : x ⟶ R.obj z),
      ∀ w : E', Function.Bijective fun g : z ⟶ w => η ≫ R.map g := by
  rw [isAffineMorphism_iff_forall_underObjects]
  constructor
  · intro h x
    obtain ⟨c, hc⟩ := h (nerveEquiv.symm x)
    obtain ⟨d, e, rfl⟩ := underObjects.exists_ofEdge_eq c
    obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective d
    obtain ⟨η, rfl⟩ := nerveArrow_surjective R e
    exact ⟨z, η, fun w => (underObjects.isUniversalArrow_of_isStronglyInitial hc).bijective_nerve
      (η := η) w⟩
  · intro h y
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨z, η, hη⟩ := h x
    exact ⟨_, underObjects.isStronglyInitial_of_isUniversalArrow
      (isUniversalArrow_nerveArrow R η hη)⟩

section Elements

variable {B : Type u} [Category.{v} B]

/-- A map of presheaves of sets is affine exactly when each fibre over an element is
corepresentable: some map out of the object carries the element to the image of an element
through which all others factor uniquely. -/
theorem isAffineMorphism_nerveMap_map_iff {F G : B ⥤ Type u} (α : F ⟶ G) :
    IsAffineMorphism (nerveMap (CategoryOfElements.map α)) ↔
      ∀ (b : B) (y : G.obj b), ∃ (c : B) (x : F.obj c) (g : b ⟶ c),
        G.map g y = α.app c x ∧ ∀ (d : B) (x' : F.obj d) (h : b ⟶ d), G.map h y = α.app d x' →
          ∃! χ : c ⟶ d, F.map χ x = x' ∧ g ≫ χ = h := by
  rw [isAffineMorphism_nerveMap_iff]
  constructor
  · intro h b y
    obtain ⟨z, η, hη⟩ := h ⟨b, y⟩
    refine ⟨z.1, z.2, η.val, η.property, fun d x' k hk => ?_⟩
    obtain ⟨m, hm, huniq⟩ := (hη ⟨d, x'⟩).existsUnique ⟨k, hk⟩
    refine ⟨m.val, ⟨m.property, congrArg Subtype.val hm⟩, fun χ hχ => ?_⟩
    exact congrArg Subtype.val (huniq ⟨χ, hχ.1⟩ (Subtype.ext hχ.2))
  · rintro h ⟨b, y⟩
    obtain ⟨c, x, g, hg, huniv⟩ := h b y
    refine ⟨⟨c, x⟩, ⟨g, hg⟩, fun w => ⟨fun m m' hm => ?_, fun k => ?_⟩⟩
    · obtain ⟨d, x'⟩ := w
      obtain ⟨χ, -, huniq⟩ := huniv d x' (g ≫ m.val)
        ((Functor.map_comp_apply G g m.val y).trans ((congrArg _ hg).trans
          ((NatTrans.naturality_apply α m.val x).symm.trans (congrArg _ m.property))))
      exact Subtype.ext ((huniq m.val ⟨m.property, rfl⟩).trans
        (huniq m'.val ⟨m'.property, (congrArg Subtype.val hm).symm⟩).symm)
    · obtain ⟨χ, hχ, -⟩ := huniv w.1 w.2 k.val k.property
      exact ⟨⟨χ, hχ.1⟩, Subtype.ext hχ.2⟩

variable (F : B ⥤ Type u)

/-- The pairs of elements over one object. -/
def pairs : B ⥤ Type u where
  obj b := F.obj b × F.obj b
  map f := ↾fun p => (F.map f p.1, F.map f p.2)
  map_id b := by ext p <;> simp
  map_comp f g := by ext p <;> simp

/-- The first element of a pair. -/
def pairsFst : pairs F ⟶ F where
  app _ := ↾Prod.fst

/-- The second element of a pair. -/
def pairsSnd : pairs F ⟶ F where
  app _ := ↾Prod.snd

/-- An element, as a pair. -/
def pairsDiag : F ⟶ pairs F where
  app _ := ↾fun a => (a, a)

/-- An element of pairs is determined by its two elements. -/
theorem elements_pairs_ext {p p' : (pairs F).Elements}
    (h₁ : (CategoryOfElements.map (pairsFst F)).obj p =
      (CategoryOfElements.map (pairsFst F)).obj p')
    (h₂ : (CategoryOfElements.map (pairsSnd F)).obj p =
      (CategoryOfElements.map (pairsSnd F)).obj p') : p = p' := by
  obtain ⟨b, a₁, a₂⟩ := p
  obtain ⟨b', a₁', a₂'⟩ := p'
  obtain ⟨hb, ha₁⟩ := Sigma.mk.inj_iff.1 (show (⟨b, a₁⟩ : F.Elements) = ⟨b', a₁'⟩ from h₁)
  subst hb
  obtain rfl := eq_of_heq ha₁
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1
    (show (⟨b, a₂⟩ : F.Elements) = ⟨b, a₂'⟩ from h₂)).2
  rfl

/-- The nerve of the elements of pairs maps to the fibre product over the base. -/
def pairsToFibreProduct : nerve (pairs F).Elements ⟶
    (fibreProduct (nerveMap (CategoryOfElements.π F)) (nerveMap (CategoryOfElements.π F)) :
      SSet.{max u v}) where
  app _ := ↾fun t =>
    ⟨((nerveMap (CategoryOfElements.map (pairsFst F))).app _ t,
      (nerveMap (CategoryOfElements.map (pairsSnd F))).app _ t), rfl⟩
  naturality _ _ _ := rfl

/-- The pairs of simplices with one image are the simplices of the elements of pairs. -/
theorem bijective_pairsToFibreProduct (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((pairsToFibreProduct F).app n) := by
  obtain ⟨⟨n⟩⟩ := n
  have hp := isDiscreteLeftFibration_nerveMap_π F
  have hP := isDiscreteLeftFibration_nerveMap_π (pairs F)
  refine ⟨fun t t' h => ?_, fun s => ?_⟩
  · have h₁ := congrArg (fun r => r.1.1) h
    have h₂ := congrArg (fun r => r.1.2) h
    refine hP.eq_of_app_eq (congrArg ((nerveMap (CategoryOfElements.π F)).app _) h₁ :) ?_
    refine ComposableArrows.ext₀ (elements_pairs_ext F
      (show (CategoryOfElements.map (pairsFst F)).obj
          ((show ComposableArrows (pairs F).Elements n from t).obj 0) =
        (CategoryOfElements.map (pairsFst F)).obj
          ((show ComposableArrows (pairs F).Elements n from t').obj 0) from
        congrArg (fun r : ComposableArrows F.Elements n => r.obj 0) h₁)
      (show (CategoryOfElements.map (pairsSnd F)).obj
          ((show ComposableArrows (pairs F).Elements n from t).obj 0) =
        (CategoryOfElements.map (pairsSnd F)).obj
          ((show ComposableArrows (pairs F).Elements n from t').obj 0) from
        congrArg (fun r : ComposableArrows F.Elements n => r.obj 0) h₂))
  · obtain ⟨⟨a, c⟩, h⟩ := s
    let A : ComposableArrows F.Elements n := a
    let C : ComposableArrows F.Elements n := c
    let T : ComposableArrows B n := (nerveMap (CategoryOfElements.π F)).app _ a
    obtain ⟨x₂, hx₂⟩ := exists_eq_elements (F := F)
      (show (C.obj 0).1 = (A.obj 0).1 from
        congrArg (fun r : ComposableArrows B n => r.obj 0) h.symm)
    obtain ⟨t, ⟨ht, ht₀⟩, -⟩ := hP n T (nerveEquiv.symm ⟨(A.obj 0).1, ((A.obj 0).2, x₂)⟩)
      (ComposableArrows.ext₀ rfl)
    refine ⟨t, Subtype.ext (Prod.ext (hp.eq_of_app_eq ?_ ?_) (hp.eq_of_app_eq ?_ ?_))⟩
    · exact ht
    · refine (vertexOf_app _ t 0).trans ?_
      rw [ht₀]
      exact ComposableArrows.ext₀ rfl
    · exact ht.trans h
    · refine (vertexOf_app _ t 0).trans ?_
      rw [ht₀]
      exact ComposableArrows.ext₀ hx₂.symm

/-- The diagonal of a presheaf of sets is affine exactly when any two elements over one object
have a universal map that equalises them. -/
theorem hasAffineDiagonal_nerveMap_π_iff :
    HasAffineDiagonal (nerveMap (CategoryOfElements.π F)) ↔
      ∀ (b : B) (x y : F.obj b), ∃ (c : B) (g : b ⟶ c), F.map g x = F.map g y ∧
        ∀ (d : B) (h : b ⟶ d), F.map h x = F.map h y → ∃! χ : c ⟶ d, g ≫ χ = h := by
  have : ∀ n, IsIso ((pairsToFibreProduct F).app n) := fun n =>
    (isIso_iff_bijective _).2 (bijective_pairsToFibreProduct F n)
  have := NatIso.isIso_of_isIso_app (pairsToFibreProduct F)
  let e := asIso (pairsToFibreProduct F)
  have : Quasicategory (fibreProduct (nerveMap (CategoryOfElements.π F))
      (nerveMap (CategoryOfElements.π F)) : SSet.{max u v}) :=
    quasicategory_of_iso e
  have he : nerveMap (CategoryOfElements.map (pairsDiag F)) ≫ e.hom =
      diagonal (nerveMap (CategoryOfElements.π F)) := rfl
  have key : HasAffineDiagonal (nerveMap (CategoryOfElements.π F)) ↔
      IsAffineMorphism (nerveMap (CategoryOfElements.map (pairsDiag F))) := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' := IsAffineMorphism.comp h (isAffineMorphism_of_iso e.symm)
      rwa [← he, Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id] at h'
    · unfold HasAffineDiagonal
      rw [← he]
      exact h.comp (isAffineMorphism_of_iso e)
  rw [key, isAffineMorphism_nerveMap_map_iff]
  constructor
  · intro h b x y
    obtain ⟨c, z, g, hg, huniv⟩ := h b (x, y)
    have h₁ : F.map g x = z := congrArg Prod.fst hg
    have h₂ : F.map g y = z := congrArg Prod.snd hg
    refine ⟨c, g, h₁.trans h₂.symm, fun d k hk => ?_⟩
    obtain ⟨χ, hχ, huniq⟩ := huniv d (F.map k x) k (Prod.ext rfl hk.symm)
    refine ⟨χ, hχ.2, fun χ' hχ' => huniq χ' ⟨?_, hχ'⟩⟩
    rw [← h₁, ← hχ', Functor.map_comp_apply]
  · rintro h b ⟨x, y⟩
    obtain ⟨c, g, hg, huniv⟩ := h b x y
    refine ⟨c, F.map g x, g, Prod.ext rfl hg.symm, fun d x' k hk => ?_⟩
    have hk₁ : F.map k x = x' := congrArg Prod.fst hk
    have hk₂ : F.map k y = x' := congrArg Prod.snd hk
    obtain ⟨χ, hχ, huniq⟩ := huniv d k (hk₁.trans hk₂.symm)
    refine ⟨χ, ⟨?_, hχ⟩, fun χ' hχ' => huniq χ' hχ'.2⟩
    rw [← Functor.map_comp_apply, hχ, hk₁]

end Elements

end FurtherTheory.AffineMorphism
