/-
The inclusion of a linear Gray category in the one with formal sums of its 1-morphisms.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.FormalSum.Functor

/-!
# The inclusion in the formal sums

Every 1-morphism is a formal sum with one summand.

* `FurtherProofs.GrayCategories.FormalSum.inclusion`: the inclusion of linear Gray categories in
  those with formal sums of 1-morphisms, as a natural transformation.
-/

universe w u

noncomputable section

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k] {ι : Type}

namespace FormalSum

section

variable {B : LinearTwoCat.{w, u} k} {x y z : B}

/-- A 1-morphism as a formal sum. -/
abbrev single (f : x ⟶ y) : FormalSum (x ⟶ y) := ⟨1, fun _ => f⟩

/-- The 2-morphisms between 1-morphisms of `B`, as matrices. -/
def singleFunctor (x y : B) : (x ⟶ y) ⥤ FormalSum (x ⟶ y) where
  obj := single
  map θ _ _ := θ
  map_id f := hom_ext fun i j => by rw [Subsingleton.elim j i, id_apply_self]
  map_comp θ κ := hom_ext fun _ _ => (Fin.sum_univ_one fun _ => θ ≫ κ).symm

/-- The inclusion is linear. -/
theorem singleFunctor_linear (x y : B) :
    (singleFunctor x y).Additive ∧ (singleFunctor x y).Linear k :=
  ⟨⟨hom_ext fun _ _ => rfl⟩, ⟨fun _ _ => hom_ext fun _ _ => rfl⟩⟩

/-- The inclusion preserves horizontal composites. -/
theorem singleFunctor_horiz {f f' : x ⟶ y} {g g' : y ⟶ z} (θ : f ⟶ f') (κ : g ⟶ g') :
    (singleFunctor x z).map (θ ▷ g ≫ f' ◁ κ) =
      (horiz x y z).prodMap ((singleFunctor x y).map θ) ((singleFunctor y z).map κ) :=
  rfl

variable (B) in
/-- The inclusion of a 2-category in the one with formal sums of 1-morphisms. -/
def singleFun : LinearTwoFun B (core B).toTwoCat id :=
  mkTwoFun _ singleFunctor singleFunctor_linear (fun _ => rfl) (fun _ _ => rfl)
    (fun f g g' κ => by
      have h := singleFunctor_horiz (𝟙 f) κ
      rw [id_whiskerRight, Category.id_comp, CategoryTheory.Functor.map_id] at h
      exact heq_of_eq h)
    (fun θ g => by
      have h := singleFunctor_horiz θ (𝟙 g)
      rw [whiskerLeft_id, Category.comp_id, CategoryTheory.Functor.map_id] at h
      exact heq_of_eq h)

end

section

variable (D : GrayBox.{w, u} k ι) {i j l : ι} {x x' x'' : D.hom i j} {y y' y'' : D.hom j l}

/-- The inclusion preserves the comparison. -/
theorem total_single_boxComp (f : x ⟶ x') (g : y ⟶ y') (f' : x' ⟶ x'') (g' : y' ⟶ y'') :
    total ((singleFunctor _ _).map (D.comp f g f' g').hom) =
      total (boxComp (single f) (single g) (single f') (single g')).hom :=
  total_eq rfl rfl HEq.rfl HEq.rfl fun _ c _ d _ _ => by
    obtain rfl : swap c = d := Subsingleton.elim (α := Fin 1) _ _
    exact (cell_boxComp c rfl rfl rfl rfl).symm

/-- The inclusion, in terms of products. -/
def singleHom : GrayBox.Hom D (grayCore D).toGrayBox id where
  obj _ _ := id
  fn i j := singleFun (D.hom i j)
  obj_unit _ := rfl
  map _ _ := rfl
  comp f g f' g' := TwoCatCore.cell_of_total (total_single_boxComp D f g f' g')

end

/-- The inclusion of linear Gray categories in those with formal sums of 1-morphisms, as a natural
transformation. -/
def inclusion : 𝟭 (LinearGrayCat.{w, u} k ι) ⟶ functor where
  app D := functorOfBox (singleHom (toBox D))
  naturality _ _ _ := functor_ext fun _ => rfl

end FormalSum

end FurtherProofs.GrayCategories
