/-
The inclusion of a linear Gray category in its finite families.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Family.Functor

/-!
# The inclusion in the finite families

Every object is a family with one member, and every 1-morphism is a matrix with one entry.

* `FurtherProofs.GrayCategories.Family.inclusion`: the inclusion of linear Gray categories in
  their finite families, as a natural transformation.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k] {ι : Type}

namespace Family

section

variable {B : LinearTwoCat.{w, u} k} {x y z : B}

/-- A 1-morphism as a matrix with one entry. -/
abbrev Hom.single (f : x ⟶ y) : Hom (Family.single x) (Family.single y) where
  place _ _ := True
  entry _ := f
  row _ _ := Subsingleton.elim _ _
  column _ _ := Subsingleton.elim _ _

/-- The 2-morphisms between 1-morphisms of `B`, as 2-morphisms of families. -/
def singleFunctor (x y : B) : (x ⟶ y) ⥤ Hom (single x) (single y) where
  obj := Hom.single
  map θ _ := θ
  map_id _ := rfl
  map_comp {f g h} θ κ := funext fun p => (Hom.comp_apply (F := Hom.single f) (F' := Hom.single g)
    (F'' := Hom.single h) (fun _ => θ) (fun _ => κ) (s := p.src) (t := p.tgt) trivial trivial
    trivial).symm

/-- The inclusion is linear. -/
theorem singleFunctor_linear (x y : B) :
    (singleFunctor x y).Additive ∧ (singleFunctor x y).Linear k :=
  ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩

/-- The inclusion preserves identities. -/
theorem Hom.single_id (x : B) : single (𝟙 x) = one (Family.single x) :=
  ext_entry (fun s t => iff_of_true trivial (Subsingleton.elim s t)) fun _ _ _ _ => rfl

/-- The inclusion preserves composites. -/
theorem Hom.single_comp (f : x ⟶ y) (g : y ⟶ z) : single (f ≫ g) = (single f).mul (single g) :=
  ext_entry (fun _ _ => iff_of_true trivial ⟨0, trivial, trivial⟩) fun _ _ _ _ => rfl

variable (B) in
/-- The inclusion of a 2-category in its finite families. -/
noncomputable def singleFun : LinearTwoFun B (core B).toTwoCat single :=
  mkTwoFun _ singleFunctor singleFunctor_linear Hom.single_id Hom.single_comp
    (fun f g g' κ => Hom.heq_of_cell (Hom.single_comp f g) (Hom.single_comp f g')
      fun _ _ _ _ q q' => (cell_whiskerLeft f κ).trans (Hom.cell_left (F := Hom.single f)
        (G := Hom.single g) (G' := Hom.single g') (t := 0) (fun _ => κ) trivial trivial trivial q
          q').symm)
    (fun {_ _ _ f f'} θ g => Hom.heq_of_cell (Hom.single_comp f g) (Hom.single_comp f' g)
      fun _ _ _ _ q q' => (cell_whiskerRight θ g).trans (Hom.cell_right (F := Hom.single f)
        (F' := Hom.single f') (G := Hom.single g) (t := 0) (fun _ => θ) trivial trivial trivial q
          q').symm)

end

section

variable (D : GrayBox.{w, u} k ι) {i j l : ι} {x x' x'' : D.hom i j} {y y' y'' : D.hom j l}

/-- The inclusion preserves products of 1-morphisms. -/
theorem Hom.single_box (f : x ⟶ x') (g : y ⟶ y') : single (D.box f g) = box (single f) (single g) :=
  ext_entry (fun _ _ => iff_of_true trivial ⟨trivial, trivial⟩) fun _ _ _ _ => rfl

/-- The inclusion preserves the comparison. -/
theorem total_single_boxComp (f : x ⟶ x') (g : y ⟶ y') (f' : x' ⟶ x'') (g' : y' ⟶ y'') :
    (core (D.hom i l)).total ((singleFunctor _ _).map (D.comp f g f' g').hom) =
      (core (D.hom i l)).total
        (Hom.boxComp (Hom.single f) (Hom.single g) (Hom.single f') (Hom.single g')).hom := by
  refine total_eq rfl rfl (heq_of_eq ((Hom.single_comp _ _).trans
    (congrArg₂ Hom.mul (Hom.single_box D f g) (Hom.single_box D f' g'))))
    (heq_of_eq ((Hom.single_box D _ _).trans
      (congrArg₂ Hom.box (Hom.single_comp f f') (Hom.single_comp g g')))) ?_
  intro _ _ _ _ _ _ p q _ _
  exact (Hom.cell_boxComp (F := Hom.single f) (G := Hom.single g) (F' := Hom.single f')
    (G' := Hom.single g') (c₁ := 0) trivial trivial trivial trivial p q).symm

/-- The inclusion, in terms of products. -/
noncomputable def singleHom : GrayBox.Hom D (grayCore D).toGrayBox id where
  obj _ _ := single
  fn i j := singleFun (D.hom i j)
  obj_unit _ := rfl
  map _ _ := TwoCatCore.cell_of_total (total_eq rfl rfl (heq_of_eq (Hom.single_box D _ _))
    (heq_of_eq (Hom.single_box D _ _)) fun _ _ _ _ _ _ _ _ _ _ => rfl)
  comp f g f' g' := TwoCatCore.cell_of_total (total_single_boxComp D f g f' g')

end

/-- The inclusion of linear Gray categories in their finite families, as a natural
transformation. -/
noncomputable def inclusion : 𝟭 (LinearGrayCat.{w, u} k ι) ⟶ functor where
  app D := functorOfBox (singleHom (toBox D))
  naturality _ _ _ := functor_ext fun _ => rfl

end Family

end FurtherProofs.GrayCategories
