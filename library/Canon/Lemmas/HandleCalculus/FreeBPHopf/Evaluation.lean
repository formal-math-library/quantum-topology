/-
Braided functors from presented categories to 2-handlebodies, from values of the operations.
-/
import Canon.CategoryTheory.Monoidal.Presented
import Canon.Kirby.HandlebodyCategory

/-!
# Evaluation of words among 2-handlebodies

An interpretation of operations as morphisms of handlebodies extends to words by composition,
boundary connected sum and the crossings of bundles.  If the relations hold it gives a braided
monoidal functor from the presented category that sends each rank to that genus.
-/

universe u

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory PROB Kirby

variable {G : ℕ → ℕ → Type u}

/-- The value of a word among 2-handlebodies, given the values of the operations. -/
def evalWord (J : ∀ {a b}, G a b → ((HandlebodyCat.mk a) ⟶ ⟨b⟩)) :
    {a b : ℕ} → Word G a b → ((HandlebodyCat.mk a) ⟶ ⟨b⟩)
  | _, _, .op g => J g
  | _, _, .id _ => 𝟙 _
  | _, _, .comp f g => evalWord J f ≫ evalWord J g
  | _, _, .tensor f g => evalWord J f ⊗ₘ evalWord J g
  | _, _, .braid a b => (β_ (HandlebodyCat.mk a) ⟨b⟩).hom
  | _, _, .braidInv a b => (β_ (HandlebodyCat.mk a) ⟨b⟩).inv

variable (J : ∀ {a b}, G a b → ((HandlebodyCat.mk a) ⟶ ⟨b⟩))

/-- A cast word evaluates to the identification of the genera. -/
theorem evalWord_cast {a b : ℕ} (h : a = b) :
    evalWord J (Word.cast h) = eqToHom (congrArg HandlebodyCat.mk h) := by
  subst h
  rfl

/-- Congruent words have equal values when the relations hold. -/
theorem evalWord_congr {R : ∀ a b : ℕ, Word G a b → Word G a b → Prop}
    (hR : ∀ {a b} {f g : Word G a b}, R a b f g → evalWord J f = evalWord J g)
    {a b : ℕ} {f g : Word G a b} (h : Congr R f g) : evalWord J f = evalWord J g := by
  induction h with
  | rel h => exact hR h
  | refl f => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp_congr _ _ ih ih' => exact congrArg₂ (· ≫ ·) ih ih'
  | tensor_congr _ _ ih ih' => exact congrArg₂ (· ⊗ₘ ·) ih ih'
  | id_comp f => exact Category.id_comp _
  | comp_id f => exact Category.comp_id _
  | assoc f g h => exact Category.assoc _ _ _
  | tensor_id a b => exact id_tensorHom_id _ _
  | tensor_comp f g f' g' => exact (tensorHom_comp_tensorHom _ _ _ _).symm
  | tensor_assoc f g h =>
    simp only [evalWord, evalWord_cast]
    exact associator_naturality (evalWord J f) (evalWord J g) (evalWord J h)
  | zero_tensor f =>
    simp only [evalWord, evalWord_cast]
    erw [id_tensorHom]
    exact leftUnitor_naturality (evalWord J f)
  | tensor_zero f =>
    simp only [evalWord]
    erw [tensorHom_id]
    exact (Category.comp_id _).symm.trans
      ((rightUnitor_naturality (evalWord J f)).trans (Category.id_comp _))
  | braid_inv a b => exact Iso.hom_inv_id _
  | inv_braid a b => exact Iso.inv_hom_id _
  | braid_natural f g => exact BraidedCategory.braiding_naturality (evalWord J f) (evalWord J g)
  | braid_add_right a b c =>
    simp only [evalWord, evalWord_cast]
    erw [tensorHom_id, id_tensorHom]
    exact (BraidedCategory.braiding_tensor_right_hom (HandlebodyCat.mk a) ⟨b⟩ ⟨c⟩).trans
      rfl
  | braid_add_left a b c =>
    simp only [evalWord, evalWord_cast]
    erw [tensorHom_id, id_tensorHom]
    exact (BraidedCategory.braiding_tensor_left_hom (HandlebodyCat.mk a) ⟨b⟩ ⟨c⟩).trans
      rfl

variable {R : ∀ a b : ℕ, Word G a b → Word G a b → Prop}
  (hR : ∀ {a b} {f g : Word G a b}, R a b f g → evalWord J f = evalWord J g)

/-- The functor of an interpretation that satisfies the relations. -/
def evalFunctor : Presented R ⥤ HandlebodyCat where
  obj X := ⟨X.rank⟩
  map f := Quotient.liftOn f (evalWord J) fun _ _ h => evalWord_congr J hR h
  map_id _ := rfl
  map_comp f g := by
    obtain ⟨f, rfl⟩ := Presented.homMk_surjective f
    obtain ⟨g, rfl⟩ := Presented.homMk_surjective g
    rfl

/-- The functor is strictly monoidal. -/
def evalFunctorCoreMonoidal : (evalFunctor J hR).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left {X Y} f Z := by
    obtain ⟨f, rfl⟩ := Presented.homMk_surjective f
    exact (Category.comp_id _).trans
      ((tensorHom_id (evalWord J f) (HandlebodyCat.mk Z.rank)).symm.trans
        (Category.id_comp _).symm)
  μIso_hom_natural_right {X Y} Z f := by
    obtain ⟨f, rfl⟩ := Presented.homMk_surjective f
    exact (Category.comp_id _).trans
      ((id_tensorHom (HandlebodyCat.mk Z.rank) (evalWord J f)).symm.trans
        (Category.id_comp _).symm)
  associativity X Y Z := by
    simp only [Iso.refl_hom]
    erw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Category.id_comp, Category.comp_id]
    rw [Presented.associator_eq, eqToIso.hom, eqToHom_map]
    exact (Category.comp_id _).symm
  left_unitality X := by
    simp only [Iso.refl_hom]
    erw [MonoidalCategory.id_whiskerRight, Category.id_comp, Category.id_comp]
    rw [Presented.leftUnitor_eq, eqToIso.hom, eqToHom_map]
    rfl
  right_unitality X := by
    simp only [Iso.refl_hom]
    erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
    rw [Presented.rightUnitor_eq, eqToIso.hom, eqToHom_map]
    rfl

/-- The monoidal structure of the evaluation functor. -/
instance evalFunctorMonoidal : (evalFunctor J hR).Monoidal :=
  (evalFunctorCoreMonoidal J hR).toMonoidal

/-- The evaluation functor is braided. -/
instance evalFunctorBraided : (evalFunctor J hR).Braided where
  braided X Y := by
    change 𝟙 _ ≫ (β_ (HandlebodyCat.mk X.rank) ⟨Y.rank⟩).hom =
      (β_ (HandlebodyCat.mk X.rank) ⟨Y.rank⟩).hom ≫ 𝟙 _
    simp

end HandleCalculus.FreeBP
