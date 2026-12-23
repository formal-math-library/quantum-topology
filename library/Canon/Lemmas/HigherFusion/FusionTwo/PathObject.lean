import Canon.HigherFusion.FusionTwo.Classification.SVectNondegenerate
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Paths of objects in a category over super vector spaces

The isomorphisms between objects of an `sVect`-nondegenerate braided fusion category `B` form
another one, equivalent to `B` by either end.  A monoidal natural isomorphism between two
compatible equivalences `f g : A ⟶ B` is the same as an equivalence from `A` to it with ends `f`
and `g`; so `f` and `g` have the same image in every groupoid, that is, their edges are homotopic
in the classifying space of the category of equivalences.

## Main results

* `HigherFusion.SVectNondegenerate.path B`: the category of isomorphisms of objects of `B`.
* `HigherFusion.SVectNondegenerate.map_eq_map_of_iso`: isomorphic equivalences have the same
  image in every groupoid.
-/

namespace HigherFusion.SVectNondegenerate

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe u

variable {v : Type u} [Field v] (B : SVectNondegenerate v)

/-- Pairs of objects with an isomorphism between them. -/
structure IsoPair where
  /-- The source. -/
  left : B.carrier
  /-- The target. -/
  right : B.carrier
  /-- The isomorphism. -/
  iso : left ≅ right

/-- The category of isomorphisms, with the morphisms of their sources. -/
abbrev PathCat : Type u := InducedCategory B.carrier (IsoPair.left : IsoPair B → B.carrier)

/-- The source of an isomorphism. -/
abbrev pathSource : PathCat B ⥤ B.carrier :=
  inducedFunctor (IsoPair.left : IsoPair B → B.carrier)

noncomputable instance pathStruct : MonoidalCategoryStruct (PathCat B) where
  tensorObj X Y := ⟨X.left ⊗ Y.left, X.right ⊗ Y.right, X.iso ⊗ᵢ Y.iso⟩
  whiskerLeft X _ _ h := InducedCategory.homMk (X.left ◁ h.hom)
  whiskerRight h Y := InducedCategory.homMk (h.hom ▷ Y.left)
  tensorHom f g := InducedCategory.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := ⟨𝟙_ _, 𝟙_ _, Iso.refl _⟩
  associator X Y Z := InducedCategory.isoMk (α_ X.left Y.left Z.left)
  leftUnitor X := InducedCategory.isoMk (λ_ X.left)
  rightUnitor X := InducedCategory.isoMk (ρ_ X.left)

/-- The source preserves the operations. -/
noncomputable def pathData : Monoidal.InducingFunctorData (pathSource B) where
  μIso _ _ := Iso.refl _
  whiskerLeft_eq _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  whiskerRight_eq _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  tensorHom_eq _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  εIso := Iso.refl _
  associator_eq X Y Z := by
    exact (by simp : (α_ X.left Y.left Z.left).hom = (𝟙 ((X.left ⊗ Y.left) ⊗ Z.left) ≫
      (𝟙 (X.left ⊗ Y.left) ⊗ₘ 𝟙 Z.left)) ≫ (α_ X.left Y.left Z.left).hom ≫
      (𝟙 X.left ⊗ₘ 𝟙 (Y.left ⊗ Z.left)) ≫ 𝟙 (X.left ⊗ (Y.left ⊗ Z.left)))
  leftUnitor_eq X := by
    exact (by simp : (λ_ X.left).hom = (𝟙 (𝟙_ B.carrier ⊗ X.left) ≫
      (𝟙 (𝟙_ B.carrier) ⊗ₘ 𝟙 X.left)) ≫ (λ_ X.left).hom)
  rightUnitor_eq X := by
    exact (by simp : (ρ_ X.left).hom = (𝟙 (X.left ⊗ 𝟙_ B.carrier) ≫
      (𝟙 X.left ⊗ₘ 𝟙 (𝟙_ B.carrier))) ≫ (ρ_ X.left).hom)

noncomputable instance pathMonoidal : MonoidalCategory (PathCat B) :=
  Monoidal.induced (pathSource B) (pathData B)

noncomputable instance : (pathSource B).Monoidal :=
  (Monoidal.fromInducedCoreMonoidal (pathSource B) (pathData B)).toMonoidal

noncomputable instance : BraidedCategory (PathCat B) :=
  BraidedCategory.ofFaithful (pathSource B)
    (fun X Y => InducedCategory.isoMk (β_ X.left Y.left))
    (fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm)

noncomputable instance : (pathSource B).Braided where
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

/-- The constant isomorphism. -/
def diagonal : B.carrier ⥤ PathCat B where
  obj X := ⟨X, X, Iso.refl X⟩
  map h := InducedCategory.homMk h

noncomputable instance : (diagonal B).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := InducedCategory.isoMk (Iso.refl _)
      μIso := fun X Y => InducedCategory.isoMk (Iso.refl (X ⊗ Y))
      μIso_hom_natural_left := fun h _ => InducedCategory.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun _ h => InducedCategory.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      associativity := fun X Y Z => InducedCategory.hom_ext (by
        exact (by simp : 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ (α_ X Y Z).hom =
          (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 (X ⊗ (Y ⊗ Z))))
      left_unitality := fun X => InducedCategory.hom_ext (by
        exact (by simp : (λ_ X).hom = 𝟙 (𝟙_ B.carrier) ▷ X ≫ 𝟙 (𝟙_ B.carrier ⊗ X) ≫ (λ_ X).hom))
      right_unitality := fun X => InducedCategory.hom_ext (by
        exact (by simp : (ρ_ X).hom = X ◁ 𝟙 (𝟙_ B.carrier) ≫ 𝟙 (X ⊗ 𝟙_ B.carrier) ≫ (ρ_ X).hom)) }

noncomputable instance : (diagonal B).Braided where
  braided _ _ := InducedCategory.hom_ext ((Category.id_comp _).trans (Category.comp_id _).symm)

instance : (diagonal B).Additive := ⟨rfl⟩
instance : (diagonal B).Linear v := ⟨fun _ _ => rfl⟩

instance : (diagonal B).IsEquivalence where
  faithful := ⟨fun h => congrArg InducedCategory.Hom.hom h⟩
  full := ⟨fun h => ⟨h.hom, rfl⟩⟩
  essSurj := ⟨fun X => ⟨X.left, ⟨InducedCategory.isoMk (Iso.refl X.left)⟩⟩⟩

/-- The target of an isomorphism. -/
def pathTarget : PathCat B ⥤ B.carrier where
  obj X := X.right
  map {X Y} h := X.iso.inv ≫ h.hom ≫ Y.iso.hom
  map_id X := by simp
  map_comp f g := by simp

noncomputable instance : (pathTarget B).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun {X Y} h Z => by
        exact (by simp [← tensorHom_id, tensorHom_comp_tensorHom] :
          ((X.iso.inv ≫ h.hom ≫ Y.iso.hom) ▷ Z.right) ≫ 𝟙 (Y.right ⊗ Z.right) =
            𝟙 (X.right ⊗ Z.right) ≫ (X.iso.inv ⊗ₘ Z.iso.inv) ≫ (h.hom ▷ Z.left) ≫
              (Y.iso.hom ⊗ₘ Z.iso.hom))
      μIso_hom_natural_right := fun {X Y} Z h => by
        exact (by simp [← id_tensorHom, tensorHom_comp_tensorHom] :
          (Z.right ◁ (X.iso.inv ≫ h.hom ≫ Y.iso.hom)) ≫ 𝟙 (Z.right ⊗ Y.right) =
            𝟙 (Z.right ⊗ X.right) ≫ (Z.iso.inv ⊗ₘ X.iso.inv) ≫ (Z.left ◁ h.hom) ≫
              (Z.iso.hom ⊗ₘ Y.iso.hom))
      associativity := fun X Y Z => by
        exact (by
            simp only [← associator_naturality, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id,
              tensorHom_comp_tensorHom]
            simp :
          𝟙 (X.right ⊗ Y.right) ▷ Z.right ≫ 𝟙 ((X.right ⊗ Y.right) ⊗ Z.right) ≫
            ((X.iso.inv ⊗ₘ Y.iso.inv) ⊗ₘ Z.iso.inv) ≫ (α_ X.left Y.left Z.left).hom ≫
              (X.iso.hom ⊗ₘ (Y.iso.hom ⊗ₘ Z.iso.hom)) =
            (α_ X.right Y.right Z.right).hom ≫ X.right ◁ 𝟙 (Y.right ⊗ Z.right) ≫
              𝟙 (X.right ⊗ (Y.right ⊗ Z.right)))
      left_unitality := fun X => by
        exact (by simp [id_tensorHom] :
          (λ_ X.right).hom = 𝟙 (𝟙_ B.carrier) ▷ X.right ≫ 𝟙 (𝟙_ B.carrier ⊗ X.right) ≫
            (𝟙 (𝟙_ B.carrier) ⊗ₘ X.iso.inv) ≫ (λ_ X.left).hom ≫ X.iso.hom)
      right_unitality := fun X => by
        exact (by simp [tensorHom_id] :
          (ρ_ X.right).hom = X.right ◁ 𝟙 (𝟙_ B.carrier) ≫ 𝟙 (X.right ⊗ 𝟙_ B.carrier) ≫
            (X.iso.inv ⊗ₘ 𝟙 (𝟙_ B.carrier)) ≫ (ρ_ X.left).hom ≫ X.iso.hom) }

noncomputable instance : (pathTarget B).Braided where
  braided X Y := by
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    change (X.iso.inv ⊗ₘ Y.iso.inv) ≫ (β_ X.left Y.left).hom ≫ (Y.iso.hom ⊗ₘ X.iso.hom) = _
    rw [← BraidedCategory.braiding_naturality, tensorHom_comp_tensorHom_assoc]
    simp
    rfl

instance : (pathTarget B).Additive := ⟨fun {X Y a b} => by
  change X.iso.inv ≫ (a.hom + b.hom) ≫ Y.iso.hom = _
  simp [pathTarget]
  rfl⟩
instance : (pathTarget B).Linear v := ⟨fun {X Y} a r => by
  change X.iso.inv ≫ (r • a.hom) ≫ Y.iso.hom = _
  simp [pathTarget]
  rfl⟩

instance : (pathTarget B).IsEquivalence where
  faithful := ⟨fun {X Y f g} h => InducedCategory.hom_ext
    ((cancel_mono Y.iso.hom).1 ((cancel_epi X.iso.inv).1 h))⟩
  full := ⟨fun {X Y} h => ⟨InducedCategory.homMk (X.iso.hom ≫ h ≫ Y.iso.inv), by
    exact (by simp : ∀ k : X.right ⟶ Y.right,
      X.iso.inv ≫ (X.iso.hom ≫ k ≫ Y.iso.inv) ≫ Y.iso.hom = k) h⟩⟩
  essSurj := ⟨fun X => ⟨⟨X, X, Iso.refl X⟩, ⟨Iso.refl X⟩⟩⟩

instance : (pathSource B).IsEquivalence where
  essSurj := ⟨fun X => ⟨⟨X, X, Iso.refl X⟩, ⟨Iso.refl X⟩⟩⟩

instance : (pathSource B).Additive := ⟨rfl⟩
instance : (pathSource B).Linear v := ⟨fun _ _ => rfl⟩

/-- The isomorphisms of objects of `B`, a path object of `B`. -/
@[reducible]
noncomputable def path : SVectNondegenerate v where
  carrier := PathCat B
  isFusion :=
    let _ : (diagonal B).asEquivalence.functor.Monoidal := (inferInstance : (diagonal B).Monoidal)
    have : (diagonal B).asEquivalence.functor.Additive := inferInstanceAs (diagonal B).Additive
    have : (diagonal B).asEquivalence.functor.Linear v := inferInstanceAs ((diagonal B).Linear v)
    IsFusion.of_equivalence v (diagonal B).asEquivalence
  embedding := B.embedding ⋙ diagonal B
  embedding_linear := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := B.embedding_linear
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  essImage_embedding := by
    ext X
    refine ⟨fun ⟨e, ⟨i⟩⟩ Y hY => ?_, fun hX => ?_⟩
    · have h : mugerCenter B.carrier (B.embedding.obj e) :=
        (congrFun B.essImage_embedding _).mp ⟨e, ⟨Iso.refl _⟩⟩
      exact ((mugerCenter_map_of_essSurj (diagonal B) h) Y hY).of_iso_left i
    · have h : mugerCenter B.carrier X.left := mugerCenter_map_of_essSurj (pathSource B) hX
      obtain ⟨e, ⟨i⟩⟩ := (congrFun B.essImage_embedding X.left).mpr h
      exact ⟨e, ⟨InducedCategory.isoMk i⟩⟩

/-- The constant paths. -/
noncomputable def pathDiagonal : Hom B (path B) where
  functor := diagonal B
  equivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  iso := Iso.refl _
  isMonoidal := NatTrans.IsMonoidal.id

/-- The source of a path. -/
noncomputable def pathStart : Hom (path B) B where
  functor := pathSource B
  equivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  iso := NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  isMonoidal := ⟨by
    exact (by simp : (𝟙 (𝟙_ B.carrier) ≫ 𝟙 _ ≫ Functor.LaxMonoidal.ε B.embedding) ≫ 𝟙 _ =
      Functor.LaxMonoidal.ε B.embedding), fun X Y => by
    exact (by simp : (𝟙 (B.embedding.obj X ⊗ B.embedding.obj Y) ≫ 𝟙 _ ≫
        Functor.LaxMonoidal.μ B.embedding X Y) ≫ 𝟙 _ =
      (𝟙 (B.embedding.obj X) ⊗ₘ 𝟙 (B.embedding.obj Y)) ≫
        Functor.LaxMonoidal.μ B.embedding X Y)⟩

/-- The target of a path. -/
noncomputable def pathEnd : Hom (path B) B where
  functor := pathTarget B
  equivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  iso := NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => by simp [path, diagonal, pathTarget])
  isMonoidal := ⟨by
    exact (by simp : (𝟙 (𝟙_ B.carrier) ≫ 𝟙 (𝟙_ B.carrier) ≫
        (𝟙 (𝟙_ B.carrier) ≫ Functor.LaxMonoidal.ε B.embedding) ≫ 𝟙 _) ≫ 𝟙 _ =
      Functor.LaxMonoidal.ε B.embedding), fun X Y => by
    exact (by simp : (𝟙 (B.embedding.obj X ⊗ B.embedding.obj Y) ≫
        (𝟙 (B.embedding.obj X) ⊗ₘ 𝟙 (B.embedding.obj Y)) ≫
        (𝟙 (B.embedding.obj X ⊗ B.embedding.obj Y) ≫ Functor.LaxMonoidal.μ B.embedding X Y) ≫
          𝟙 _) ≫ 𝟙 _ =
      (𝟙 (B.embedding.obj X) ⊗ₘ 𝟙 (B.embedding.obj Y)) ≫
        Functor.LaxMonoidal.μ B.embedding X Y)⟩

/-- The constant paths start where they are. -/
theorem diagonal_start : pathDiagonal B ≫ pathStart B = 𝟙 B :=
  Hom.ext' rfl (heq_of_eq (Category.id_comp _))
    (fun _ _ => heq_of_eq (Category.id_comp _))
    (fun e => heq_of_eq ((Hom.comp_iso _ _ e).trans (Category.id_comp _)))

/-- The constant paths end where they are. -/
theorem diagonal_end : pathDiagonal B ≫ pathEnd B = 𝟙 B := by
  have hF : diagonal B ⋙ pathTarget B = 𝟭 B.carrier :=
    Functor.hext (fun _ => rfl) fun X Y h => heq_of_eq
      ((Category.id_comp _).trans (Category.comp_id h))
  refine Hom.ext' hF ?_ (fun X Y => ?_) (fun e => ?_)
  · exact heq_of_eq ((Category.id_comp _).trans ((Category.id_comp _).trans (Category.id_comp _)))
  · exact heq_of_eq (by
      exact (by simp : 𝟙 (X ⊗ Y) ≫ (𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) = 𝟙 (X ⊗ Y)))
  · exact heq_of_eq ((Hom.comp_iso _ _ e).trans
      ((Category.comp_id _).trans ((Category.id_comp _).trans (Category.id_comp _))))

variable {B} {A : SVectNondegenerate v} (f g : A ⟶ B)
  (θ : Hom.functor f ≅ Hom.functor g)
  [NatTrans.IsMonoidal θ.hom]

/-- The functor to paths given by a natural isomorphism. -/
def pathFunctor : A.carrier ⥤ PathCat B where
  obj X := ⟨_, _, θ.app X⟩
  map h := InducedCategory.homMk ((Hom.functor f).map h)
  map_id X := InducedCategory.hom_ext ((Hom.functor f).map_id X)
  map_comp a b := InducedCategory.hom_ext ((Hom.functor f).map_comp a b)

noncomputable instance : (pathFunctor f g θ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := InducedCategory.isoMk (Functor.Monoidal.εIso (Hom.functor f))
      μIso := fun X Y =>
        InducedCategory.isoMk (Functor.Monoidal.μIso (Hom.functor f) X Y)
      μIso_hom_natural_left := fun h X => InducedCategory.hom_ext
        (Functor.LaxMonoidal.μ_natural_left _ h X)
      μIso_hom_natural_right := fun X h => InducedCategory.hom_ext
        (Functor.LaxMonoidal.μ_natural_right _ X h)
      associativity := fun X Y Z => InducedCategory.hom_ext
        (Functor.LaxMonoidal.associativity _ X Y Z)
      left_unitality := fun X => InducedCategory.hom_ext
        (Functor.LaxMonoidal.left_unitality _ X)
      right_unitality := fun X => InducedCategory.hom_ext
        (Functor.LaxMonoidal.right_unitality _ X) }

noncomputable instance : (pathFunctor f g θ).Braided where
  braided X Y := InducedCategory.hom_ext (Functor.LaxBraided.braided X Y)

/-- A monoidal isomorphism of compatible equivalences, as an equivalence to paths. -/
noncomputable def toPath : Hom A (path B) where
  functor := pathFunctor f g θ
  equivalence := by
    obtain ⟨h₁, h₂, h₃⟩ := Hom.equivalence f
    exact ⟨⟨fun {_ _ a b} => InducedCategory.hom_ext
        ((Hom.functor f).map_add (f := a) (g := b))⟩,
      ⟨fun a r => InducedCategory.hom_ext ((Hom.functor f).map_smul r a)⟩,
      { faithful := ⟨fun {_ _ a b} h => (Hom.functor f).map_injective
          (congrArg (fun m : (pathFunctor f g θ).obj _ ⟶ (pathFunctor f g θ).obj _ => m.hom) h)⟩
        full := ⟨fun h => ⟨(Hom.functor f).preimage h.hom,
          InducedCategory.hom_ext ((Hom.functor f).map_preimage h.hom)⟩⟩
        essSurj := ⟨fun X => ⟨(Hom.functor f).objPreimage X.left,
          ⟨InducedCategory.isoMk
            ((Hom.functor f).objObjPreimageIso X.left)⟩⟩⟩ }⟩
  iso := NatIso.ofComponents
    (fun e => InducedCategory.isoMk ((Hom.iso f).app e))
    (fun a => InducedCategory.hom_ext ((Hom.iso f).hom.naturality a))
  isMonoidal := by
    have hf := Hom.isMonoidal f
    refine ⟨InducedCategory.hom_ext ?_, fun X Y => InducedCategory.hom_ext ?_⟩
    · exact hf.unit.trans (Category.id_comp _).symm
    · exact (hf.tensor X Y).trans (congrArg (_ ≫ ·) (Category.id_comp _).symm)

omit [NatTrans.IsMonoidal θ.hom] in
/-- The path of an isomorphism starts at its source. -/
theorem toPath_start : toPath f g θ ≫ pathStart B = f :=
  Hom.ext' rfl (heq_of_eq (Category.id_comp _))
    (fun _ _ => heq_of_eq (Category.id_comp _))
    (fun e => heq_of_eq ((Hom.comp_iso _ _ e).trans (Category.comp_id _)))

/-- The path of a compatible isomorphism ends at its target. -/
theorem toPath_end
    (hθ : ∀ e, θ.hom.app (A.embedding.obj e) ≫ (Hom.iso g).hom.app e =
      (Hom.iso f).hom.app e) :
    toPath f g θ ≫ pathEnd B = g := by
  have hF : pathFunctor f g θ ⋙ pathTarget B = Hom.functor g :=
    Functor.hext (fun _ => rfl) fun X Y h => heq_of_eq (by
      exact (congrArg (θ.inv.app X ≫ ·) (θ.hom.naturality h)).trans
        (Iso.inv_hom_id_app_assoc θ X _))
  refine Hom.ext' hF ?_ (fun X Y => ?_) (fun e => ?_)
  · refine heq_of_eq ((Category.id_comp _).trans ?_)
    change 𝟙 (𝟙_ B.carrier) ≫ Functor.LaxMonoidal.ε (Hom.functor f) ≫
      θ.hom.app _ = _
    exact (Category.id_comp _).trans NatTrans.IsMonoidal.unit
  · refine heq_of_eq ((Category.id_comp _).trans ?_)
    change (θ.inv.app X ⊗ₘ θ.inv.app Y) ≫
      Functor.LaxMonoidal.μ (Hom.functor f) X Y ≫ θ.hom.app _ = _
    rw [NatTrans.IsMonoidal.tensor, tensorHom_comp_tensorHom_assoc]
    simp
  · refine heq_of_eq ((Hom.comp_iso _ _ e).trans
      ((Category.comp_id _).trans ?_))
    change θ.inv.app _ ≫ (Hom.iso f).hom.app e ≫ 𝟙 _ = _
    erw [Category.comp_id, ← hθ e]
    exact Iso.inv_hom_id_app_assoc θ _ _

/-- Two compatible equivalences with a compatible monoidal isomorphism between them have the same
image in every groupoid. -/
theorem map_eq_map_of_iso
    (hθ : ∀ e, θ.hom.app (A.embedding.obj e) ≫ (Hom.iso g).hom.app e =
      (Hom.iso f).hom.app e)
    {H : Type*} [Groupoid H] (G : SVectNondegenerate v ⥤ H) : G.map f = G.map g := by
  have h : G.map (pathStart B) = G.map (pathEnd B) := by
    have e₁ := congrArg G.map (diagonal_start B)
    have e₂ := congrArg G.map (diagonal_end B)
    rw [G.map_comp] at e₁ e₂
    exact (cancel_epi (G.map (pathDiagonal B))).1 (e₁.trans e₂.symm)
  calc G.map f = G.map (toPath f g θ) ≫ G.map (pathStart B) :=
        (congrArg G.map (toPath_start f g θ)).symm.trans (G.map_comp _ _)
    _ = G.map (toPath f g θ) ≫ G.map (pathEnd B) := congrArg _ h
    _ = G.map g := (G.map_comp _ _).symm.trans (congrArg G.map (toPath_end f g θ hθ))

end HigherFusion.SVectNondegenerate
