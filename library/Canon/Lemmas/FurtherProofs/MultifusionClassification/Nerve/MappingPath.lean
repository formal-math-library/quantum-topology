import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.TwoCells
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# The mapping path object of a compatible equivalence

Let `g : A ⟶ B` be a compatible equivalence of `sVect`-nondegenerate braided fusion categories.
The triples of an object of `A`, an object of `B` and an isomorphism from the image of the first to
the second form another such category, equivalent to `A` by the first and to `B` by the second.

## Main definitions

* `FurtherProofs.MultifusionClassification.mappingPath g`: the category of triples.
-/

namespace FurtherProofs.MultifusionClassification

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat HigherFusion
  HigherFusion.SVectNondegenerate

universe u

variable {k : Type u} [Field k] {A B : SVectNondegenerate k} (g : Hom A B)

/-- An object of `A`, an object of `B` and an isomorphism from the image of the first to the
second. -/
structure PathPoint where
  /-- The object of `A`. -/
  left : A.carrier
  /-- The object of `B`. -/
  right : B.carrier
  /-- The isomorphism. -/
  iso : g.functor.obj left ≅ right

/-- The category of triples, with the morphisms of `A`. -/
abbrev PathPoints : Type u := InducedCategory A.carrier (PathPoint.left : PathPoint g → A.carrier)

/-- The object of `A` of a triple. -/
abbrev pathLeft : PathPoints g ⥤ A.carrier :=
  inducedFunctor (PathPoint.left : PathPoint g → A.carrier)

noncomputable instance pathPointsStruct : MonoidalCategoryStruct (PathPoints g) where
  tensorObj X Y := ⟨X.left ⊗ Y.left, X.right ⊗ Y.right,
    (Functor.Monoidal.μIso g.functor X.left Y.left).symm ≪≫ (X.iso ⊗ᵢ Y.iso)⟩
  whiskerLeft X _ _ h := InducedCategory.homMk (X.left ◁ h.hom)
  whiskerRight h Y := InducedCategory.homMk (h.hom ▷ Y.left)
  tensorHom f g := InducedCategory.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := ⟨𝟙_ _, 𝟙_ _, (Functor.Monoidal.εIso g.functor).symm⟩
  associator X Y Z := InducedCategory.isoMk (α_ X.left Y.left Z.left)
  leftUnitor X := InducedCategory.isoMk (λ_ X.left)
  rightUnitor X := InducedCategory.isoMk (ρ_ X.left)

/-- The object of `A` preserves the operations. -/
noncomputable def pathPointsData : Monoidal.InducingFunctorData (pathLeft g) where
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
    exact (by simp : (λ_ X.left).hom = (𝟙 (𝟙_ A.carrier ⊗ X.left) ≫
      (𝟙 (𝟙_ A.carrier) ⊗ₘ 𝟙 X.left)) ≫ (λ_ X.left).hom)
  rightUnitor_eq X := by
    exact (by simp : (ρ_ X.left).hom = (𝟙 (X.left ⊗ 𝟙_ A.carrier) ≫
      (𝟙 X.left ⊗ₘ 𝟙 (𝟙_ A.carrier))) ≫ (ρ_ X.left).hom)

noncomputable instance pathPointsMonoidal : MonoidalCategory (PathPoints g) :=
  Monoidal.induced (pathLeft g) (pathPointsData g)

noncomputable instance pathLeftMonoidal : (pathLeft g).Monoidal :=
  (Monoidal.fromInducedCoreMonoidal (pathLeft g) (pathPointsData g)).toMonoidal

noncomputable instance pathPointsBraided : BraidedCategory (PathPoints g) :=
  BraidedCategory.ofFaithful (pathLeft g)
    (fun X Y => InducedCategory.isoMk (β_ X.left Y.left))
    (fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm)

noncomputable instance pathLeftBraided : (pathLeft g).Braided where
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

instance pathLeftAdditive : (pathLeft g).Additive := ⟨rfl⟩

instance pathLeftLinear : (pathLeft g).Linear k := ⟨fun _ _ => rfl⟩

instance pathLeftIsEquivalence : (pathLeft g).IsEquivalence where
  essSurj := ⟨fun X => ⟨⟨X, _, Iso.refl _⟩, ⟨Iso.refl X⟩⟩⟩

section ToPoints

variable {D : Type*} [Category* D] (x : D ⥤ A.carrier) (r : D → B.carrier)
  (i : ∀ d, g.functor.obj (x.obj d) ≅ r d)

/-- The functor to triples given by a functor to `A`, objects of `B` and isomorphisms. -/
def toPoints : D ⥤ PathPoints g where
  obj d := ⟨x.obj d, r d, i d⟩
  map h := InducedCategory.homMk (x.map h)
  map_id d := InducedCategory.hom_ext (x.map_id d)
  map_comp a b := InducedCategory.hom_ext (x.map_comp a b)

noncomputable instance toPointsMonoidal [MonoidalCategory D] [x.Monoidal] :
    (toPoints g x r i).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := InducedCategory.isoMk (Functor.Monoidal.εIso x)
      μIso := fun X Y => InducedCategory.isoMk (Functor.Monoidal.μIso x X Y)
      μIso_hom_natural_left := fun h X => InducedCategory.hom_ext
        (Functor.LaxMonoidal.μ_natural_left x h X)
      μIso_hom_natural_right := fun X h => InducedCategory.hom_ext
        (Functor.LaxMonoidal.μ_natural_right x X h)
      associativity := fun X Y Z => InducedCategory.hom_ext
        (Functor.LaxMonoidal.associativity x X Y Z)
      left_unitality := fun X => InducedCategory.hom_ext
        (Functor.LaxMonoidal.left_unitality x X)
      right_unitality := fun X => InducedCategory.hom_ext
        (Functor.LaxMonoidal.right_unitality x X) }

noncomputable instance toPointsBraided [MonoidalCategory D] [BraidedCategory D] [x.Braided] :
    (toPoints g x r i).Braided where
  braided X Y := InducedCategory.hom_ext (Functor.LaxBraided.braided X Y)

instance toPointsAdditive [Preadditive D] [x.Additive] : (toPoints g x r i).Additive :=
  ⟨InducedCategory.hom_ext x.map_add⟩

instance toPointsLinear [Preadditive D] [Linear k D] [x.Linear k] :
    (toPoints g x r i).Linear k :=
  ⟨fun a t => InducedCategory.hom_ext (x.map_smul t a)⟩

instance toPointsFaithful [x.Faithful] : (toPoints g x r i).Faithful :=
  ⟨fun {X Y _ _} h => x.map_injective
    (congrArg (fun m : (toPoints g x r i).obj X ⟶ (toPoints g x r i).obj Y => m.hom) h)⟩

instance toPointsFull [x.Full] : (toPoints g x r i).Full :=
  ⟨fun h => ⟨x.preimage h.hom, InducedCategory.hom_ext (x.map_preimage h.hom)⟩⟩

instance toPointsEssSurj [x.EssSurj] : (toPoints g x r i).EssSurj :=
  ⟨fun X => ⟨x.objPreimage X.left, ⟨InducedCategory.isoMk (x.objObjPreimageIso X.left)⟩⟩⟩

instance toPointsIsEquivalence [x.IsEquivalence] : (toPoints g x r i).IsEquivalence where

end ToPoints

/-- The triples form a braided fusion category with Müger centre `sVect`. -/
@[reducible]
noncomputable def mappingPath : SVectNondegenerate k where
  carrier := PathPoints g
  isFusion :=
    let s := toPoints g (𝟭 A.carrier) g.functor.obj fun _ => Iso.refl _
    let _ : s.asEquivalence.functor.Monoidal := inferInstanceAs s.Monoidal
    have : s.asEquivalence.functor.Additive := inferInstanceAs s.Additive
    have : s.asEquivalence.functor.Linear k := inferInstanceAs (s.Linear k)
    IsFusion.of_equivalence k s.asEquivalence
  embedding := toPoints g A.embedding B.embedding.obj fun e => g.iso.app e
  embedding_linear := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := A.embedding_linear
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  essImage_embedding := by
    ext X
    refine ⟨fun ⟨e, ⟨i⟩⟩ => ?_, fun hX => ?_⟩
    · exact ObjectProperty.prop_of_iso _ i (mugerCenter_of_map (pathLeft g)
        ((congrFun A.essImage_embedding _).mp ⟨e, ⟨Iso.refl (A.embedding.obj e)⟩⟩))
    · have h : mugerCenter A.carrier X.left := mugerCenter_map_of_essSurj (pathLeft g) hX
      obtain ⟨e, ⟨i⟩⟩ := (congrFun A.essImage_embedding X.left).mpr h
      exact ⟨e, ⟨InducedCategory.isoMk i⟩⟩

variable {C : SVectNondegenerate k}

/-- The object of `A` of a triple, as a compatible equivalence. -/
noncomputable def pathFst : Hom (mappingPath g) A where
  functor := pathLeft g
  equivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  iso := NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  isMonoidal := ⟨by
    exact (by simp : (𝟙 (𝟙_ A.carrier) ≫ Functor.LaxMonoidal.ε A.embedding) ≫ 𝟙 _ =
      Functor.LaxMonoidal.ε A.embedding), fun X Y => by
    exact (by simp : (𝟙 (A.embedding.obj X ⊗ A.embedding.obj Y) ≫
        Functor.LaxMonoidal.μ A.embedding X Y) ≫ 𝟙 _ =
      (𝟙 (A.embedding.obj X) ⊗ₘ 𝟙 (A.embedding.obj Y)) ≫
        Functor.LaxMonoidal.μ A.embedding X Y)⟩

/-- The object of `B` of a triple, as a compatible equivalence. -/
noncomputable def pathSnd : Hom (mappingPath g) B :=
  moved ((pathFst g).comp g) PathPoint.right PathPoint.iso

/-- The isomorphisms of the triples. -/
noncomputable def pathCell : HomIso ((pathFst g).comp g) (pathSnd g) :=
  movedIso _ _ _

/-- The compatible equivalence to triples given by one to `A`, objects of `B` and isomorphisms. -/
noncomputable def pathLift (x : Hom C A) (r : C.carrier → B.carrier)
    (i : ∀ c, g.functor.obj (x.functor.obj c) ≅ r c) : Hom C (mappingPath g) where
  functor := toPoints g x.functor r i
  equivalence := by
    obtain ⟨h₁, h₂, h₃⟩ := x.equivalence
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  iso := NatIso.ofComponents (fun e => InducedCategory.isoMk (x.iso.app e))
    (fun a => InducedCategory.hom_ext (x.iso.hom.naturality a))
  isMonoidal := by
    have hx := x.isMonoidal
    exact ⟨InducedCategory.hom_ext hx.unit, fun X Y => InducedCategory.hom_ext (hx.tensor X Y)⟩

/-- The object of `A` of a triple of a lift. -/
theorem pathLift_comp_pathFst (x : Hom C A) (r : C.carrier → B.carrier)
    (i : ∀ c, g.functor.obj (x.functor.obj c) ≅ r c) : (pathLift g x r i).comp (pathFst g) = x :=
  Hom.ext' rfl (heq_of_eq (Category.id_comp _)) (fun _ _ => heq_of_eq (Category.id_comp _))
    (fun e => heq_of_eq ((Hom.comp_iso _ _ e).trans (Category.comp_id _)))

/-- Lifts with the same data are equal. -/
theorem pathLift_congr {x x' : Hom C A} {r r' : C.carrier → B.carrier}
    {i : ∀ c, g.functor.obj (x.functor.obj c) ≅ r c}
    {i' : ∀ c, g.functor.obj (x'.functor.obj c) ≅ r' c} (hx : x = x') (hr : r = r')
    (hi : ∀ c, HEq (i c).hom (i' c).hom) : pathLift g x r i = pathLift g x' r' i' := by
  subst hx hr
  exact congrArg (pathLift g x r) (funext fun c => Iso.ext (eq_of_heq (hi c)))

/-- Lifts precomposed with a compatible equivalence. -/
theorem comp_pathLift {D : SVectNondegenerate k} (F : Hom D C) (x : Hom C A)
    (r : C.carrier → B.carrier) (i : ∀ c, g.functor.obj (x.functor.obj c) ≅ r c) :
    F.comp (pathLift g x r i) =
      pathLift g (F.comp x) (fun d => r (F.functor.obj d)) fun d => i (F.functor.obj d) :=
  Hom.ext' rfl HEq.rfl (fun _ _ => HEq.rfl) fun e => heq_of_eq <| InducedCategory.hom_ext <|
    (congrArg InducedCategory.Hom.hom (Hom.comp_iso F (pathLift g x r i) e)).trans
      (Hom.comp_iso F x e).symm

variable {g} {A' : SVectNondegenerate k} {g' : Hom A' B} (f : Hom A A') (a : HomIso (f.comp g') g)

/-- The functor of triples given by a triangle of compatible equivalences that commutes up to an
isomorphism. -/
noncomputable def pathMap : Hom (mappingPath g) (mappingPath g') :=
  pathLift g' ((pathFst g).comp f) PathPoint.right fun X => a.iso.app X.left ≪≫ X.iso

theorem pathMap_comp_pathFst : (pathMap f a).comp (pathFst g') = (pathFst g).comp f :=
  pathLift_comp_pathFst _ _ _ _

theorem pathMap_comp_pathSnd : (pathMap f a).comp (pathSnd g') = pathSnd g := by
  have e : (pathFst g).comp (f.comp g') = (pathMap f a).comp ((pathFst g').comp g') := by
    rw [← comp_assoc, ← comp_assoc, pathMap_comp_pathFst]
  refine hom_eq_of_iso (((a.symm.whiskerLeft (pathFst g)).trans (HomIso.ofEq e)).trans
    ((pathCell g').whiskerLeft (pathMap f a))) (pathCell g) rfl fun X => heq_of_eq ?_
  have h := HomIso.ofEq_app e X
  change (a.iso.inv.app X.left ≫ (HomIso.ofEq e).app X) ≫ a.iso.hom.app X.left ≫ X.iso.hom =
    X.iso.hom
  rw [h]
  exact (by simp : (a.iso.inv.app X.left ≫ 𝟙 _) ≫ a.iso.hom.app X.left ≫ X.iso.hom = X.iso.hom)

/-- The functor of triples of the identity. -/
theorem pathMap_id (b : HomIso ((Hom.id A).comp g) g) (hb : ∀ X, b.app X = 𝟙 _) :
    pathMap (Hom.id A) b = Hom.id (mappingPath g) := by
  have e : Hom.id (mappingPath g) = pathLift g (pathFst g) PathPoint.right PathPoint.iso :=
    Hom.ext' rfl HEq.rfl (fun _ _ => HEq.rfl) fun _ => HEq.rfl
  rw [e]
  refine pathLift_congr g (Category.comp_id (obj := SVectNondegenerate k) (pathFst g)) rfl
    fun X => heq_of_eq ?_
  exact (congrArg (· ≫ X.iso.hom) (hb X.left)).trans (Category.id_comp _)

/-- The functor of triples of a composite. -/
theorem pathMap_comp {A'' : SVectNondegenerate k} {g'' : Hom A'' B} (f' : Hom A' A'')
    (a' : HomIso (f'.comp g'') g') (b : HomIso ((f.comp f').comp g'') g)
    (hb : ∀ X, b.app X = a'.app (f.functor.obj X) ≫ a.app X) :
    (pathMap f a).comp (pathMap f' a') = pathMap (f.comp f') b := by
  refine (comp_pathLift g'' (pathMap f a) _ _ _).trans (pathLift_congr g'' ?_ rfl fun X => ?_)
  · rw [← comp_assoc, pathMap_comp_pathFst, comp_assoc]
  · refine heq_of_eq ?_
    exact ((congrArg (· ≫ X.iso.hom) (hb X.left)).trans (Category.assoc _ _ _)).symm

end FurtherProofs.MultifusionClassification
