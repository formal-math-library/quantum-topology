/-
The arrow module of an object of a finite tensor category, as a finite bimodule category.
-/
import Canon.Lemmas.FusionFieldTheory.Spherical.Gadget.Category
import Canon.Lemmas.TensorCat.Dual.Evaluation

/-!
# The arrow module as a finite bimodule category

For an object `X` of a finite tensor category `C` the triples `(m₀, m₁, X ⊗ m₀ ⟶ m₁)` form a
finite bimodule category from `Vect` to `C`, with `C` acting on both ends from the right.

* `HigherFusion.ArrowModule.preservesFiniteColimits_of_ends`: a functor into triples is right
  exact when its two ends are.
* `HigherFusion.ArrowModule.bimodule`: the bimodule category.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open FusionFieldTheory.Coherence (Pairs)

noncomputable section

namespace HigherFusion.ArrowModule

universe w

section Ends

variable {C : Type (w + 1)} [Category.{w} C] [MonoidalCategory C] {X : C}

/-- An isomorphism of triples from isomorphisms of the two ends. -/
def pairsIso {m n : Pairs C X} (e₀ : Pairs.fst.obj m ≅ Pairs.fst.obj n)
    (e₁ : Pairs.snd.obj m ≅ Pairs.snd.obj n) (h : X ◁ e₀.hom ≫ n.hom = m.hom ≫ e₁.hom) :
    m ≅ n :=
  Comma.isoMk e₀ e₁ h

/-- A morphism of triples is invertible when its two ends are. -/
theorem isIso_of_ends {m n : Pairs C X} (f : m ⟶ n) [IsIso (Pairs.fst.map f)]
    [IsIso (Pairs.snd.map f)] : IsIso f :=
  (pairsIso (asIso (Pairs.fst.map f)) (asIso (Pairs.snd.map f)) f.w).isIso_hom

/-- A functor into triples is right exact when its two ends are. -/
theorem preservesFiniteColimits_of_ends [HasFiniteColimits C]
    [PreservesFiniteColimits (tensorLeft X)] {T : Type (w + 1)} [Category.{w} T]
    (G : T ⥤ Pairs C X) [PreservesFiniteColimits (G ⋙ Pairs.fst)]
    [PreservesFiniteColimits (G ⋙ Pairs.snd)] : PreservesFiniteColimits G := by
  refine ⟨fun J _ _ => ⟨fun {F} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
  have : HasColimitsOfShape J (Pairs C X) :=
    inferInstanceAs (HasColimitsOfShape J (Comma (tensorLeft X) (𝟭 C)))
  have : PreservesColimitsOfShape J (Pairs.fst : Pairs C X ⥤ C) :=
    inferInstanceAs (PreservesColimitsOfShape J (Comma.fst (tensorLeft X) (𝟭 C)))
  have : PreservesColimitsOfShape J (Pairs.snd : Pairs C X ⥤ C) :=
    inferInstanceAs (PreservesColimitsOfShape J (Comma.snd (tensorLeft X) (𝟭 C)))
  let t := colimit.isColimit (F ⋙ G)
  let d := t.desc (G.mapCocone c)
  have h : ∀ (P : Pairs C X ⥤ C) [PreservesColimitsOfShape J P]
      [PreservesColimitsOfShape J (G ⋙ P)], IsIso (P.map d) := fun P _ _ => by
    have hc' : IsColimit (P.mapCocone (G.mapCocone c)) := isColimitOfPreserves (G ⋙ P) hc
    have ht : IsColimit (P.mapCocone (colimit.cocone (F ⋙ G))) := isColimitOfPreserves P t
    have he : P.map d = (ht.coconePointUniqueUpToIso hc').hom := ht.hom_ext fun j => by
      rw [IsColimit.comp_coconePointUniqueUpToIso_hom]
      exact (P.map_comp _ _).symm.trans (congrArg P.map (t.fac (G.mapCocone c) j))
    rw [he]
    infer_instance
  have := h Pairs.fst
  have := h Pairs.snd
  have := isIso_of_ends d
  exact t.ofPointIso (i := this)

end Ends

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} (X : C.carrier)

/-- The right action of `C` on the two ends. -/
@[reducible]
def rightAction : MonoidalRightAction C.carrier (Pairs C.carrier X) where
  actionObj n c := Comma.mk (n.left ⊗ c) (n.right ⊗ c) ((α_ X n.left c).inv ≫ n.hom ▷ c)
  actionHomLeft {n n'} f c :=
    ⟨f.left ▷ c, f.right ▷ c, by
      have h : X ◁ f.left ≫ n'.hom = n.hom ≫ f.right := f.w
      change X ◁ (f.left ▷ c) ≫ (α_ X n'.left c).inv ≫ n'.hom ▷ c =
        ((α_ X n.left c).inv ≫ n.hom ▷ c) ≫ f.right ▷ c
      rw [Category.assoc, associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
        ← comp_whiskerRight, h]⟩
  actionHomRight n {c c'} f :=
    ⟨n.left ◁ f, n.right ◁ f, by
      change X ◁ (n.left ◁ f) ≫ (α_ X n.left c').inv ≫ n.hom ▷ c' =
        ((α_ X n.left c).inv ≫ n.hom ▷ c) ≫ n.right ◁ f
      rw [Category.assoc, associator_inv_naturality_right_assoc, whisker_exchange]
      rfl⟩
  actionAssocIso n a b :=
    Comma.isoMk (α_ n.left a b).symm (α_ n.right a b).symm (by
      change X ◁ (α_ n.left a b).inv ≫ (α_ X (n.left ⊗ a) b).inv ≫
          ((α_ X n.left a).inv ≫ n.hom ▷ a) ▷ b =
        ((α_ X n.left (a ⊗ b)).inv ≫ n.hom ▷ (a ⊗ b)) ≫ (α_ n.right a b).inv
      monoidal)
  actionUnitIso n :=
    Comma.isoMk (ρ_ n.left) (ρ_ n.right) (by
      change X ◁ (ρ_ n.left).hom ≫ n.hom =
        ((α_ X n.left (𝟙_ C.carrier)).inv ≫ n.hom ▷ 𝟙_ C.carrier) ≫ (ρ_ n.right).hom
      monoidal)
  actionHom {c c' n n'} f g :=
    ⟨f.left ⊗ₘ g, f.right ⊗ₘ g, by
      have h : X ◁ f.left ≫ n'.hom = n.hom ≫ f.right := f.w
      change X ◁ (f.left ⊗ₘ g) ≫ (α_ X n'.left c').inv ≫ n'.hom ▷ c' =
        ((α_ X n.left c).inv ≫ n.hom ▷ c) ≫ (f.right ⊗ₘ g)
      rw [tensorHom_def, tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        Category.assoc, associator_inv_naturality_right_assoc, whisker_exchange,
        associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, h,
        comp_whiskerRight_assoc]
      rfl⟩
  actionHom_def f g := CommaMorphism.ext (tensorHom_def _ _) (tensorHom_def _ _)
  actionHomRight_id _ _ := CommaMorphism.ext (whiskerLeft_id _ _) (whiskerLeft_id _ _)
  id_actionHomLeft _ _ := CommaMorphism.ext (id_whiskerRight _ _) (id_whiskerRight _ _)
  actionHom_comp _ _ _ _ := CommaMorphism.ext (tensorHom_comp_tensorHom ..).symm
    (tensorHom_comp_tensorHom ..).symm
  actionAssocIso_hom_naturality _ _ _ :=
    CommaMorphism.ext (associator_inv_naturality ..) (associator_inv_naturality ..)
  actionUnitIso_hom_naturality _ :=
    CommaMorphism.ext (rightUnitor_naturality _).symm (rightUnitor_naturality _).symm
  actionHomRight_whiskerRight f c n :=
    CommaMorphism.ext (MonoidalRightAction.actionHomRight_whiskerRight f c n.left)
      (MonoidalRightAction.actionHomRight_whiskerRight f c n.right)
  whiskerRight_actionHomLeft c _ _ f n :=
    CommaMorphism.ext (MonoidalRightAction.whiskerRight_actionHomLeft c f n.left)
      (MonoidalRightAction.whiskerRight_actionHomLeft c f n.right)
  actionHom_associator a b c n :=
    CommaMorphism.ext (MonoidalRightAction.actionHom_associator a b c n.left)
      (MonoidalRightAction.actionHom_associator a b c n.right)
  actionHom_leftUnitor c n :=
    CommaMorphism.ext (MonoidalRightAction.actionHom_leftUnitor c n.left)
      (MonoidalRightAction.actionHom_leftUnitor c n.right)
  actionHom_rightUnitor c n :=
    CommaMorphism.ext (MonoidalRightAction.actionHom_rightUnitor c n.left)
      (MonoidalRightAction.actionHom_rightUnitor c n.right)

attribute [local instance] rightAction

/-- The right action on triples is right exact and linear in each variable. -/
theorem isRightExactBilinear_rightAction :
    IsRightExactBilinear k
      (MonoidalRightAction.curriedAction C.carrier (Pairs C.carrier X)) := by
  have : HasFiniteColimits C.carrier := by
    obtain ⟨abC, -⟩ := C.isFiniteAbelian.abelian
    infer_instance
  have : PreservesFiniteColimits (tensorLeft X) := (C.tensor_bilinear.1 X).2.2
  refine ⟨fun c => ?_, fun n => ?_⟩
  · have hr : PreservesFiniteColimits (tensorRight c) := (C.tensor_bilinear.2 c).2.2
    have h₀ : PreservesFiniteColimits (Pairs.fst : Pairs C.carrier X ⥤ C.carrier) :=
      ⟨fun J _ _ => inferInstanceAs (PreservesColimitsOfShape J
        (Comma.fst (tensorLeft X) (𝟭 C.carrier)))⟩
    have h₁ : PreservesFiniteColimits (Pairs.snd : Pairs C.carrier X ⥤ C.carrier) :=
      ⟨fun J _ _ => inferInstanceAs (PreservesColimitsOfShape J
        (Comma.snd (tensorLeft X) (𝟭 C.carrier)))⟩
    let G : Pairs C.carrier X ⥤ Pairs C.carrier X :=
      (MonoidalRightAction.curriedAction C.carrier (Pairs C.carrier X)).obj c
    have : PreservesFiniteColimits (G ⋙ Pairs.fst) :=
      comp_preservesFiniteColimits (Pairs.fst : Pairs C.carrier X ⥤ C.carrier) (tensorRight c)
    have : PreservesFiniteColimits (G ⋙ Pairs.snd) :=
      comp_preservesFiniteColimits (Pairs.snd : Pairs C.carrier X ⥤ C.carrier) (tensorRight c)
    exact ⟨⟨fun {_ _ f g} => CommaMorphism.ext (MonoidalPreadditive.add_whiskerRight ..)
        (MonoidalPreadditive.add_whiskerRight ..)⟩,
      ⟨fun f r => CommaMorphism.ext (MonoidalLinear.smul_whiskerRight ..)
        (MonoidalLinear.smul_whiskerRight ..)⟩,
      preservesFiniteColimits_of_ends G⟩
  · let G : C.carrier ⥤ Pairs C.carrier X :=
      (MonoidalRightAction.curriedAction C.carrier (Pairs C.carrier X)).flip.obj n
    have : PreservesFiniteColimits (G ⋙ Pairs.fst) := (C.tensor_bilinear.1 n.left).2.2
    have : PreservesFiniteColimits (G ⋙ Pairs.snd) := (C.tensor_bilinear.1 n.right).2.2
    exact ⟨⟨fun {_ _ f g} => CommaMorphism.ext (MonoidalPreadditive.whiskerLeft_add ..)
        (MonoidalPreadditive.whiskerLeft_add ..)⟩,
      ⟨fun f r => CommaMorphism.ext (MonoidalLinear.whiskerLeft_smul ..)
        (MonoidalLinear.whiskerLeft_smul ..)⟩,
      preservesFiniteColimits_of_ends G⟩

/-- Triples form a finite linear abelian category. -/
theorem isFiniteAbelian_pairs : IsFiniteAbelian k (Pairs C.carrier X) :=
  haveI : PreservesFiniteColimits (tensorLeft X) := (C.tensor_bilinear.1 X).2.2
  FusionFieldTheory.Coherence.Pairs.isFiniteAbelian C.isFiniteAbelian

/-- A tensoring of triples by vector spaces. -/
def tensoring : Pairs C.carrier X ⥤ FGModuleCat.{w} k ⥤ Pairs C.carrier X :=
  haveI := isFiniteAbelian_pairs (k := k) X
  (IsFiniteAbelian.exists_vectTensoring k (Pairs C.carrier X)).choose

/-- The tensoring of triples is right exact and linear in each variable. -/
theorem isRightExactBilinear_tensoring : IsRightExactBilinear k (tensoring (k := k) X) :=
  haveI := isFiniteAbelian_pairs (k := k) X
  (IsFiniteAbelian.exists_vectTensoring k (Pairs C.carrier X)).choose_spec.1

/-- The unit of the tensoring of triples. -/
def tensoringUnit :
    (tensoring (k := k) X).flip.obj (𝟙_ (FGModuleCat.{w} k)) ≅ 𝟭 (Pairs C.carrier X) :=
  haveI := isFiniteAbelian_pairs (k := k) X
  (IsFiniteAbelian.exists_vectTensoring k (Pairs C.carrier X)).choose_spec.2.some

/-- The triples as a finite bimodule category from `Vect` to `C`. -/
def bimodule : FinBimodCat k (FinTensorCat.vect k) C :=
  letI : MonoidalLeftAction (FGModuleCat.{w} k) (Pairs C.carrier X) :=
    vectLeftActionOfTensoring (isRightExactBilinear_tensoring X) (fun n => (tensoringUnit X).app n)
      (fun f => (tensoringUnit X).hom.naturality f)
  have hl : IsRightExactBilinear k
      (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) (Pairs C.carrier X)) :=
    isRightExactBilinear_vectLeftActionOfTensoring (isRightExactBilinear_tensoring X)
      (fun n => (tensoringUnit X).app n) (fun f => (tensoringUnit X).hom.naturality f)
  { carrier := Pairs C.carrier X
    leftAction := (inferInstance : MonoidalLeftAction (FGModuleCat.{w} k) (Pairs C.carrier X))
    rightAction := rightAction X
    bimodule := vectBimoduleCategoryLeft hl (fun c => (isRightExactBilinear_rightAction X).1 c)
    isFiniteAbelian := isFiniteAbelian_pairs X
    leftAction_bilinear := hl
    rightAction_bilinear := isRightExactBilinear_rightAction X }

end HigherFusion.ArrowModule
