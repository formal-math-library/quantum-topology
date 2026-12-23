/-
The bimodule functors between a fusion category and the second end of an arrow module.
-/
import Canon.Lemmas.FusionFieldTheory.Converse.UniversalUnit
import Canon.Lemmas.FusionFieldTheory.Dualizable.PureTensors
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowModule.Centre
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowModule.RegularHom

/-!
# The second end of an arrow module

For the arrow module of `X` the functors `(m₀, m₁, f) ↦ m₁` and `x ↦ (0, x, 0)` are bimodule
functors to and from the regular module category, and the inclusion of `(0, m₁, 0)` in
`(m₀, m₁, f)` is a bimodule transformation from their composite to the identity.

* `HigherFusion.ArrowModule.homOfRightLinear`: a right linear functor as a bimodule functor.
* `HigherFusion.ArrowModule.sndHom`, `HigherFusion.ArrowModule.inclHom`: the two functors.
* `HigherFusion.ArrowModule.sndInclTo`: the transformation.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat FusionFieldTheory
open FusionFieldTheory.Coherence (Pairs)
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

noncomputable section

namespace HigherFusion.ArrowModule

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

/-- A right exact linear functor that commutes with the right actions, as a bimodule functor from
`Vect`. -/
def homOfRightLinear {M N : FinBimodCat k (FinTensorCat.vect k) C}
    (F : M.carrier ⥤ N.carrier) [F.RightLinear C.carrier] (hF : IsRightExactLinear k F) :
    M ⟶ N :=
  letI : MonoidalLeftAction (FGModuleCat.{w} k) M.carrier := M.leftAction
  letI : MonoidalLeftAction (FGModuleCat.{w} k) N.carrier := N.leftAction
  have hM : IsRightExactBilinear k
      (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M.carrier) := M.leftAction_bilinear
  have hN : IsRightExactBilinear k
      (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N.carrier) := N.leftAction_bilinear
  letI r : F.LeftLinear (FGModuleCat.{w} k) :=
    CommModules.leftLinearOfScalar hM hN hF
      (FiniteModules.map_leftScalar_of_isRightExactLinear hM hN hF)
      (isRightExactBilinear_curriedTensor_of_rigid k (FGModuleCat.{w} k)
        fgModuleCat_nonempty_rigidCategory)
  letI : F.LeftLinear (FinTensorCat.vect k).carrier := r
  { toFunctor := F
    isRightExactLinear := hF
    middle := fun c m d => by
      refine CommModules.eq_of_natural_of_unit (S := k) (k := k)
        (Φ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M.carrier).flip.obj m ⋙
          (MonoidalRightAction.curriedAction C.carrier M.carrier).obj d ⋙ F)
        (Ψ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N.carrier).flip.obj
          (F.obj m ⊙ᵣ d))
        ((hM.2 m).comp ((M.rightAction_bilinear.1 d).comp hF))
        (fun V : (FinTensorCat.vect k).carrier =>
          F.map (BimoduleCategory.middleAssocIso V m d).hom ≫ δₗ F V (m ⊙ᵣ d) ≫
            V ⊴ₗ δᵣ F m d)
        (fun V : (FinTensorCat.vect k).carrier => δᵣ F (V ⊙ₗ m) d ≫ δₗ F V m ⊵ᵣ d ≫
          (BimoduleCategory.middleAssocIso V (F.obj m) d).hom)
        ?_ ?_ (Dualizable.middle_unit_left F m d) c
      · intro (V : (FinTensorCat.vect k).carrier) (V' : (FinTensorCat.vect k).carrier)
          (g : V ⟶ V')
        change F.map ((g ⊵ₗ m) ⊵ᵣ d) ≫ F.map _ ≫ δₗ F V' (m ⊙ᵣ d) ≫ V' ⊴ₗ δᵣ F m d =
          (F.map _ ≫ δₗ F V (m ⊙ᵣ d) ≫ V ⊴ₗ δᵣ F m d) ≫ g ⊵ₗ (F.obj m ⊙ᵣ d)
        have h := BimoduleCategory.middleAssocIso_hom_naturality g (𝟙 m) (𝟙 d)
        simp only [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
          MonoidalRightAction.actionHomRight_id, MonoidalRightAction.id_actionHomLeft,
          MonoidalLeftAction.actionHomRight_id, Category.comp_id] at h
        rw [← F.map_comp_assoc, h, F.map_comp_assoc, δₗ_naturality_left_assoc,
          ← MonoidalLeftAction.action_exchange]
        simp only [Category.assoc]
      · intro (V : (FinTensorCat.vect k).carrier) (V' : (FinTensorCat.vect k).carrier)
          (g : V ⟶ V')
        change F.map ((g ⊵ₗ m) ⊵ᵣ d) ≫ δᵣ F (V' ⊙ₗ m) d ≫ δₗ F V' m ⊵ᵣ d ≫ _ =
          (δᵣ F (V ⊙ₗ m) d ≫ δₗ F V m ⊵ᵣ d ≫ _) ≫ g ⊵ₗ (F.obj m ⊙ᵣ d)
        have h := BimoduleCategory.middleAssocIso_hom_naturality g (𝟙 (F.obj m)) (𝟙 d)
        simp only [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
          MonoidalRightAction.actionHomRight_id, MonoidalRightAction.id_actionHomLeft,
          MonoidalLeftAction.actionHomRight_id, Category.comp_id] at h
        rw [δᵣ_naturality_left_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
          δₗ_naturality_left, MonoidalRightAction.comp_actionHomLeft_assoc, h]
        simp only [Category.assoc] }

variable (X : C.carrier)

attribute [local instance] rightAction

/-- The second end commutes with the action. -/
@[reducible]
def sndRightLinear : (Pairs.snd : Pairs C.carrier X ⥤ C.carrier).RightLinear C.carrier :=
  rightLinearOfLineator _ (fun n c => Iso.refl (n.right ⊗ c))
    (fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun n c c' => by
      change 𝟙 _ ≫ (α_ (Pairs.snd.obj n) c c').inv =
        (α_ (Pairs.snd.obj n) c c').inv ≫ 𝟙 _ ≫ 𝟙 (Pairs.snd.obj n ⊗ c) ▷ c'
      simp)
    (fun n => Category.id_comp _)

/-- The inclusion at the second end commutes with the action. -/
def inclActIso (x c : C.carrier) : (incl X).obj (x ⊗ c) ≅ (incl X).obj x ⊙ᵣ c :=
  pairsIso ((isZero_zero C.carrier).iso ((tensorRight c).map_isZero (isZero_zero C.carrier)))
    (Iso.refl _) (((tensorLeft X).map_isZero (isZero_zero C.carrier)).eq_of_src _ _)

/-- The inclusion at the second end commutes with the action. -/
@[reducible]
def inclRightLinear : (incl X).RightLinear C.carrier :=
  rightLinearOfLineator _ (inclActIso X)
    (fun _ _ _ _ => CommaMorphism.ext ((isZero_zero C.carrier).eq_of_src _ _)
      ((Category.comp_id _).trans (Category.id_comp _).symm))
    (fun _ _ => CommaMorphism.ext ((isZero_zero C.carrier).eq_of_src _ _)
      ((Category.comp_id _).trans (Category.id_comp _).symm))
    (fun x c c' => CommaMorphism.ext ((isZero_zero C.carrier).eq_of_src _ _) (by
      change 𝟙 _ ≫ (α_ x c c').inv = (α_ x c c').inv ≫ 𝟙 _ ≫ 𝟙 (x ⊗ c) ▷ c'
      simp))
    (fun x => CommaMorphism.ext ((isZero_zero C.carrier).eq_of_src _ _) (Category.id_comp _))

/-- The second end, as a bimodule functor. -/
def sndHom : bimodule X ⟶ vectRegular C :=
  @homOfRightLinear k _ C (bimodule X) (vectRegular C) Pairs.snd (sndRightLinear X) (by
    refine ⟨⟨fun {_ _ f g} => rfl⟩, ⟨fun f r => rfl⟩, ⟨fun J _ _ => ?_⟩⟩
    have : HasFiniteColimits C.carrier := by
      obtain ⟨abC, -⟩ := C.isFiniteAbelian.abelian
      infer_instance
    have : PreservesFiniteColimits (tensorLeft X) := (C.tensor_bilinear.1 X).2.2
    exact inferInstanceAs (PreservesColimitsOfShape J (Comma.snd (tensorLeft X) (𝟭 C.carrier))))

/-- The inclusion at the second end, as a bimodule functor. -/
def inclHom : vectRegular C ⟶ bimodule X :=
  @homOfRightLinear k _ C (vectRegular C) (bimodule X) (incl X) (inclRightLinear X) (by
    have : HasFiniteColimits C.carrier := by
      obtain ⟨abC, -⟩ := C.isFiniteAbelian.abelian
      infer_instance
    have : PreservesFiniteColimits (tensorLeft X) := (C.tensor_bilinear.1 X).2.2
    have : PreservesFiniteColimits (incl X ⋙ Pairs.fst) :=
      ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} _ => ⟨IsColimit.ofIsZero _
        (Functor.isZero _ fun _ => isZero_zero C.carrier) (isZero_zero C.carrier)⟩⟩⟩⟩
    have : PreservesFiniteColimits (incl X ⋙ Pairs.snd) :=
      inferInstanceAs (PreservesFiniteColimits (𝟭 C.carrier))
    exact ⟨⟨fun {_ _ f g} => CommaMorphism.ext ((isZero_zero C.carrier).eq_of_src _ _) rfl⟩,
      ⟨fun f r => CommaMorphism.ext ((isZero_zero C.carrier).eq_of_src _ _) rfl⟩,
      preservesFiniteColimits_of_ends (incl X)⟩)

/-- The inclusion of `(0, m₁, 0)` in `(m₀, m₁, f)`. -/
def sndInclTo : sndHom X ≫ inclHom X ⟶ 𝟙 (bimodule X) :=
  ⟨{ app := fun n : Pairs C.carrier X =>
      show (incl X).obj (Pairs.snd.obj n) ⟶ n from ⟨0, 𝟙 n.right, by
        change X ◁ (0 : _ ⟶ n.left) ≫ n.hom = 0 ≫ 𝟙 n.right
        simp⟩
     naturality := fun (n m : Pairs C.carrier X) f =>
      CommaMorphism.ext ((isZero_zero C.carrier).eq_of_src _ _)
        ((Category.comp_id _).trans (Category.id_comp _).symm) },
    isBimoduleTransformation_of_right _ fun (n : Pairs C.carrier X) d => by
      refine CommaMorphism.ext ((isZero_zero C.carrier).eq_of_src _ _) ?_
      change (𝟙 (n.right ⊗ d) ≫ 𝟙 _) ≫ 𝟙 n.right ▷ d = 𝟙 _ ≫ 𝟙 _
      simp⟩

end HigherFusion.ArrowModule
