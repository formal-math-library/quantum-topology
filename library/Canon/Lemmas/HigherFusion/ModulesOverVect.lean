/-
Over vector spaces the finite semisimple module categories are the finite semisimple linear
categories.
-/
import Canon.CategoryTheory.Monoidal.Module.SemisimpleCat
import Canon.Lemmas.TensorCat.CommModules.ScalarFunctor
import Canon.Lemmas.TensorCat.Dual.VectAction
import Canon.Lemmas.TensorCat.Dual.VectTensoring
import Canon.Lemmas.TensorCat.FiniteModules.VectLinearFunctor
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.VecFusion

/-!
# Module categories over vector spaces

Let `Vect` be the category of finite-dimensional vector spaces over a field. An action of `Vect` on
a linear category carries no information: every finite semisimple linear category is a module
category over `Vect` (`CategoryTheory.SemisimpleModuleCat.exists_carrier_eq`), every linear functor
between two module categories is a module functor
(`CategoryTheory.SemisimpleModuleCat.exists_functor_eq`) and every natural transformation of module
functors is a module transformation (`CategoryTheory.SemisimpleModuleCat.isRightLinear_natTrans`).
So `Mod(Vect)` is the 2-category of finite semisimple linear categories.
-/

namespace CategoryTheory.SemisimpleModuleCat

open MonoidalCategory TensorCat

open scoped MonoidalRightAction

open Functor.LaxRightLinear

universe w

variable {k : Type w} [Field k]

/-- Vector spaces act on every finite semisimple linear category. -/
theorem exists_carrier_eq (C : Type (w + 1)) [Category.{w} C] [Preadditive C] [Linear k C]
    [TensorCat.IsFiniteAbelian k C] [TensorCat.IsSemisimple C] :
    ∃ (M : SemisimpleModuleCat.{w, w + 1} k (FGModuleCat.{w} k)) (e : M.carrier ≌ C)
      (_ : e.functor.Additive), e.functor.Linear k := by
  obtain ⟨T, hT, ⟨p⟩⟩ := IsFiniteAbelian.exists_vectTensoring k C
  let act : MonoidalRightAction (FGModuleCat.{w} k) C :=
    vectRightActionOfTensoring hT (fun c => p.app c) fun f => p.hom.naturality f
  have h := isRightExactBilinear_vectRightActionOfTensoring hT (fun c => p.app c)
    fun f => p.hom.naturality f
  have hlin : IsLinearRightAction k (FGModuleCat.{w} k) C :=
    { add_actionHomLeft := fun f g c => by
        obtain ⟨_, _, _⟩ := h.1 c
        exact ((MonoidalRightAction.curriedAction (FGModuleCat.{w} k) C).obj c).map_add
      smul_actionHomLeft := fun r _ _ f c => by
        obtain ⟨_, _, _⟩ := h.1 c
        exact ((MonoidalRightAction.curriedAction (FGModuleCat.{w} k) C).obj c).map_smul r f
      actionHomRight_add := fun t _ _ f g => by
        obtain ⟨_, _, _⟩ := h.2 t
        exact ((MonoidalRightAction.curriedAction (FGModuleCat.{w} k) C).flip.obj t).map_add
      actionHomRight_smul := fun r t _ _ f => by
        obtain ⟨_, _, _⟩ := h.2 t
        exact ((MonoidalRightAction.curriedAction (FGModuleCat.{w} k) C).flip.obj t).map_smul r f }
  exact ⟨{ carrier := C }, Equivalence.refl, ⟨fun {_ _ _ _} => rfl⟩, ⟨fun _ _ => rfl⟩⟩

variable {M N : SemisimpleModuleCat.{w, w + 1} k (FGModuleCat.{w} k)}

/-- The action of vector spaces on a module category is right exact in each variable. -/
theorem isRightExactBilinear_action (M : SemisimpleModuleCat.{w, w + 1} k (FGModuleCat.{w} k)) :
    IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M.carrier) := by
  refine ⟨fun c => ?_, fun m => ?_⟩
  · have h : ((MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M.carrier).obj c).Additive :=
      ⟨fun {_ _} {f g} => IsLinearRightAction.add_actionHomLeft (k := k) f g c⟩
    exact ⟨h, ⟨fun {_ _} f r => IsLinearRightAction.smul_actionHomLeft r f c⟩,
      preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _⟩
  · have := fgModuleCat_isMultifusion (k := k)
    have h : ((MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M.carrier).flip.obj
        m).Additive :=
      ⟨fun {_ _} {f g} => IsLinearRightAction.actionHomRight_add (k := k) m f g⟩
    exact ⟨h, ⟨fun {_ _} f r => IsLinearRightAction.actionHomRight_smul r m f⟩,
      preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _⟩

/-- Every linear functor between module categories over vector spaces is a module functor. -/
theorem exists_functor_eq (F : M.carrier ⥤ N.carrier) [F.Additive] [F.Linear k] :
    ∃ f : M ⟶ N, f.functor = F := by
  have hF : TensorCat.IsRightExactLinear k F := ⟨inferInstance, inferInstance,
    preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k F⟩
  have hM := isRightExactBilinear_action M
  have hN := isRightExactBilinear_action N
  let _ : F.RightLinear (FGModuleCat.{w} k) := CommModules.rightLinearOfScalar hM hN hF
    (FiniteModules.map_rightScalar_of_isRightExactLinear hM hN hF)
    (isRightExactBilinear_curriedTensor_fgModuleCat k)
  exact ⟨({ functor := F, isRightExactLinear := ⟨hF.1, hF.2.1, hF.2.2⟩ } :
    RightModuleFunctor k (FGModuleCat.{w} k) M.carrier N.carrier), rfl⟩

/-- Every natural transformation of module functors over vector spaces is a module
transformation. -/
theorem isRightLinear_natTrans {f g : M ⟶ N} (t : f.functor ⟶ g.functor) :
    NatTrans.IsRightLinear (FGModuleCat.{w} k) t := by
  intro m d
  have hN := isRightExactBilinear_action N
  refine CommModules.eq_of_natural_of_unit
    (Φ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) N.carrier).flip.obj
      (f.functor.obj m))
    (Ψ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M.carrier).flip.obj m ⋙ g.functor)
    (hN.2 (f.functor.obj m))
    (fun d => t.app m ⊵ᵣ d ≫ μᵣ g.functor m d) (fun d => μᵣ f.functor m d ≫ t.app (m ⊙ᵣ d))
    ?_ ?_ ?_ d
  · intro d d' a
    change f.functor.obj m ⊴ᵣ a ≫ t.app m ⊵ᵣ d' ≫ μᵣ g.functor m d' =
      (t.app m ⊵ᵣ d ≫ μᵣ g.functor m d) ≫ g.functor.map (m ⊴ᵣ a)
    rw [Category.assoc, ← μᵣ_naturality_right, MonoidalRightAction.action_exchange_assoc]
  · intro d d' a
    change f.functor.obj m ⊴ᵣ a ≫ μᵣ f.functor m d' ≫ t.app (m ⊙ᵣ d') =
      (μᵣ f.functor m d ≫ t.app (m ⊙ᵣ d)) ≫ g.functor.map (m ⊴ᵣ a)
    rw [Category.assoc, ← t.naturality, μᵣ_naturality_right_assoc]
  · have hu (F : M ⟶ N) : μᵣ F.functor m (𝟙_ (FGModuleCat.{w} k)) =
        (ρᵣ (F.functor.obj m)).hom ≫ F.functor.map (ρᵣ m).inv := by
      rw [μᵣ_unitality F.functor m, Category.assoc, Iso.map_hom_inv_id, Category.comp_id]
    change t.app m ⊵ᵣ 𝟙_ (FGModuleCat.{w} k) ≫ μᵣ g.functor m _ =
      μᵣ f.functor m _ ≫ t.app (m ⊙ᵣ 𝟙_ (FGModuleCat.{w} k))
    rw [hu, hu, Category.assoc, t.naturality,
      MonoidalRightAction.actionUnitIso_hom_naturality_assoc]

end CategoryTheory.SemisimpleModuleCat
