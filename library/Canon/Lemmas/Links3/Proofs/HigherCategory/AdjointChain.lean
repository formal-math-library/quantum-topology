import Canon.BraidedDualizability.Base.Proofs.Bimodule
import Canon.Bridge.Proofs.TensorCat.TC.Cells
import Canon.HigherFusion.GappedBoundary.AlgCatC.Bicategory
import Canon.Lemmas.TensorCat.ModuleAdjoint.Bimodule
import Canon.Other.Proofs.HigherCategory.TensorMorita.Adjunction

/-!
# Infinite chains of adjoint bimodule functors

`Canon.BimoduleFunctor.HasAdjointChain` and `HigherFusion.BimodCatC.HasAdjointChain` both say that a
bimodule functor is part of a chain of adjunctions that is infinite in both directions. The first
asks for adjunctions of the underlying functors whose units and counits are bimodule
transformations, the second for adjunctions in the bicategory of bimodule categories.

## Main definitions

* `Published3.Links.AdjointChain.functorEquiv`: the bimodule functors of the two notions correspond.

## Main results

* `Published3.Links.AdjointChain.nonempty_adjunction_iff`: so do their adjunctions.
* `Published3.Links.AdjointChain.hasAdjointChain_iff`
-/

universe w

open CategoryTheory MonoidalCategory HigherFusion
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

namespace Published3.Links.AdjointChain

variable {k : Type w} [Field k] {A B : TensorCatC k}

/-- The middle associator of a bimodule category, with the bilinearity of its actions. -/
@[instance_reducible]
def bimoduleCategory (M : BimodCatC k A B) :
    Canon.BimoduleCategory k B.carrier A.carrier M.carrier where
  left_actionLeft c := TensorCat.isRightExactLinear_iff_other.1 (M.leftAction_bilinear.1 c)
  left_actionRight m := TensorCat.isRightExactLinear_iff_other.1 (M.leftAction_bilinear.2 m)
  right_actionRight d := TensorCat.isRightExactLinear_iff_other.1 (M.rightAction_bilinear.1 d)
  right_actionLeft m := TensorCat.isRightExactLinear_iff_other.1 (M.rightAction_bilinear.2 m)
  middle c m d := TensorCat.BimoduleCategory.middleAssocIso c m d
  middle_naturality_left f m d := by
    simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
      TensorCat.BimoduleCategory.middleAssocIso_hom_naturality f (𝟙 m) (𝟙 d)
  middle_naturality c _ _ g d := by
    simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
      TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) g (𝟙 d)
  middle_naturality_right c m _ _ h := by
    simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
      TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) (𝟙 m) h
  pentagon_left c c' m d := (TensorCat.BimoduleCategory.pentagon_left c c' m d).symm
  pentagon_right c m d d' := TensorCat.BimoduleCategory.pentagon_right c m d d'
  triangle_left m d := TensorCat.BimoduleCategory.triangle_left m d
  triangle_right c m := TensorCat.BimoduleCategory.triangle_right c m

attribute [local instance] bimoduleCategory

variable {M N : BimodCatC k A B}

/-- The bimodule functors of the two notions correspond, with the same functors and lineators. -/
noncomputable def functorEquiv :
    (M ⟶ N) ≃ Canon.BimoduleFunctor k B.carrier A.carrier M.carrier N.carrier where
  toFun f :=
    { toFunctor := f.toFunctor
      rightExactLinear := TensorCat.isRightExactLinear_iff_other.1 f.isRightExactLinear
      leftLinear := f.leftLinear
      rightLinear := f.rightLinear
      μ_middle := fun c m d =>
        ((TensorCat.middle_μ_iff_middle_δ f.toFunctor c m d).2 (f.middle c m d)).symm }
  invFun F :=
    { toFunctor := F.toFunctor
      leftLinear := F.leftLinear
      rightLinear := F.rightLinear
      isRightExactLinear := TensorCat.isRightExactLinear_iff_other.2 F.rightExactLinear
      middle := fun c m d =>
        (TensorCat.middle_μ_iff_middle_δ F.toFunctor c m d).1 (F.μ_middle c m d).symm }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The bimodule transformations of the two notions correspond, with the same components. -/
def transEquiv {f g : M ⟶ N} : (f ⟶ g) ≃ (functorEquiv f ⟶ functorEquiv g) where
  toFun η :=
    { toNatTrans := η.1
      left_comm := fun c m => (BraidedDualizability.μₗ_comm_iff η.1 c m).2 (η.2.1 c m)
      right_comm := fun m d => (BraidedDualizability.μᵣ_comm_iff η.1 m d).2 (η.2.2 m d) }
  invFun θ := ⟨θ.toNatTrans,
    fun c m => (BraidedDualizability.μₗ_comm_iff θ.toNatTrans c m).1 (θ.left_comm c m),
    fun m d => (BraidedDualizability.μᵣ_comm_iff θ.toNatTrans m d).1 (θ.right_comm m d)⟩
  left_inv _ := rfl
  right_inv _ := rfl

open Bicategory in
/-- The first triangle identity in the bicategory of bimodule categories, on components. -/
theorem leftZigzag_eq_iff {f : M ⟶ N} {g : N ⟶ M} (η : 𝟙 M ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 N) :
    leftZigzag η ε = (Bicategory.leftUnitor f).hom ≫ (Bicategory.rightUnitor f).inv ↔
      ∀ m, f.toFunctor.map (η.1.app m) ≫ ε.1.app (f.toFunctor.obj m) = 𝟙 _ := by
  refine ⟨fun h m => ?_, fun h => TensorCat.BimoduleFunctor.hom_ext (NatTrans.ext ?_)⟩
  · have := congrArg (fun t => t.1.app m) h
    simp [leftZigzag, bicategoricalComp] at this
    erw [Category.id_comp, Category.id_comp] at this
    exact this
  · funext m
    simp [leftZigzag, bicategoricalComp]
    erw [Category.id_comp, Category.id_comp]
    exact h m

open Bicategory in
/-- The second triangle identity in the bicategory of bimodule categories, on components. -/
theorem rightZigzag_eq_iff {f : M ⟶ N} {g : N ⟶ M} (η : 𝟙 M ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 N) :
    rightZigzag η ε = (Bicategory.rightUnitor g).hom ≫ (Bicategory.leftUnitor g).inv ↔
      ∀ n, η.1.app (g.toFunctor.obj n) ≫ g.toFunctor.map (ε.1.app n) = 𝟙 _ := by
  refine ⟨fun h n => ?_, fun h => TensorCat.BimoduleFunctor.hom_ext (NatTrans.ext ?_)⟩
  · have := congrArg (fun t => t.1.app n) h
    simp [rightZigzag, bicategoricalComp] at this
    erw [Category.id_comp, Category.id_comp] at this
    exact this
  · funext n
    simp [rightZigzag, bicategoricalComp]
    erw [Category.id_comp, Category.id_comp]
    exact h n

/-- Two bimodule functors are adjoint in the bicategory of bimodule categories exactly when their
underlying functors are, with bimodule transformations as unit and counit. -/
theorem nonempty_adjunction_iff (f : M ⟶ N) (g : N ⟶ M) :
    Nonempty (Bicategory.Adjunction f g) ↔
      Nonempty (Canon.BimoduleFunctorAdjunction (functorEquiv f) (functorEquiv g)) := by
  constructor
  · rintro ⟨h⟩
    let adj : f.toFunctor ⊣ g.toFunctor := Adjunction.mkOfUnitCounit
      { unit := h.unit.1
        counit := h.counit.1
        left_triangle := by
          ext m
          exact (congrArg _ (Category.id_comp _)).trans
            ((leftZigzag_eq_iff h.unit h.counit).1 h.left_triangle m)
        right_triangle := by
          ext n
          exact (congrArg _ (Category.id_comp _)).trans
            ((rightZigzag_eq_iff h.unit h.counit).1 h.right_triangle n) }
    exact ⟨⟨adj, transEquiv h.unit, transEquiv h.counit, rfl, rfl⟩⟩
  · rintro ⟨h⟩
    let η : 𝟙 M ⟶ f ≫ g := transEquiv.symm h.unit
    let ε : g ≫ f ⟶ 𝟙 N := transEquiv.symm h.counit
    have hη : ∀ m, η.1.app m = h.adj.unit.app m := fun m =>
      congrArg (fun t => t.app m) h.unit_toNatTrans
    have hε : ∀ n, ε.1.app n = h.adj.counit.app n := fun n =>
      congrArg (fun t => t.app n) h.counit_toNatTrans
    refine ⟨⟨η, ε, (leftZigzag_eq_iff η ε).2 fun m => ?_, (rightZigzag_eq_iff η ε).2 fun n => ?_⟩⟩
    · rw [hη, hε]
      exact h.adj.left_triangle_components m
    · rw [hη, hε]
      exact h.adj.right_triangle_components n

/-- **Infinite chains of adjunctions.** A bimodule functor is part of an infinite chain of
adjunctions in the bicategory of bimodule categories exactly when it is part of one of functors
whose units and counits are bimodule transformations. -/
theorem hasAdjointChain_iff (f : M ⟶ N) :
    BimodCatC.HasAdjointChain f ↔ (functorEquiv f).HasAdjointChain := by
  constructor
  · rintro ⟨F, G, h0, h⟩
    exact ⟨fun n => functorEquiv (F n), fun n => functorEquiv (G n), congrArg functorEquiv h0,
      fun n => ⟨(nonempty_adjunction_iff _ _).1 (h n).1, (nonempty_adjunction_iff _ _).1 (h n).2⟩⟩
  · rintro ⟨R, L, h0, h⟩
    exact ⟨fun n => functorEquiv.symm (R n), fun n => functorEquiv.symm (L n),
      functorEquiv.symm_apply_eq.2 h0,
      fun n => ⟨(nonempty_adjunction_iff _ _).2 (h n).1, (nonempty_adjunction_iff _ _).2 (h n).2⟩⟩

end Published3.Links.AdjointChain
