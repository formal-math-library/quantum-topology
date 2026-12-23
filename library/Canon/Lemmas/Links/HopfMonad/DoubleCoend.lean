/-
Dinatural families on the representations of a Hopf algebra and the Drinfeld double.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.Centralizer
import Canon.CategoryTheory.Monad.HopfMonad.Opposite
import Canon.Hopf.DrinfeldDoubleInclusion
import Canon.Lemmas.CategoryTheory.HopfMonadAntipodes
import Canon.Lemmas.Hopf.DoubleCenter.Free
import Canon.Lemmas.Hopf.ModuleCoend

/-!
# Dinatural families `Y ⊗ X ⊗ Y∨ ⟶ W`

For a monoidal category with duals `Y∨` and evaluations `Y ⊗ Y∨ ⟶ 𝟙`, the dinatural families
`Y ⊗ X ⊗ Y∨ ⟶ W` are the cowedges of which a centralizer of the monoidal opposite category consists.
For the representations of a finite-dimensional Hopf algebra `H` they come from the Drinfeld double.

## Main results

* `Published.HopfMonad.mop_dinatural`, `Published.HopfMonad.cowedge_mop_dinatural`: dinatural
  families and cowedges.
* `Published.HopfMonad.moduleLeg`: the family `y ⊗ x ⊗ f ↦ f(· y) g(x)` of a representation of the
  double and a homomorphism `g` from `X` to it.
* `Published.HopfMonad.doubleEquiv`: the space `D(H) ⊗_H X` is `H* ⊗ X`.
-/

universe u

noncomputable section

open CategoryTheory MonoidalCategory MonoidalOpposite TensorProduct
open Hopf Hopf.FDRep Hopf.DrinfeldDouble

namespace Published.HopfMonad

section Opposite

variable {C : Type*} [Category C] [MonoidalCategory C] [LeftRigidCategory C]

attribute [local instance] MonoidalOpposite.rightRigidCategory

/-- The transpose of a morphism in the monoidal opposite category. -/
theorem conjBifunctor_map_app_mop (V : Cᴹᵒᵖ) {Y Z : Cᴹᵒᵖ} (g : Y ⟶ Z) :
    (((conjBifunctor V).map g.op).app Y).unmop = Y.unmop ◁ V.unmop ◁ (ᘁg.unmop) :=
  congrArg (fun t => Y.unmop ◁ V.unmop ◁ t.unmop) (Monad.rightAdjointMate_mop g.unmop)

/-- A dinatural family is a cowedge in the monoidal opposite category. -/
theorem mop_dinatural {X W : C} {i : ∀ Y : C, Y ⊗ X ⊗ (ᘁY : C) ⟶ W}
    (hi : ∀ ⦃Y Z : C⦄ (g : Y ⟶ Z), g ▷ (X ⊗ (ᘁZ : C)) ≫ i Z = Y ◁ X ◁ (ᘁg) ≫ i Y)
    ⦃Y Z : Cᴹᵒᵖ⦄ (g : Y ⟶ Z) :
    ((conjBifunctor (mop X)).map g.op).app Y ≫ (i Y.unmop).mop =
      ((conjBifunctor (mop X)).obj (Opposite.op Z)).map g ≫ (i Z.unmop).mop :=
  Quiver.Hom.unmop_inj ((congrArg (· ≫ i Y.unmop) (conjBifunctor_map_app_mop (mop X) g)).trans
    (hi g.unmop).symm)

/-- A cowedge in the monoidal opposite category is a dinatural family. -/
theorem cowedge_mop_dinatural {V : Cᴹᵒᵖ} (E : Limits.Cowedge (conjBifunctor V)) ⦃Y Z : C⦄
    (g : Y ⟶ Z) :
    g ▷ (V.unmop ⊗ (ᘁZ : C)) ≫ (E.π (mop Z)).unmop =
      Y ◁ V.unmop ◁ (ᘁg) ≫ (E.π (mop Y)).unmop :=
  (congrArg Quiver.Hom.unmop (Limits.Cowedge.condition E g.mop)).symm.trans
    (congrArg (· ≫ (E.π (mop Y)).unmop) (conjBifunctor_map_app_mop V g.mop))

end Opposite

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

attribute [local instance] FDRep.rigidCategory

/-- The half-braiding of a representation of the double after a homomorphism `g`, contracted with
the evaluation `Y ⊗ Y∨ ⟶ 𝟙`. -/
def moduleLeg (M : FDRep k (DrinfeldDouble k H)) {X : FDRep k H}
    (g : X ⟶ DoubleCenter.restrictObj M) (Y : FDRep k H) :
    Y ⊗ X ⊗ (ᘁY : FDRep k H) ⟶ DoubleCenter.restrictObj M :=
  (α_ _ _ _).inv ≫ (Y ◁ g ≫ (DoubleCenter.halfIso M Y).hom) ▷ (ᘁY : FDRep k H) ≫
    (α_ _ _ _).hom ≫ DoubleCenter.restrictObj M ◁ ε_ (ᘁY : FDRep k H) Y ≫ (ρ_ _).hom

/-- The family of a representation `M` of the double is `y ⊗ x ⊗ f ↦ f(· y) g(x)`. -/
theorem moduleLeg_tmul (M : FDRep k (DrinfeldDouble k H)) {X : FDRep k H}
    (g : X ⟶ DoubleCenter.restrictObj M) (Y : FDRep k H) (y : Y.V) (x : X.V)
    (f : Module.Dual k Y.V) :
    (moduleLeg M g Y).1 (y ⊗ₜ[k] (x ⊗ₜ[k] f)) =
      M.ρ (dualInclusion k H (matrixCoeff Y.ρ (y ⊗ₜ[k] f))) (g.1 x) := by
  let F : Dual k H := (Dual.linearEquiv k H).symm (matrixCoeff Y.ρ (y ⊗ₜ[k] f))
  let E : (M.V ⊗[k] Y.V) →ₗ[k] M.V := (TensorProduct.rid k M.V).toLinearMap ∘ₗ f.lTensor M.V
  have hE (m : M.V) (z : Y.V) : E (m ⊗ₜ[k] z) = f z • m := TensorProduct.rid_tmul _ _
  have h (w : M.V ⊗[k] Y.V) : TensorProduct.rid k M.V ((contractFlip k Y.V).lTensor M.V
      (TensorProduct.assoc k _ _ _ (w ⊗ₜ[k] f))) = E w := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => rw [TensorProduct.add_tmul, map_add, map_add, map_add, hv, hw, map_add]
    | tmul m z => rfl
  refine (h (halfMap (DoubleCenter.formRep M) Y.ρ (y ⊗ₜ[k] g.1 x))).trans ?_
  rw [halfMap_tmul, map_sum]
  change _ = DoubleCenter.formRep M F (g.1 x)
  rw [← sum_apply_smul_basisForm F, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hE, map_smul]
  rfl

/-- The transpose of the family of a representation of the double is its half-braiding. -/
theorem transpose_moduleLeg (M : FDRep k (DrinfeldDouble k H)) {X : FDRep k H}
    (g : X ⟶ DoubleCenter.restrictObj M) (Y : FDRep k H) :
    𝟙 (Y ⊗ X) ⊗≫ (Y ⊗ X) ◁ η_ (ᘁY : FDRep k H) Y ⊗≫ moduleLeg M g Y ▷ Y =
      Y ◁ g ≫ (DoubleCenter.halfIso M Y).hom := by
  rw [moduleLeg]
  generalize Y ◁ g ≫ (DoubleCenter.halfIso M Y).hom = c
  calc
    _ = 𝟙 _ ⊗≫ ((Y ⊗ X) ◁ η_ (ᘁY : FDRep k H) Y ≫ c ▷ ((ᘁY : FDRep k H) ⊗ Y)) ⊗≫
          DoubleCenter.restrictObj M ◁ ε_ (ᘁY : FDRep k H) Y ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ c ⊗≫ DoubleCenter.restrictObj M ◁ (Y ◁ η_ (ᘁY : FDRep k H) Y ⊗≫
          ε_ (ᘁY : FDRep k H) Y ▷ Y) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- The map `y ⊗ x ⊗ f ↦ f(· y) ⊗ x` to `D(H) ⊗_H X` belongs to the family of the unit of the
monad. -/
theorem eq_moduleLeg_of_tmul {X Y : FDRep k H}
    {L : Y.V ⊗[k] (X.V ⊗[k] Module.Dual k Y.V) →ₗ[k] ((doubleMonad k H).obj X).V}
    (hL : ∀ y x f, L (y ⊗ₜ[k] (x ⊗ₜ[k] f)) =
      inducedMk _ X (dualInclusion k H (matrixCoeff Y.ρ (y ⊗ₜ[k] f))) x) :
    L = (moduleLeg ((induce (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H)).obj X)
      ((doubleMonad k H).η.app X) Y).1 := by
  refine TensorProduct.ext (LinearMap.ext fun y => TensorProduct.ext' fun x f => ?_)
  refine (hL y x f).trans (Eq.trans ?_ (moduleLeg_tmul
    ((induce (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H)).obj X)
      ((doubleMonad k H).η.app X) Y y x f).symm)
  exact (congrArg (fun b => inducedMk (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) X b x)
    (mul_one (dualInclusion k H (matrixCoeff Y.ρ (y ⊗ₜ[k] f))))).symm

/-- The map `y ⊗ x ⊗ f ↦ f(· y) ⊗ x` to `D(H) ⊗_H X` is a homomorphism of representations. -/
theorem mem_intertwiners_of_tmul {X Y : FDRep k H}
    {L : Y.V ⊗[k] (X.V ⊗[k] Module.Dual k Y.V) →ₗ[k] ((doubleMonad k H).obj X).V}
    (hL : ∀ y x f, L (y ⊗ₜ[k] (x ⊗ₜ[k] f)) =
      inducedMk _ X (dualInclusion k H (matrixCoeff Y.ρ (y ⊗ₜ[k] f))) x) :
    L ∈ intertwiners (Y ⊗ X ⊗ (ᘁY : FDRep k H)) ((doubleMonad k H).obj X) := by
  rw [eq_moduleLeg_of_tmul hL]
  exact (moduleLeg _ ((doubleMonad k H).η.app X) Y).2

/-- The matrix coefficients are dinatural. -/
theorem matrixCoeff_dinatural {Y Z : FDRep k H} (g : Y ⟶ Z) (y : Y.V) (f : Module.Dual k Z.V) :
    matrixCoeff Z.ρ (g.1 y ⊗ₜ[k] f) = matrixCoeff Y.ρ (y ⊗ₜ[k] (ᘁg).1 f) := by
  refine LinearMap.ext fun h => ?_
  have e : (ᘁg).1 f = f ∘ₗ g.1 := leftAdjointMate_val_apply g f
  rw [e]
  exact congrArg f (g.2.apply h y).symm

section Induced

variable {X : FDRep k H}

/-- The classes of the products `f ⊗ x` of a linear form and a vector span `D(H) ⊗_H X`. -/
theorem doubleMonad_ext {N : Type*} [AddCommGroup N] [Module k N]
    {g g' : InducedSpace (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) X →ₗ[k] N}
    (h : ∀ f x, g (inducedMk _ X (dualInclusion k H f) x) =
      g' (inducedMk _ X (dualInclusion k H f) x)) : g = g' :=
  inducedSpace_ext _ fun b => by
    refine induction_inl_mul_inr k H (p := fun b => ∀ x : X.V, g (inducedMk _ X b x) =
      g' (inducedMk _ X b x)) (fun x => ?_) (fun b c hb hc x => ?_) (fun f a x => ?_) b
    · rw [map_zero, LinearMap.zero_apply, map_zero, map_zero]
    · rw [map_add, LinearMap.add_apply, map_add, map_add, hb, hc]
    · have e : inducedMk _ X (inl k H f * inr k H a) x = inducedMk _ X (inl k H f) (X.ρ a x) :=
        inducedMk_mul (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) X (inl k H f) a x
      rw [e]
      exact h (Dual.linearEquiv k H f) (X.ρ a x)

variable (X) in
/-- The space `D(H) ⊗_H X` is `H* ⊗ X`: the class of `f a ⊗ x` corresponds to `f ⊗ a x`. -/
def doubleEquiv : InducedSpace (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) X ≃ₗ[k]
    Module.Dual k H ⊗[k] X.V :=
  let g := (inducedRelations (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) X).liftQ
    (TensorProduct.lift ((DoubleCenter.inducedProj X.ρ).compr₂
      ((Dual.linearEquiv k H).toLinearMap.rTensor X.V))) (by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨⟨b, a, x⟩, rfl⟩
        refine LinearMap.mem_ker.2 ((map_sub _ _ _).trans (sub_eq_zero.2 ?_))
        exact congrArg ((Dual.linearEquiv k H).toLinearMap.rTensor X.V)
          (DoubleCenter.inducedProj_mul_inr X.ρ b a x))
  have hg (f : Module.Dual k H) (x : X.V) :
      g (inducedMk _ X (dualInclusion k H f) x) = f ⊗ₜ[k] x :=
    congrArg ((Dual.linearEquiv k H).toLinearMap.rTensor X.V)
      (DoubleCenter.inducedProj_inl X.ρ ((Dual.linearEquiv k H).symm f) x)
  LinearEquiv.ofLinearMap g (TensorProduct.lift (inducedMk _ X ∘ₗ dualInclusion k H))
    (TensorProduct.ext' hg)
    (doubleMonad_ext fun f x =>
      congrArg (TensorProduct.lift (inducedMk _ X ∘ₗ dualInclusion k H)) (hg f x))

/-- The tensor that corresponds to the class of `f ⊗ x`. -/
theorem doubleEquiv_dualInclusion (f : Module.Dual k H) (x : X.V) :
    doubleEquiv X (inducedMk _ X (dualInclusion k H f) x) = f ⊗ₜ[k] x :=
  congrArg ((Dual.linearEquiv k H).toLinearMap.rTensor X.V)
    (DoubleCenter.inducedProj_inl X.ρ ((Dual.linearEquiv k H).symm f) x)

end Induced

/-- A dinatural family is determined by its member at the regular representation. -/
theorem val_tmul_eq_leftRegular {X W : FDRep k H}
    {w : ∀ Y : FDRep k H, Y ⊗ X ⊗ (ᘁY : FDRep k H) ⟶ W}
    (hw : ∀ ⦃Y Z : FDRep k H⦄ (g : Y ⟶ Z),
      g ▷ (X ⊗ (ᘁZ : FDRep k H)) ≫ w Z = Y ◁ X ◁ (ᘁg) ≫ w Y)
    (Y : FDRep k H) (y : Y.V) (x : X.V) (f : Module.Dual k Y.V) :
    (w Y).1 (y ⊗ₜ[k] (x ⊗ₜ[k] f)) =
      (w (leftRegular k H)).1 ((1 : H) ⊗ₜ[k] (x ⊗ₜ[k] matrixCoeff Y.ρ (y ⊗ₜ[k] f))) := by
  let o : leftRegular k H ⟶ Y :=
    ⟨Y.ρ.toLinearMap.flip y, fun a => LinearMap.ext fun b =>
      LinearMap.congr_fun (map_mul Y.ρ a b) y⟩
  have h := LinearMap.congr_fun (congrArg Subtype.val (hw o)) ((1 : H) ⊗ₜ[k] (x ⊗ₜ[k] f))
  have e : (ᘁo).1 f = matrixCoeff Y.ρ (y ⊗ₜ[k] f) := leftAdjointMate_val_apply o f
  have e' : o.1 (1 : H) = y := LinearMap.congr_fun (map_one Y.ρ) y
  rw [← e]
  exact (congrArg (fun z => (w Y).1 (z ⊗ₜ[k] (x ⊗ₜ[k] f))) e').symm.trans h

end Published.HopfMonad
