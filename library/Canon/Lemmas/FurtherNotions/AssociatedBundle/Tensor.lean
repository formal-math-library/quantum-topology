import Canon.Comodule.Monoidal
import Canon.Lemmas.ClassicalLanglands.CurveBridge.EvalTensor
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.TensorSections
import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedIso
import Canon.Lemmas.FurtherNotions.AssociatedBundle.ProductValue

/-!
# The associated bundle functor is a tensor functor

An equivariant section with values in `V` and one with values in `W` have an equivariant product
with values in `V ⊗ W`. For a torsor the product of sections is an isomorphism of the tensor
product of the bundles of `V` and `W` with the bundle of `V ⊗ W`, natural in both.

## Main results

* `FurtherNotions.AssociatedBundle.tensorComparison`
* `FurtherNotions.AssociatedBundle.tensorComparison_naturality`
* `FurtherNotions.AssociatedBundle.isIso_tensorComparison`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace TensorProduct Opposite AlgebraicGeometry
open ClassicalLanglands

namespace FurtherNotions.AssociatedBundle

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  {Y P : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : P ⟶ Y)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π) (V W : FDComod.{u, u} k H)

/-- The coaction on a product of vectors, at the group coordinate of a point of `P × G`. -/
theorem evalCoact_tensorObj (U : Y.Opens) (v : V) (w : W) :
    evalCoact f π (V.tensorObj W) U (v ⊗ₜ[k] w) =
      productValue k (productSections (H := H) f π U) V W (evalCoact f π V U v)
        (evalCoact f π W U w) := by
  have key : ∀ (x : V ⊗[k] H) (y : W ⊗[k] H),
      TensorProduct.comm k (V ⊗[k] W) _ ((groupMap f π U).toLinearMap.lTensor (V ⊗[k] W)
        (FDComod.mulTensor k V W H (x ⊗ₜ y))) =
      productValue k (productSections (H := H) f π U) V W
        (TensorProduct.comm k V _ ((groupMap f π U).toLinearMap.lTensor V x))
        (TensorProduct.comm k W _ ((groupMap f π U).toLinearMap.lTensor W y)) := fun x y => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, TensorProduct.add_tmul, LinearMap.add_apply, hx, hx']
    | tmul v a =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, TensorProduct.tmul_add, hy, hy']
      | tmul w b => simp
  exact key _ _

/-- The product of two functions is carried to the product by both twists. -/
theorem twist_productValue (U : Y.Opens) (x : totalSections f π U ⊗[k] V)
    (y : totalSections f π U ⊗[k] W) :
    constTwist (H := H) f π (V.tensorObj W) U (productValue k (totalSections f π U) V W x y) =
        productValue k (productSections (H := H) f π U) V W (constTwist f π V U x)
          (constTwist f π W U y) ∧
      actTwist f π α hα (V.tensorObj W) U (productValue k (totalSections f π U) V W x y) =
        productValue k (productSections (H := H) f π U) V W (actTwist f π α hα V U x)
          (actTwist f π α hα W U y) := by
  refine ⟨rTensor_productValue _ _ _, ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul b w =>
      rw [productValue_tmul, actTwist_tmul, actTwist_tmul, actTwist_tmul, evalCoact_tensorObj,
        map_smul, LinearMap.map_smul₂, map_mul, smul_smul, mul_comm]

/-- The product of an equivariant section with values in `V` and one with values in `W`. -/
def sectionProduct (U : Y.Opens) : equivariantSections f π α hα V U →ₗ[Γ(Y, U)]
    equivariantSections f π α hα W U →ₗ[Γ(Y, U)]
      equivariantSections f π α hα (V.tensorObj W) U :=
  LinearMap.mk₂ Γ(Y, U)
    (fun s t => ⟨productValue k (totalSections f π U) V W s.1 t.1, by
      change constTwist f π _ U _ = actTwist f π α hα _ U _
      rw [(twist_productValue f π α hα V W U s.1 t.1).1,
        (twist_productValue f π α hα V W U s.1 t.1).2, s.2, t.2]⟩)
    (fun s s' t => Subtype.ext
      (LinearMap.map_add₂ (productValue k (totalSections f π U) V W) _ _ _))
    (fun r s t => Subtype.ext (LinearMap.map_smul₂ (productValue k (totalSections f π U) V W)
      (show totalSections f π U from (π.app U).hom r) _ _))
    (fun s t t' => Subtype.ext (map_add (productValue k (totalSections f π U) V W s.1) _ _))
    (fun r s t => Subtype.ext (map_smul (productValue k (totalSections f π U) V W s.1)
      (show totalSections f π U from (π.app U).hom r) _))

/-- Products of sections are compatible with restriction. -/
theorem equivariantRes_sectionProduct {U U' : Y.Opens} (h : U' ≤ U)
    (s : equivariantSections f π α hα V U) (t : equivariantSections f π α hα W U) :
    equivariantRes f π α hα (V.tensorObj W) h (sectionProduct f π α hα V W U s t) =
      sectionProduct f π α hα V W U' (equivariantRes f π α hα V h s)
        (equivariantRes f π α hα W h t) :=
  Subtype.ext (rTensor_productValue (totalRes f π h) s.1 t.1)

/-- The product of sections, as a map out of the tensor product of the associated bundles. -/
def tensorComparison : Scheme.Modules.tensorObj (associatedBundle f π α hα V)
    (associatedBundle f π α hα W) ⟶ associatedBundle f π α hα (V.tensorObj W) :=
  Scheme.Modules.tensorDesc (fun U => sectionProduct f π α hα V W U)
    fun _ _ h s t => equivariantRes_sectionProduct f π α hα V W h s t

/-- The value of the comparison on a product of sections. -/
theorem tensorComparison_app_tmul {U : Y.Opens} (s : Γ(associatedBundle f π α hα V, U))
    (t : Γ(associatedBundle f π α hα W, U)) :
    (tensorComparison f π α hα V W).app U (Scheme.Modules.tmul s t) =
      sectionProduct f π α hα V W U s t :=
  CurveBridge.tensorDesc_app_tmul _ _ s t

/-- The comparison is natural in both representations. -/
theorem tensorComparison_naturality {V W V' W' : FDComod.{u, u} k H} (φ : V ⟶ V') (ψ : W ⟶ W') :
    Scheme.Modules.tensorMap ((associatedBundleFunctor f π α hα).map φ)
        ((associatedBundleFunctor f π α hα).map ψ) ≫ tensorComparison f π α hα V' W' =
      tensorComparison f π α hα V W ≫
        (associatedBundleFunctor f π α hα).map (FDComod.tensorHom φ ψ) := by
  refine Scheme.Modules.tensorObj_hom_ext fun U s t => ?_
  refine (congrArg ((tensorComparison f π α hα V' W').app U)
    (CurveBridge.tensorMap_app_tmul _ _ s t)).trans ((tensorComparison_app_tmul ..).trans ?_)
  refine Eq.trans ?_ (congrArg (((associatedBundleFunctor f π α hα).map
    (FDComod.tensorHom φ ψ)).app U) (tensorComparison_app_tmul f π α hα V W s t)).symm
  exact Subtype.ext (lTensor_productValue (FDComod.Hom.toLinearMap φ) (FDComod.Hom.toLinearMap ψ)
    s.1 t.1).symm

/-- A map from a presheaf of modules into a sheaf that is bijective on small opens around every
point extends to an isomorphism of the associated sheaf. -/
theorem isIso_sheafifyLift_of_basis {X : Scheme.{u}} {Q : Scheme.Modules.Presheaves X}
    {M : X.Modules} (φ : Q ⟶ M.val)
    (h : ∀ (O : X.Opens) (x : X), x ∈ O → ∃ O' : X.Opens, O' ≤ O ∧ x ∈ O' ∧
      Function.Bijective (φ.app (op O'))) : IsIso (Scheme.Modules.sheafifyLift φ) := by
  set g := (_root_.PresheafOfModules.toPresheaf _).map φ
  have hinj : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) g :=
    ⟨fun {O} s t hst x hx => by
      obtain ⟨V, hVO, hxV, hV⟩ := h O.unop x hx
      refine ⟨V, homOfLE hVO, hV.1 ?_, hxV⟩
      change g.app _ _ = g.app _ _
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hst]⟩
  have hsurj : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) g :=
    ⟨fun {O} s x hx => by
      obtain ⟨V, hVO, hxV, hV⟩ := h O x hx
      exact ⟨V, homOfLE hVO, hV.2 _, hxV⟩⟩
  have hW : (Opens.grothendieckTopology X).W g :=
    GrothendieckTopology.W_of_isLocallyBijective (J := Opens.grothendieckTopology X) g
  have hT : IsIso
      ((SheafOfModules.toSheaf X.ringCatSheaf).map (Scheme.Modules.sheafifyLift φ)) := by
    erw [_root_.PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm,
      Adjunction.homEquiv_counit]
    have := (GrothendieckTopology.W_iff (Opens.grothendieckTopology X) g).1 hW
    exact IsIso.comp_isIso' this inferInstance
  exact (isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf X.ringCatSheaf)).1 hT

section Torsor

attribute [local instance] totalAlgebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y P : Scheme.{u}} {f : Y ⟶ Spec (.of k)} {π : P ⟶ Y}
  {α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P}
  {hα : α ≫ π = pullback.fst _ _ ≫ π} (hT : IsTorsorAction f π α hα)

/-- The equivariant sections over an open, as a module over the functions on it. -/
local instance sectionsModule (V : FDComod.{u, u} k H) (U : Y.Opens) :
    Module (overSections f U) (equivariantSections f π α hα V U) :=
  inferInstanceAs (Module Γ(Y, U) (equivariantSections f π α hα V U))

/-- The equivariant sections over an open as functions on its preimage. -/
def sectionsValue (V : FDComod.{u, u} k H) (U : Y.Opens) :
    equivariantSections f π α hα V U →ₗ[overSections f U] totalSections f π U ⊗[k] V where
  toFun s := s.1
  map_add' _ _ := rfl
  map_smul' r s := (congrArg (fun a : totalSections f π U => a • s.1)
    (baseMap_apply f π U r)).symm.trans (algebraMap_smul (totalSections f π U) r s.1)

include hT in
/-- Functions on the preimage of an affine open times equivariant sections are all of
`totalSections ⊗ V`. -/
theorem bijective_liftBaseChange_sectionsValue [IsAffineHom π] {U : Y.Opens} (hU : IsAffineOpen U)
    (V : FDComod.{u, u} k H) :
    Function.Bijective ((sectionsValue (α := α) (hα := hα) V U).liftBaseChange
      (totalSections f π U)) := by
  let e : equivariantSections f π α hα V U ≃ₗ[overSections f U]
      (comodOfFDComod V).equivariantElements (coactionMap f π α hα hU) :=
    { sectionsEquiv hU V with
      map_smul' := fun r s => Subtype.ext ((sectionsValue V U).map_smul r s) }
  have h : ∀ z, (sectionsValue (α := α) (hα := hα) V U).liftBaseChange (totalSections f π U) z =
      ((comodOfFDComod V).equivariantElements (coactionMap f π α hα hU)).subtype.liftBaseChange
        (totalSections f π U) (e.lTensor (totalSections f π U) z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul b s => simp [LinearMap.liftBaseChange_tmul]; rfl
  rw [show ⇑((sectionsValue (α := α) (hα := hα) V U).liftBaseChange (totalSections f π U)) = _ from
    funext h]
  exact (hT.bijective_liftBaseChange hU V).comp (e.lTensor (totalSections f π U)).bijective

include hT in
/-- Over an affine open the product identifies the tensor product of the sections of the bundles of
`V` and `W` with the sections of the bundle of `V ⊗ W`. -/
theorem bijective_lift_sectionProduct {U : Y.Opens} (hU : IsAffineOpen U)
    (V W : FDComod.{u, u} k H) :
    Function.Bijective (TensorProduct.lift (sectionProduct f π α hα V W U)) := by
  have := hT.isAffineHom
  have := hT.faithfullyFlat_totalSections hU
  let : Module (overSections f U) (equivariantSections f π α hα (V.tensorObj W) U) :=
    sectionsModule (V.tensorObj W) U
  let m : equivariantSections f π α hα V U →ₗ[overSections f U]
      equivariantSections f π α hα W U →ₗ[overSections f U]
        equivariantSections f π α hα (V.tensorObj W) U :=
    sectionProduct f π α hα V W U
  exact bijective_lift_of_productValue (k := k) (A := overSections f U)
    (B := totalSections f π U) (V := V) (W := W) (sectionsValue V U) (sectionsValue W U)
    (sectionsValue (V.tensorObj W) U) (bijective_liftBaseChange_sectionsValue hT hU V)
    (bijective_liftBaseChange_sectionsValue hT hU W)
    (bijective_liftBaseChange_sectionsValue hT hU (V.tensorObj W)) m fun _ _ => rfl

include hT in
/-- **The associated bundle of a torsor is compatible with tensor products**: the product of
sections is an isomorphism of the tensor product of the bundles of `V` and `W` with the bundle of
`V ⊗ W`. -/
theorem isIso_tensorComparison (V W : FDComod.{u, u} k H) :
    IsIso (tensorComparison f π α hα V W) := by
  refine isIso_sheafifyLift_of_basis _ fun O x hx => ?_
  obtain ⟨U, hU, hxU, hUO⟩ := exists_isAffineOpen_mem_and_subset (X := Y) hx
  exact ⟨U, hUO, hxU, bijective_lift_sectionProduct hT hU V W⟩

end Torsor

end FurtherNotions.AssociatedBundle
