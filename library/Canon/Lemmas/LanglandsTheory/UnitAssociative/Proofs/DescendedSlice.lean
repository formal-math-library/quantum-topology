import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.Proofs.HeckeSlices
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.TwoStepGerbeCentre
import Canon.Lemmas.LanglandsTheory.Translations.Proofs.StepSlice
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.DescentSlice
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepGerbe

/-!
# The universal arrow of two steps, descended to the chains over their whole

For two steps and the part at their output, the slice of chains with roots has the crystals of the
gerbe of the first step and the slice of chains has descending reduced points.  A D-module that
the sign of that gerbe fixes therefore has its universal arrow pulled back from one on the chains
of steps over their whole.

See more: Mirković and Vilonen (2007), Section 4; Gaitsgory and Rozenblyum, *A study in derived
algebraic geometry*, I.3, 2.2.

## Main results

* `LanglandsTheory.UnitAssociative.exists_descended_stepSlice`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry ClassicalLanglands
open DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat LanglandsStatement
open LanglandsSpectral LanglandsTheory.Hecke
open DerivedGeometry.Prestack (sheafPullback sheafPullback_comp qcohHo schemeDeRham)
open LanglandsTheory.Translations (stepsOperation stepSlice stepSliceParams isHecke_stepsOperation)
open scoped TensorProduct

namespace LanglandsTheory.UnitAssociative

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H)
  (hinv : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet A.operation),
    Module.Invertible A.algebra (A.RunDet D))
  (hpush : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x)
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
  (hmul : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet A.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ m : A.RunDet D₁ ⊗[A.algebra] A.RunDet D₂ →ₗ[A.algebra] A.RunDet D₃,
      Function.Bijective m ∧ ∀ x₁ x₂ x₃, A.IsRunComposite h x₁ x₂ x₃ ↔ x₃ = m (x₁ ⊗ₜ x₂))
  (hcomp : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D₁ D₂ D₃ : RootSet A.operation} {E₁ E₂ E₃ : RootSet B.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {x₁ x₂ x₃ y₁ y₂ y₃},
    ChainPoint.IsRunPushed f h₁ x₁ y₁ → ChainPoint.IsRunPushed f h₂ x₂ y₂ →
      ChainPoint.IsRunPushed f h₃ x₃ y₃ → A.IsRunComposite h x₁ x₂ x₃ →
        B.IsRunComposite h' y₁ y₂ y₃)
  (v : RootedFibre k H X (outputPart (stepsOperation.{u} 1)))

include hH in
/-- **A universal arrow of two steps with roots, restricted to the slice and descended to the
chains of steps over their whole.** -/
theorem exists_descended_stepSlice (hv : Algebra.FiniteType k v.1.chain.algebra)
    (hv' : _root_.IsReduced v.1.chain.algebra)
    {M : qcohHo.obj (op (deRham (operationFibre (RootedChainPoint.toBase k H X) hR hR'
      (stepsOperation.{u} 1))))}
    {N : qcohHo.obj (op (deRham (operationFibre (RootedChainPoint.toBase k H X) hR hR'
      (outputPart (stepsOperation.{u} 1)))))}
    {η : M ⟶ (sheafPullback (deRhamMap (operationTransport (RootedChainPoint.toBase k H X)
      hR hR' (toOutputPart (stepsOperation.{u} 1))))).obj N}
    (hη : (sheafPullback (deRhamMap (operationTransport (RootedChainPoint.toBase k H X)
      hR hR' (toOutputPart (stepsOperation.{u} 1))))).IsUniversalArrowTo η)
    (hM : ((sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR'
        (toOutputPart (stepsOperation.{u} 1))) v).hoCentre
      (stepCentre hinv hpush hR hR' chainBase_exists_lift chainBase_existsUnique_factor hmul
        hcomp (toOutputPart (stepsOperation.{u} 1)) isSplit_twoSteps eq_twoSteps
        (fun h => eq_of_isSplit_twoSteps h) isComap_bothSteps eq_outputRun v)).app
        ((sheafPullback (deRhamMap (elementsProj
          (operationFibre (RootedChainPoint.toBase k H X) hR hR' (stepsOperation.{u} 1))
          ((operationTransport (RootedChainPoint.toBase k H X) hR hR'
            (toOutputPart (stepsOperation.{u} 1))).toFunctor ⋙ coyoneda.obj (op v))))).obj M) =
        𝟙 _) :
    let T := operationTransport (RootedChainPoint.toBase k H X) hR hR'
      (toOutputPart (stepsOperation.{u} 1))
    let t := deRhamMap (elementsProj (operationFibre (RootedChainPoint.toBase k H X) hR hR'
      (stepsOperation.{u} 1)) (T.toFunctor ⋙ coyoneda.obj (op v)))
    let s := deRhamMap (elementsProj (operationFibre (RootedChainPoint.toBase k H X) hR hR'
      (outputPart (stepsOperation.{u} 1))) (coyoneda.obj (op v)))
    let π := deRhamMap (sliceToPoints
      (V := operationFibre (RootedChainPoint.toBase k H X) hR hR'
        (outputPart (stepsOperation.{u} 1))) v) ≫
        (functorDeRham k).map (coyonedaIsoSchemePoints v.1.chain.algebra).hom
    let φ := deRhamMap (sliceForget hR hR' chainBase_exists_lift chainBase_existsUnique_factor
      (toOutputPart (stepsOperation.{u} 1)) v)
    let π₀ := classifiedProjection (stepSliceParams 1 (forgetObj v))
    ∃ (N' : qcohHo.obj (op ((schemeDeRham k).obj
        ((algSpec (CommRingCat.of k)).obj (op v.1.chain.algebra)))))
      (i : (sheafPullback s).obj N ≅ (sheafPullback π).obj N')
      (M₀ : qcohHo.obj (op (stepSlice 1 (forgetObj v)).deRham))
      (j : (sheafPullback t).obj M ≅ (sheafPullback φ).obj M₀)
      (η₀ : M₀ ⟶ (sheafPullback π₀).obj N'), (sheafPullback π₀).IsUniversalArrowTo η₀ ∧
        (sheafPullback t).map η ≫
          eqToHom (CategoryTheory.Functor.congr_obj (Prestack.sheafPullback_square
            (deRhamMap_sliceMap_comp T v).symm) N) ≫
          (sheafPullback (deRhamMap (sliceMap T v))).map i.hom ≫
          eqToHom (CategoryTheory.Functor.congr_obj
            ((sheafPullback_comp (deRhamMap (sliceMap T v)) π).symm.trans
              ((congrArg sheafPullback (deRhamMap_sliceMap_comp_pointsDeRham hR @hR'
                chainBase_exists_lift chainBase_existsUnique_factor
                (toOutputPart (stepsOperation.{u} 1)) v)).trans
                  (sheafPullback_comp φ π₀))) N') =
          j.hom ≫ (sheafPullback φ).map η₀ := by
  have := Prestack.quasicategory_qcoh (sliceTotal (operationTransport
    (RootedChainPoint.toBase k H X) hR hR' (toOutputPart (stepsOperation.{u} 1))) v).deRham
  have : (sheafPullback (deRhamMap ((sliceRoots hinv hpush hR hR' chainBase_exists_lift
      chainBase_existsUnique_factor (toOutputPart (stepsOperation.{u} 1)) v).toGerbe
        (stepRun 0)))).IsEquivalence :=
    InfinityCat.isEquivalence_hoFunctor_map (isEquivalence_dmodPullback_stepGerbe hinv @hpush hR
      @hR' chainBase_exists_lift chainBase_existsUnique_factor hmul @hcomp v)
  exact exists_descended_sliceArrow hinv @hpush hR @hR' chainBase_exists_lift
    (@chainBase_existsUnique_factor k H _ _ _ X _) (toOutputPart (stepsOperation.{u} 1)) v
    (stepRun 0)
    (exists_descended_slice_of_isHecke (hC := chainBase_exists_lift)
      (hC' := @chainBase_existsUnique_factor k H _ _ _ X _) (isHecke_stepsOperation 1)
      (forgetObj v) hH hv hv')
    (isUniversallyLeftAdjointable_toOutputPart hH @hpush @hmul @hcomp hR @hR' _) hη _
    (fun P => map_stepCentre hinv @hpush hR @hR' chainBase_exists_lift
      (@chainBase_existsUnique_factor k H _ _ _ X _) @hmul @hcomp _ isSplit_twoSteps eq_twoSteps
      (fun h => eq_of_isSplit_twoSteps h) isComap_bothSteps eq_outputRun v P) hM

end LanglandsTheory.UnitAssociative

end
